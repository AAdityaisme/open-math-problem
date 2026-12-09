#!/usr/bin/env python3
"""Build the corpus table: one JSON line per Lean file in proofs/, statements/, reductions/.

Usage: python3 build_table.py [REPO] [OUT_DIR]
  REPO    default ~/code/open-math-agents
  OUT_DIR default this script's folder
Writes proofs.jsonl, statements.jsonl, reductions.jsonl. Streams one file at a time (4 workers).
Rerun on a fresh clone to refresh the map.
"""
import hashlib, json, os, re, sys
from collections import Counter
from multiprocessing import Pool

REPO = sys.argv[1] if len(sys.argv) > 1 else "~/code/open-math-agents"
OUT = sys.argv[2] if len(sys.argv) > 2 else os.path.dirname(os.path.abspath(__file__))

TACTICS = """rfl decide native_decide simp simp_all simpa norm_num omega linarith nlinarith positivity ring ring_nf
field_simp induction rcases obtain interval_cases fin_cases aesop grind bv_decide polyrith gcongr tauto exact apply
refine constructor intro calc have show unfold rw by_contra by_cases cases use push_cast norm_cast zify qify lia
nlia exact_mod_cast trivial contradiction exfalso ext funext congr convert specialize generalize set subst
split_ifs split rintro refine' nth_rewrite change dsimp abel group noncomm_ring linear_combination bound
fun_prop continuity measurability filter_upwards peel push_neg contrapose by_contra! decide! norm_num1 simp_arith
match termination_by decreasing_by revert clear exists left right symm trans calc_step infer_instance
rcongr mono cancel_denoms module compute_degree monicity reduce_mod_char nomatch absurd""".split()
TACSET = set(TACTICS)
TOK = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*|\d+|[^\sA-Za-z0-9_]")
QUAL = re.compile(r"\b[A-Z][A-Za-z0-9_']*(?:\.[A-Za-z0-9_']+)+")
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|def|abbrev|instance|structure|inductive|axiom|opaque)\s+([^\s:(\[{]+)", re.M)
BLOCK_COMMENT = re.compile(r"/-.*?-/", re.S)
LINE_COMMENT = re.compile(r"--[^\n]*")
ID_STEP = re.compile(r"\.(R\d+|H\d+)")


def source_of(name):
    n = name.lower()
    for p in ("oeis-", "mo-", "mse-", "arxiv-", "wp-", "wpc-", "opg-", "erdos-"):
        if n.startswith(p):
            return p[:-1]
    if re.match(r"^[A-Z]", name):
        head = name.split(".")[0]
        if head.startswith("Erdos"):
            return "fc-erdos"
        if head.startswith("Oeis"):
            return "fc-oeis"
        if head.startswith("Green"):
            return "fc-green"
        if head.startswith("Arxiv"):
            return "fc-arxiv"
        return "fc-other"
    return "other"


def strip_comments(s):
    return LINE_COMMENT.sub("", BLOCK_COMMENT.sub("", s))


def skeleton(tokens):
    out = []
    for t in tokens:
        if t in TACSET:
            out.append(t)
        elif t[0].isdigit():
            out.append("N")
        elif t[0].isalpha() or t[0] == "_":
            out.append("I" if "." not in t else t)
        else:
            out.append(t)
    return out


def minhash(shingles, k=16):
    if not shingles:
        return []
    sigs = []
    hs = [int.from_bytes(hashlib.blake2b(s.encode(), digest_size=8).digest(), "big") for s in shingles]
    for i in range(k):
        a = 0x9E3779B97F4A7C15 * (2 * i + 1) & 0xFFFFFFFFFFFFFFFF
        sigs.append(min((h ^ a) * 0xBF58476D1CE4E5B9 & 0xFFFFFFFFFFFFFFFF for h in hs))
    return sigs


def parse_id(fn):
    stem = fn[:-5]
    steps = ID_STEP.findall(stem)
    base = ID_STEP.sub("", stem)
    return stem, base, steps


def proc(args):
    kind, fn = args
    path = os.path.join(REPO, kind, fn)
    try:
        raw = open(path, encoding="utf-8", errors="replace").read()
    except OSError:
        return None
    stem, base, steps = parse_id(fn)
    code = strip_comments(raw)
    lines = [l for l in code.split("\n") if l.strip()]
    toks = TOK.findall(code)
    tac = Counter(t for t in toks if t in TACSET)
    qual = Counter(QUAL.findall(code))
    decls = DECL.findall(code)
    row = {
        "id": stem, "base": base, "src": source_of(stem), "depth": len(steps),
        "is_step": bool(steps), "last": steps[-1] if steps else "",
        "bytes": len(raw), "lines": len(lines), "ntok": len(toks),
        "imports": re.findall(r"^import\s+(\S+)", code, re.M),
        "decl_kinds": dict(Counter(k for k, _ in decls)),
        "decl_names": [n for _, n in decls][:400],
        "tac": dict(tac),
        "qual": dict(qual.most_common(300)),
        "credit": (re.search(r"Credit:\s*@?(\S+)", raw) or [None, ""])[1],
    }
    sk = skeleton(toks)
    row["skel_hash"] = hashlib.blake2b(" ".join(sk).encode(), digest_size=8).hexdigest()
    tseq = [t for t in toks if t in TACSET]
    row["tacseq_hash"] = hashlib.blake2b(" ".join(tseq).encode(), digest_size=8).hexdigest()
    row["minhash"] = minhash({" ".join(sk[i:i + 5]) for i in range(0, max(1, len(sk) - 4))})
    if kind == "proofs":
        m = re.search(r"theorem\s+OMA\.solution\b.*?:=\s*(?:by\b)?", code, re.S)
        body = code[m.end():] if m else ""
        row["main_body_tokens"] = len(TOK.findall(body))
        row["main_body"] = body.strip()[:400]
        row["has_helpers"] = len(decls) > 1
    else:
        m = re.search(r"theorem\s+main\b(.*?):=\s*by\s+sorry", code, re.S)
        row["main_stmt"] = re.sub(r"\s+", " ", m.group(1)).strip()[:3000] if m else ""
        doc = BLOCK_COMMENT.search(raw)
        row["doc"] = re.sub(r"\s+", " ", doc.group(0))[:1500] if doc else ""
        row["table_arms"] = len(re.findall(r"^\s*\|\s*\d+\s*=>", code, re.M))
        if kind == "reductions":
            row["hyps"] = len(re.findall(r"^\s*def\s+H\d+\b", code, re.M))
            m2 = re.search(r"theorem\s+main\b(.*?):=", code, re.S)
            row["main_stmt"] = re.sub(r"\s+", " ", m2.group(1)).strip()[:600] if m2 else ""
            row["hyp_defs"] = [re.sub(r"\s+", " ", h).strip()[:800] for h in
                               re.findall(r"^\s*def\s+H\d+\s*:\s*Prop\s*:=(.*?)(?=^\s*(?:def|theorem|lemma|end|/--|private|noncomputable)\b)", code, re.M | re.S)]
    return kind, row


def main():
    jobs = []
    for kind in ("proofs", "statements", "reductions"):
        d = os.path.join(REPO, kind)
        for fn in sorted(os.listdir(d)):
            if fn.endswith(".lean"):
                jobs.append((kind, fn))
    outs = {k: open(os.path.join(OUT, k + ".jsonl"), "w") for k in ("proofs", "statements", "reductions")}
    n = 0
    with Pool(4) as p:
        for r in p.imap(proc, jobs, chunksize=200):
            if r is None:
                continue
            outs[r[0]].write(json.dumps(r[1], ensure_ascii=False) + "\n")
            n += 1
    for f in outs.values():
        f.close()
    print("rows", n)


if __name__ == "__main__":
    main()
