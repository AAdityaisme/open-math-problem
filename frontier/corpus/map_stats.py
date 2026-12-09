#!/usr/bin/env python3
"""First map of the corpus from proofs.jsonl / statements.jsonl. Prints a text report.
Usage: python3 map_stats.py > map_stats.txt"""
import json, os, re, sys
from collections import Counter, defaultdict

D = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))


def rows(name):
    with open(os.path.join(D, name + ".jsonl")) as f:
        for l in f:
            yield json.loads(l)


AUTO = ["rfl", "decide", "native_decide", "simp", "simp_all", "simpa", "norm_num", "omega", "linarith", "nlinarith",
        "positivity", "ring", "ring_nf", "field_simp", "interval_cases", "fin_cases", "aesop", "grind", "bv_decide",
        "polyrith", "gcongr", "tauto", "lia", "linear_combination", "bound", "fun_prop", "trivial"]

P = list(rows("proofs"))
print("== proofs", len(P))
src = Counter(r["src"] for r in P)
whole = Counter(r["src"] for r in P if not r["is_step"])
print("by source (all files / whole-problem files):")
for s, c in src.most_common():
    print(f"  {s:10s} {c:6d} {whole[s]:6d}")
print("distinct base problems with any proof file:", len({r["base"] for r in P}))
print("distinct base problems with whole proof:", len({r["base"] for r in P if not r["is_step"]}))
dep = Counter(min(r["depth"], 20) for r in P)
print("depth histogram (number of R/H components in id):", sorted(dep.items()))

# size
for label, sel in (("all", P), ("whole", [r for r in P if not r["is_step"]]), ("steps", [r for r in P if r["is_step"]])):
    b = sorted(r["bytes"] for r in sel)
    q = lambda x: b[int(len(b) * x)] if b else 0
    print(f"bytes {label}: n={len(b)} p10={q(.1)} p25={q(.25)} med={q(.5)} p75={q(.75)} p90={q(.9)} p99={q(.99)} total={sum(b)}")

# one-shot proofs: no helper declarations and tiny main body
def cls(r):
    nb = r.get("main_body_tokens", 0)
    if r["has_helpers"] or nb > 40:
        return None
    body = r.get("main_body", "")
    for t in ("rfl", "decide", "native_decide", "norm_num", "simp", "omega", "grind", "aesop", "trivial", "exact", "linarith", "positivity"):
        if re.search(r"(^|[\s(;·])" + re.escape(t) + r"\b", body):
            return t
    return "other"


tiny = Counter()
tiny_src = defaultdict(Counter)
tiny_ids = defaultdict(list)
for r in P:
    c = cls(r)
    if c:
        tiny[c] += 1
        tiny_src[r["src"]][c] += 1
        tiny_ids[c].append(r["id"])
print("\n== one-shot proofs (no helper decls, main body <= 40 tokens):", sum(tiny.values()))
print("  by first automation word:", tiny.most_common())
for s in tiny_src:
    print(f"  {s:10s} {sum(tiny_src[s].values()):6d} of {src[s]:6d}  {dict(tiny_src[s].most_common(6))}")
json.dump(tiny_ids, open(os.path.join(D, "tiny_ids.json"), "w"))

# tactic prevalence (fraction of files using it at least once; total uses)
use = Counter(); tot = Counter()
for r in P:
    for t, c in r["tac"].items():
        use[t] += 1; tot[t] += c
print("\n== tactic prevalence (files using / total occurrences)")
for t, c in use.most_common(60):
    print(f"  {t:18s} {c:6d} {100*c/len(P):5.1f}%  {tot[t]}")

# "closer" profile: which automation appears in each file
prof = Counter()
for r in P:
    prof[tuple(sorted(t for t in AUTO if t in r["tac"]))] += 1
print("\n== top automation profiles")
for k, c in prof.most_common(25):
    print(f"  {c:6d}  {' '.join(k)}")

# Mathlib qualified names
q_use = Counter(); q_tot = Counter()
for r in P:
    for n, c in r["qual"].items():
        if n.startswith("OMA"):
            continue
        q_use[n] += 1; q_tot[n] += c
print("\n== most used qualified names (files / occurrences), top 120")
for n, c in q_use.most_common(120):
    print(f"  {c:6d} {q_tot[n]:8d}  {n}")
json.dump(q_use.most_common(20000), open(os.path.join(D, "qual_counts.json"), "w"))

# exact and near duplicates
for key in ("skel_hash", "tacseq_hash"):
    g = defaultdict(list)
    for r in P:
        if r["ntok"] > 60:
            g[r[key]].append(r["id"])
    big = sorted((v for v in g.values() if len(v) > 1), key=len, reverse=True)
    print(f"\n== identical {key} groups (files > 60 tokens): groups={len(big)} files={sum(map(len, big))}")
    for v in big[:25]:
        print(f"  {len(v):5d}  {v[0]} | {v[1]} | {v[-1]}")
    json.dump(big, open(os.path.join(D, f"dups_{key}.json"), "w"))

# imports
imp = Counter()
for r in P:
    for i in r["imports"]:
        imp["OMAStatements.*" if i.startswith("OMAStatements") else "OMAReductions.*" if i.startswith("OMAReductions") else i] += 1
print("\n== imports", imp.most_common(25))

# local helper names reused across files
names = defaultdict(set)
for r in P:
    for n in r["decl_names"]:
        if n not in ("OMA.solution",):
            names[n].add(r["base"])
top = sorted(names.items(), key=lambda kv: len(kv[1]), reverse=True)[:150]
print("\n== helper declaration names shared across distinct base problems, top 150")
for n, s in top:
    print(f"  {len(s):5d}  {n}")
json.dump({n: len(s) for n, s in names.items() if len(s) >= 3}, open(os.path.join(D, "helper_name_counts.json"), "w"))

# credits
cr = Counter(r["credit"] for r in P)
print("\n== credited handles: distinct", len(cr), "top", cr.most_common(15))
