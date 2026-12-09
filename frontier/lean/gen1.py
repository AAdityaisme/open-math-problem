"""Level-1 proof generator: Kimberling gap conjectures that no residue case split can prove.

For a greedy avoidance sequence with maps 2y+b and 3y+b', membership on one residue class mod 6
(the class of a fixed point of one of the maps) is the parity of a p-adic valuation ("chain
lemma").  With that lemma, a case split on residues settles the gap conjecture at unfolding
depth <= 3.  This script finds the case split and writes a self-contained Lean file.

Reuses the OEIS-faithful definitions and final assembly of route 2 (gen_lean.py)."""
import sys, os, itertools, re
sys.path.insert(0, os.path.expanduser('~/code/conjectures-scratch/route2/lean'))
import gen_lean as G

X0 = 60          # windows starting below X0 are checked by evaluation
KMAX = 3         # unfolding depth
MAXMOD = 6**4 * 64

# entry: (base, complement, f=(a,b), g=(a,b), D, allowed)   -- f must satisfy y < f y for y >= 1
TARGETS = {
 'A325445': ('A325417', 'A325418', (2, 0), (3, 1), 6, [1, 2, 3, 4, 6]),
 'A325497': ('A077477', 'A325422', (2, 1), (3, 1), 6, [1, 2, 3, 4, 6]),
 'A325527': ('A325462', None,      (2, 0), (3, -1), 6, [1, 2, 3, 4, 6]),
 'A325529': ('A325464', None,      (2, 0), (3, -2), 5, [1, 2, 3, 4, 5]),
 'A325531': ('A325440', None,      (3, -1), (2, -1), 6, [1, 2, 3, 4, 6]),
}

def vp(n, p):
    assert n != 0
    c = 0
    while n % p == 0: n //= p; c += 1
    return c
def addc(e, c):
    return e if c == 0 else (f"{e} + {c}" if c > 0 else f"{e} - {-c}")

class Sys:
    def __init__(self, f, g):
        self.maps = [('f',) + f, ('g',) + g]
        two = [m for m in self.maps if m[1] == 2][0]; three = [m for m in self.maps if m[1] == 3][0]
        self.two, self.three = two, three
        b, bp = two[2], three[2]
        self.chains = {}      # class mod 6 -> (p, shift): Mem n <-> v_p(n + shift) even
        if (b + bp) % 3 != 0:
            cls = [r for r in range(6) if r % 3 == (-b) % 3 and r % 2 == b % 2][0]
            self.chains[cls] = (2, b)
        if bp % 2 == 0:
            phi = -bp // 2
            cls = [r for r in range(6) if r % 2 == (b + 1) % 2 and r % 3 == bp % 3][0]
            self.chains[cls] = (3, -phi)
    def chi(self, N):
        c = bytearray(N + 1)
        for n in range(1, N + 1):
            v = 1
            for (_, a, b) in self.maps:
                if (n - b) % a == 0 and 1 <= (n - b) // a < n and c[(n - b) // a]: v = 0
            c[n] = v
        return c

class Leaf:
    def __init__(self, M, r0, r, keys, branches): self.M, self.r0, self.r, self.keys, self.branches = M, r0, r, keys, branches

def solve(S, M, r0, D, excl):
    """Try to settle the class x = M k + r (r >= X0). Returns a Leaf or None."""
    r = r0
    while r < X0: r += M
    def pre(node):
        A, B = node; out = []
        for i, (_, a, b) in enumerate(S.maps):
            if A % a: return None
            if (B - b) % a == 0: out.append((i, (A // a, (B - b) // a)))
        return out
    def ev(node, depth, assign, keys):
        A, B = node
        if A % 6: return (None, None)
        c = B % 6
        if c in S.chains:
            p, sh = S.chains[c]; t = B + sh
            if vp(t, p) < vp(A, p):
                j = vp(t, p); return (1 if j % 2 == 0 else 0, ('ck', p, j))
            key = (p, (M // A) * t); keys.add(key)
            if key not in assign: return (None, None)
            par = (assign[key] + vp(M // A, p) + vp(M, p)) % 2
            return (1 if par == 0 else 0, ('key', p, key))
        ps = pre(node)
        if ps is None: return (None, None)
        if not ps: return (1, ('free',))
        if depth == 0: return (None, None)
        res = [(i, ch) + ev(ch, depth - 1, assign, keys) for (i, ch) in ps]
        for (i, ch, v, ct) in res:
            if v == 1: return (0, ('out', i, ch, ct))
        if all(v == 0 for (_, _, v, _) in res): return (1, ('in', [(ch, ct) for (_, ch, _, ct) in res]))
        return (None, None)
    for depth in range(KMAX + 1):
        keys = set()
        for d in range(D + 1): ev((M, r + d), depth, {}, keys)
        keys = sorted(keys)
        if len(set(p for p, _ in keys)) < len(keys): return None      # two keys of one prime: refine
        branches = []
        for bits in itertools.product([0, 1], repeat=len(keys)):
            assign = dict(zip(keys, bits)); ks = set()
            w = [ev((M, r + d), depth, assign, ks) for d in range(D + 1)]
            v = [a for a, _ in w]
            if v[0] == 1: branches.append((bits, w, 'vac', None)); continue
            zs = [d for d in range(1, D + 1) if v[d] == 0]
            if not zs: break
            ex = []
            for gp in excl:
                lo = [d for d in zs if d < gp]
                if lo: ex.append(('lo', lo[0]))
                elif v[gp] == 1: ex.append(('mem', gp))
                else: ex = None; break
            if ex is None: break
            branches.append((bits, w, zs[0], ex))
        else:
            return Leaf(M, r0, r, keys, branches)
    return None

def build_tree(S, D, excl):
    """Adaptive refinement of residue classes. Returns nested structure and list of leaves."""
    leaves = []
    def rec(M, r0):
        if M % 6 == 0:
            L = solve(S, M, r0, D, excl)
            if L: leaves.append(L); return ('leaf', M, r0)
        if M > MAXMOD: raise SystemExit(f'class {r0} mod {M} not settled')
        p = 6 if M == 1 else (2 if vp(M, 2) <= vp(M, 3) else 3)
        return ('split', M, r0, p, [rec(M * p, r0 + i * M) for i in range(p)])
    return rec(1, 0), leaves

def leaf_lean(S, L, D, excl):
    M, r = L.M, L.r
    def expr(node):
        A, B = node
        if A == M and r <= B <= r + D: return f"{M} * k + {r}" + (f" + {B - r}" if B > r else "")
        return f"{A} * k + {B}"
    out = [f"lemma leaf_{M}_{L.r0} (x : ℕ) (hx : IsCompl f g x) (hx0 : {X0} ≤ x) (hr : x % {M} = {L.r0}) : Claim x := by",
           f"  obtain ⟨k, rfl⟩ : ∃ k, x = {M} * k + {r} := ⟨(x - {r}) / {M}, by omega⟩"]
    def kexpr(key):
        p, c = key; s = vp(M, p)
        return f"{M // p**s} * k + {c // p**s}"
    def branch(bits, w, wit, ex, ind):
        lines = []; done = {}
        assign = dict(zip(L.keys, bits))
        def prove(node, val, cert):
            if node in done: return done[node]
            A, B = node; E = expr(node); nm = ('m' if val else 'n') + f"{A}_{B}"
            kind = cert[0]
            if kind == 'free':
                lines.append(f"have {nm} : Mem ({E}) := mem_free (by omega) (by omega) (by omega)")
            elif kind == 'ck':
                _, p, j = cert; sh = S.chains[B % 6][1]; T = addc(E, sh); P = p**j
                u = f"{A // P} * k + {(B + sh) // P}"
                args = f"{j} {P} ({T}) ({u}) (by norm_num) (by norm_num) (by omega) (by omega)"
                if val: lines.append(f"have {nm} : Mem ({E}) := (chain{p} ({E}) (by omega) (by omega)).2 (Lvl1.val{p}_even {args})")
                else: lines.append(f"have {nm} : ¬ Mem ({E}) := chain{p}_not ({E}) (by omega) (by omega) (Lvl1.val{p}_odd {args})")
            elif kind == 'key':
                _, p, key = cert; sh = S.chains[B % 6][1]; T = addc(E, sh); q1 = M // A; s = vp(M, p)
                a1, b1 = vp(q1, 2), vp(q1, 3)
                e2 = f"{s} 0" if p == 2 else f"0 {s}"
                rel = f"have := Lvl1.val{p}_rel {a1} {b1} {e2} {q1} {p**s} ({T}) ({kexpr(key)}) (by norm_num) (by norm_num) (by omega) (by omega) (by omega); omega"
                if val: lines.append(f"have {nm} : Mem ({E}) := (chain{p} ({E}) (by omega) (by omega)).2 (by {rel})")
                else: lines.append(f"have {nm} : ¬ Mem ({E}) := chain{p}_not ({E}) (by omega) (by omega) (by {rel})")
            elif kind == 'out':
                _, i, ch, ct = cert; c = prove(ch, 1, ct); F = S.maps[i][0]
                lines.append(f"have {nm} : ¬ Mem ({E}) := not_mem_of_pre f g {c} (by omega) ({'Or.inl' if i == 0 else 'Or.inr'} (by simp only [{F}]; omega))")
            elif kind == 'in':
                cs = [prove(ch, 0, ct) for ch, ct in cert[1]]
                lines.append(f"have {nm} : Mem ({E}) := mem_in{len(cs)} (by omega) {' '.join(cs)} (fun y _ h => by simp only [f, g] at h; omega)")
            done[node] = nm; return nm
        if wit == 'vac':
            m0 = prove((M, r), 1, w[0][1]); lines.append(f"exact absurd {m0} hx.2")
        else:
            nw = prove((M, r + wit), 0, w[wit][1])
            parts = [f"⟨{wit}, by omega, by omega, ⟨by omega, {nw}⟩⟩"]
            for (kind, d), gp in zip(ex, excl):
                if kind == 'lo':
                    nd = prove((M, r + d), 0, w[d][1]); parts.append(f"Or.inl ⟨{d}, by omega, by omega, ⟨by omega, {nd}⟩⟩")
                else:
                    md = prove((M, r + d), 1, w[d][1]); parts.append(f"Or.inr (fun h => h.2 {md})")
            lines.append("exact " + (parts[0] if len(parts) == 1 else "⟨" + ", ".join(parts) + "⟩"))
        return [ind + l for l in lines]
    def split(i, bits, ind):
        if i == len(L.keys):
            b = [br for br in L.branches if br[0] == bits][0]
            return branch(*b, ind)
        p = L.keys[i][0]; res = [ind + f"rcases Nat.mod_two_eq_zero_or_one (padicValNat {p} ({kexpr(L.keys[i])})) with hP{p} | hP{p}"]
        for v in (0, 1):
            sub = split(i + 1, bits + (v,), ind + "  ")
            res.append(ind + "· " + sub[0].strip()); res += sub[1:]
        return res
    return "\n".join(out + split(0, (), "  "))

def chain_lean(S, p):
    two, three = S.two, S.three
    if p == 2: me, other = two, three
    else: me, other = three, two
    F, a, b = me; Fo, ao, bo = other
    cls = [c for c, (pp, _) in S.chains.items() if pp == p][0]; sh = S.chains[cls][1]
    Tn, Ty = addc("n", sh), addc("y", sh)
    bpos, bneg = max(b, 0), max(-b, 0)
    proj = '.1' if F == 'f' else '.2'
    bul = {F: ["simp only [%s] at hF" % F, "have e : y' = y := by omega", "subst e", "exact hmy hm'"],
           Fo: ["simp only [%s] at hF" % Fo, "omega"]}
    rel = f"Lvl1.val{p}_rel 0 0 {'1 0' if p == 2 else '0 1'} 1 {p} ({Tn}) ({Ty}) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)"
    L = [f"/-- Chain lemma at the fixed point of `y ↦ {a}y{b:+d}`: on the class `{cls} mod 6`, membership is the",
         f"parity of the exponent of {p} in `{Tn}`. -/",
         f"theorem chain{p} : ∀ n, 2 ≤ n → n % 6 = {cls} → (Mem n ↔ padicValNat {p} ({Tn}) % 2 = 0) := by",
         "  intro n",
         "  induction n using Nat.strong_induction_on with",
         "  | _ n ih =>",
         "    intro hn hc",
         f"    obtain ⟨y, hy⟩ : ∃ y, n + {bneg} = {a} * y + {bpos} := ⟨(n + {bneg} - {bpos}) / {a}, by omega⟩",
         "    have hy1 : 1 ≤ y := by omega",
         "    have hyn : y < n := by omega",
         "    have hstep : Mem n ↔ ¬ Mem y := by",
         "      constructor",
         "      · intro hm hmy",
         f"        exact (((mem_range_iff f g n).1 hm).2 y hyn hmy){proj} (by simp only [{F}]; omega)",
         "      · intro hmy",
         "        refine (mem_range_iff f g n).2 ⟨by omega, fun y' hy' hm' => ⟨fun hF => ?_, fun hF => ?_⟩⟩"]
    for nm in ('f', 'g'):
        L.append("        · " + bul[nm][0]); L += ["          " + s for s in bul[nm][1:]]
    L += [f"    have hval := {rel}",
          f"    by_cases hpar : ({Ty}) % {p} = 0",
          "    · have hi := ih y hyn (by omega) (by omega)",
          "      rw [hstep, hi]",
          "      constructor <;> intro h <;> omega",
          f"    · have hfree : Mem y := mem_free hy1 (by omega) (by omega)",
          f"      have hv0 : padicValNat {p} ({Ty}) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)",
          "      rw [hstep]",
          "      exact ⟨fun h => absurd hfree h, fun h => by omega⟩",
          "",
          f"lemma chain{p}_not (n : ℕ) (hn : 2 ≤ n) (hc : n % 6 = {cls}) (hv : padicValNat {p} ({Tn}) % 2 = 1) : ¬ Mem n :=",
          f"  fun h => by have := (chain{p} n hn hc).1 h; omega", ""]
    return "\n".join(L)

def lib_lean(S, D, excl):
    (_, af, bf), (_, ag, bg) = S.maps
    claim = f"(∃ e, 0 < e ∧ e ≤ {D} ∧ IsCompl f g (x + e))"
    for gp in excl: claim += f" ∧\n    ((∃ e, 0 < e ∧ e < {gp} ∧ IsCompl f g (x + e)) ∨ ¬ IsCompl f g (x + {gp}))"
    L = ["/-- Membership in the base sequence. -/",
         "abbrev Mem (n : ℕ) : Prop := n ∈ Set.range (seq f g)", "",
         "/-- A number with no preimage under either map is a member. -/",
         f"lemma mem_free {{n : ℕ}} (h1 : 1 ≤ n) (hf : n % {af} ≠ {bf % af}) (hg : n % {ag} ≠ {bg % ag}) : Mem n :=",
         "  mem_of_noPre f g h1 (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)", "",
         "/-- A number whose only preimage is a non-member is a member. -/",
         "lemma mem_in1 {n p : ℕ} (h1 : 1 ≤ n) (hp : ¬ Mem p)",
         "    (hu : ∀ y, y < n → (f y = n ∨ g y = n) → y = p) : Mem n :=",
         "  (mem_range_iff f g n).2 ⟨h1, fun y hy hm =>",
         "    ⟨fun hF => hp (hu y hy (Or.inl hF) ▸ hm), fun hF => hp (hu y hy (Or.inr hF) ▸ hm)⟩⟩", "",
         "/-- A number whose two preimages are non-members is a member. -/",
         "lemma mem_in2 {n p q : ℕ} (h1 : 1 ≤ n) (hp : ¬ Mem p) (hq : ¬ Mem q)",
         "    (hu : ∀ y, y < n → (f y = n ∨ g y = n) → y = p ∨ y = q) : Mem n :=",
         "  (mem_range_iff f g n).2 ⟨h1, fun y hy hm =>",
         "    ⟨fun hF => (hu y hy (Or.inl hF)).elim (fun e => hp (e ▸ hm)) (fun e => hq (e ▸ hm)),",
         "     fun hF => (hu y hy (Or.inr hF)).elim (fun e => hp (e ▸ hm)) (fun e => hq (e ▸ hm))⟩⟩", ""]
    for p in sorted(set(pp for pp, _ in S.chains.values())): L.append(chain_lean(S, p))
    L += ["/-- What has to be shown at a non-member `x`: the next non-member is within reach, and not at",
          "an excluded distance. -/",
          f"abbrev Claim (x : ℕ) : Prop :=\n  {claim}", ""]
    return "\n".join(L)

def dispatch_lean(tree):
    def rec(t, ind):
        if t[0] == 'leaf': return [ind + f"exact leaf_{t[1]}_{t[2]} x hx hx0 h"]
        _, M, r0, p, kids = t
        alts = " ∨ ".join(f"x % {M * p} = {r0 + i * M}" for i in range(p))
        res = [ind + f"rcases (by omega : {alts}) with " + " | ".join(["h"] * p)]
        for k in kids:
            sub = rec(k, ind + "  "); res.append(ind + "· " + sub[0].strip()); res += sub[1:]
        return res
    return "\n".join([f"lemma core (x : ℕ) (hx : IsCompl f g x) (hx0 : {X0} ≤ x) : Claim x := by"] + rec(tree, "  "))

def small_lean(S, D, excl):
    """Membership of every n < X0 + D + 1 from the recursion (no evaluation), then the claim for x < X0."""
    N = X0 + D + 1; c = S.chi(N)
    L = []
    for n in range(1, N + 1):
        ps = [(i, (n - b) // a) for i, (_, a, b) in enumerate(S.maps) if (n - b) % a == 0 and 1 <= (n - b) // a < n]
        if not ps:
            assert c[n]
            L.append(f"lemma s{n} : Mem {n} := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)")
        elif any(c[p] for _, p in ps):
            assert not c[n]
            i, p = [(i, p) for i, p in ps if c[p]][0]
            L.append(f"lemma s{n} : ¬ Mem {n} := not_mem_of_pre f g s{p} (by norm_num) ({'Or.inl' if i == 0 else 'Or.inr'} (by norm_num [{S.maps[i][0]}]))")
        else:
            assert c[n]
            L.append(f"lemma s{n} : Mem {n} := mem_in{len(ps)} (by norm_num) {' '.join(f's{p}' for _, p in ps)} (fun y h1 h => by simp only [f, g] at h; omega)")
    L += ["", f"lemma core_small (x : ℕ) (hx : IsCompl f g x) (hx0 : x < {X0}) : Claim x := by", "  interval_cases x"]
    for x in range(X0):
        if x == 0: L.append("  · exact absurd hx.1 (by norm_num)"); continue
        if c[x]: L.append(f"  · exact absurd s{x} hx.2"); continue
        zs = [d for d in range(1, D + 1) if not c[x + d]]
        parts = [f"⟨{zs[0]}, by norm_num, by norm_num, ⟨by norm_num, s{x + zs[0]}⟩⟩"]
        for gp in excl:
            lo = [d for d in zs if d < gp]
            if lo: parts.append(f"Or.inl ⟨{lo[0]}, by norm_num, by norm_num, ⟨by norm_num, s{x + lo[0]}⟩⟩")
            else:
                assert c[x + gp]; parts.append(f"Or.inr (fun h => h.2 s{x + gp})")
        L.append("  · exact " + (parts[0] if len(parts) == 1 else "⟨" + ", ".join(parts) + "⟩"))
    return "\n".join(L)

def window_block(S, D, excl):
    tree, leaves = build_tree(S, D, excl)
    st = {'leaves': len(leaves), 'maxmod': max(l.M for l in leaves), 'keyed': sum(1 for l in leaves if l.keys)}
    parts = [lib_lean(S, D, excl)] + [leaf_lean(S, l, D, excl) + "\n" for l in leaves] + [dispatch_lean(tree), "", small_lean(S, D, excl), ""]
    acc = ".1" if excl else ""
    parts += [f"lemma window (x : ℕ) (hx : IsCompl f g x) : ∃ e, 0 < e ∧ e ≤ {D} ∧ IsCompl f g (x + e) := by",
              f"  rcases Nat.lt_or_ge x {X0} with h | h",
              f"  · exact (core_small x hx h){acc}", f"  · exact (core x hx h){acc}"]
    return "\n".join(parts), st

def excl_block(excl, gp):
    i = excl.index(gp); acc = ".2" + ("" if i == len(excl) - 1 else ".1") if len(excl) > 1 and i > 0 else (".2" if len(excl) == 1 else ".2.1")
    return "\n".join([f"lemma no_gap_{gp} (x : ℕ) (hx : IsCompl f g x) : (∃ e, 0 < e ∧ e < {gp} ∧ IsCompl f g (x + e)) ∨ ¬ IsCompl f g (x + {gp}) := by",
                      f"  rcases Nat.lt_or_ge x {X0} with h | h",
                      f"  · exact (core_small x hx h){acc}", f"  · exact (core x hx h){acc}"])

def build(entry):
    base, comp, f, g, D, T = TARGETS[entry]
    comp = comp or re.search(r'A\d{6}', G.name(entry)).group(0)
    S = Sys(f, g); excl = [d for d in range(1, D + 1) if d not in T]
    stats = {}
    def my_window(maps, D_, side):
        txt, st = window_block(S, D, excl); stats.update(st); return txt
    G.window_lemma = my_window
    G.excl_lemma = lambda maps, gp: excl_block(excl, gp)
    G.ENTRIES[entry] = (base, G.name(base).strip(), comp, G.lin(*f), G.lin(*g), D, T)
    txt = G.build(entry)
    lvl = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'Lvl1.lean')).read()
    marker = f"namespace {entry}\n"
    assert marker in txt
    txt = txt.replace(marker, lvl + "\n" + marker, 1)
    note = ("\nThis conjecture has no proof by unfolding the recursion and splitting into residue classes\n"
            "(see `GhostA077477.lean` for the obstruction in one case).  The proof below adds one lemma per\n"
            "fixed point of the maps (`chain2`, `chain3`): on one residue class, membership is the parity of\n"
            "a p-adic valuation.  With it a residue case split settles the statement. -/")
    txt = txt.replace(" -/", note, 1)
    return txt, stats

if __name__ == '__main__':
    for e in (sys.argv[1:] or TARGETS):
        txt, st = build(e)
        open(f'{e}.lean', 'w').write(txt)
        print('wrote', e, st, len(txt.splitlines()), 'lines', flush=True)
