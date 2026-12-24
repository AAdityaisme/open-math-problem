"""Machine check of the constructions in conjectures/nathanson-partition-order-3/RESULT.md, as written there.
Usage: verify_final.py SEED N_MINIMAL N_NONMINIMAL
For random eventually periodic 3-colourings:
  minimal side  : for every a in A below AMAX, build the set R of the proposition that applies
                  (C, D1, D3) and check by exact counting that n = a + sum_{b in R} 2^b (+ random extra
                  bits in the two other colours) has exactly one representation; for D2 and D4 check the
                  special n = 3 + 2^r.
  non-minimal   : for every witness p <= PMAX check E_{2^(p+1)} lies in [0, 2^(p+3)].
Exact counting: P[3][n] = number of ordered triples in A^3 with sum n (FFT, rounded, integers)."""
import random, sys
import numpy as np
from nath import class_fn, build_f, powers, Ea
L = 20; N = 1 << L; AMAX = 400; PMAX = 9

def colour(pre, per, n):
    p, m = len(pre), len(per)
    return [pre[b] if b < p else per[(b - p) % m] for b in range(n)]
def rel(w, y, x):
    n = len(w) - 2
    return x != y and w[0] != y and all(w[b - 1] == x for b in range(1, n) if w[b] == y)
def witness_ps(w, x, y):
    return [p for p in range(len(w) - 2) if w[p] == x and (w[p + 1] == x or (p >= 1 and w[p + 1] != y))]
def run_below(w, b, pred):
    out = []; q = b - 1
    while q >= 0 and pred(w[q]): out.append(q); q -= 1
    return out
def first(w, col, cond=lambda b: True):
    return next(b for b in range(len(w) - 2) if w[b] == col and cond(b))
def supp(a): return [b for b in range(a.bit_length()) if (a >> b) & 1]

def R_C(w, a, i, j, k):
    b0 = min(supp(a))
    b1 = first(w, j, lambda b: b == 0 or w[b - 1] != i)
    b2 = first(w, k, lambda b: b == 0 or w[b - 1] != i)
    b3 = first(w, k, lambda b: b == 0 or w[b - 1] != j)
    b4 = first(w, j, lambda b: b == 0 or w[b - 1] != k)
    R = {b1, b2, b3, b4} | set(run_below(w, b0, lambda c: c != i))
    if b1 >= 1: R.add(b1 - 1)
    if b2 >= 1: R.add(b2 - 1)
    R |= {q for q in run_below(w, b1, lambda c: c != j) if w[q] == k}
    R |= {q for q in run_below(w, b2, lambda c: c != k) if w[q] == j}
    for (b, own, other) in ((b3, k, j), (b4, j, k)):
        if b >= 1:
            if w[b - 1] == own: R.add(b - 1)
            elif w[b - 1] == i: R |= set(run_below(w, b - 1, lambda c: c == other))
    return R
def R_D1(w, a, x, y, z):
    S = supp(a); b0 = min(S)
    p = next(q for q in S if w[q + 1] == y)
    be = first(w, z, lambda b: b == 0 or w[b - 1] != x)
    bp = first(w, z, lambda b: b == 0 or w[b - 1] != y)
    R = {p + 1, be, bp} | set(run_below(w, b0, lambda c: c != x))
    if p >= 1 and w[p - 1] == z: R.add(p - 1)
    if be >= 1: R.add(be - 1)
    R |= {q for q in run_below(w, be, lambda c: c != z) if w[q] == y}
    return R
def R_D3(w, a, x, y, z):
    b0 = min(supp(a))
    by = first(w, y); mu = first(w, x)
    be = first(w, x, lambda b: b == 0 or w[b - 1] == y)
    R = set(run_below(w, b0, lambda c: c != z)) | {by, by - 1, be, mu}
    if w[0] == x: R.add(0)
    if be >= 1: R.add(be - 1)
    return R

def gen(rng):
    kind = rng.choice(['rand', 'rand', 'blocks', 'blocks', 'blocks'])
    if kind == 'rand':
        pre = [rng.randrange(3) for _ in range(rng.randrange(0, 5))]
        per = [rng.randrange(3) for _ in range(rng.randrange(2, 8))]
    else:   # blocks xy and z, optional start "x z"
        pre = rng.choice([[], [0, 2], [2], [2, 2]])
        per = []
        while len(per) < rng.randrange(3, 8): per += rng.choice([[0, 1], [2], [2]])
        if rng.random() < 0.15: per[rng.randrange(len(per))] = rng.randrange(3)   # perturb
        perm = [0, 1, 2]; rng.shuffle(perm)
        pre = [perm[c] for c in pre]; per = [perm[c] for c in per]
    return tuple(pre), tuple(per)

rng = random.Random(int(sys.argv[1])); want_min = int(sys.argv[2]); want_non = int(sys.argv[3])
st = dict(C=0, D1=0, D2=0, D3=0, D4=0); nmin = nnon = chain = 0; worst = 0.0; nwit = 0
while nmin < want_min or nnon < want_non:
    pre, per = gen(rng)
    if len(set(per)) < 3: continue
    w = colour(pre, per, 3 * L)
    rels = [(y, x) for y in range(3) for x in range(3) if rel(w, y, x)]
    wit = [(x, y, p) for (y, x) in rels for p in witness_ps(w, x, y)]
    if wit:
        if nnon >= want_non: continue
        small = [t for t in wit if t[2] <= PMAX]
        if not small: continue
        f = build_f(class_fn(pre, per), 3, L); P = powers(f, 3, N)
        for (x, y, p) in small:
            idx = np.nonzero(Ea(P, 3, 1 << (p + 1), N))[0]
            mx = int(idx[-1]) if len(idx) else 0
            assert mx <= 1 << (p + 3), ('Theorem N fails', pre, per, p, mx)
            worst = max(worst, mx / (1 << p)); nwit += 1
        nnon += 1; continue
    if nmin >= want_min: continue
    if len(rels) == 2:
        # chain without witness: must be the residue classes mod 3
        assert all(w[b] == w[b % 3] for b in range(3 * L)) and len(set(w[:3])) == 3, ('chain', pre, per)
        if chain == 0:   # Proposition E, once (the partition is always the same one)
            f = build_f(class_fn(pre, per), 3, L); P = powers(f, 3, N)
            for a in range(1, AMAX):
                if not f[a]: continue
                b0 = min(supp(a)); R = {b for b in (b0 - 2, b0 - 1, b0 + 1, b0 + 2) if b >= 0}
                for trial in range(3):
                    bits = set(R) | {q for q in range(L - 1) if w[q] != w[b0] and rng.random() < 0.3 * trial}
                    assert P[3][a + sum(1 << q for q in bits)] == 6, ('E', a)
                st['E'] = st.get('E', 0) + 1
        chain += 1; continue
    f = build_f(class_fn(pre, per), 3, L); P = powers(f, 3, N)
    def check(a, R, cu, cv, tag):
        assert all(w[q] in (cu, cv) for q in R) and max(R) <= L - 3, (tag, pre, per, a, sorted(R))
        for trial in range(3):
            bits = set(R) | {q for q in range(L - 1) if w[q] in (cu, cv) and rng.random() < 0.3 * trial}
            n = a + sum(1 << q for q in bits)
            assert n < N and P[3][n] == 6, (tag, pre, per, a, sorted(R), int(P[3][n]))
        st[tag] += 1
    for a in range(1, AMAX):
        if not f[a]: continue
        i = w[min(supp(a))]; j, k = [c for c in range(3) if c != i]
        if not rels: check(a, R_C(w, a, i, j, k), j, k, 'C'); continue
        y, x = rels[0]; z = 3 - x - y
        if i == y: check(a, R_C(w, a, y, x, z), x, z, 'C')
        elif i == x:
            if any(w[q + 1] == y for q in supp(a)): check(a, R_D1(w, a, x, y, z), y, z, 'D1')
            else:
                assert a == 1 and w[0] == x and w[1] == z
                e1 = Ea(P, 3, 1, N)
                for r in range(2, L - 1):
                    if w[r] == z: assert e1[3 + (1 << r)], ('D2', pre, per, r)
                st['D2'] += 1
        else:
            if a == 2 and w[0] == x:
                assert w[1] == z
                for r in range(2, L - 1):
                    if w[r] == z and w[r - 1] != z: assert P[3][3 + (1 << r)] == 6, ('D4', pre, per, r)
                st['D4'] += 1
            else: check(a, R_D3(w, a, x, y, z), x, y, 'D3')
    nmin += 1
print('minimal colourings', nmin, 'element checks', st, 'chains seen (all = residues mod 3)', chain)
print('non-minimal colourings', nnon, 'witnesses checked', nwit, 'max over witnesses of max(E)/2^p =', worst)
