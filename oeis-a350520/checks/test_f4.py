# Referee test: over GF(2^k), k >= 2, where Theorem 1 is false, find every collision f(f) = g(g)
# (monic, same degree n, f' != 0, f - g not constant) and follow the proof of PROOF.md on it
# (with s = T, P = f, Q = g) to see which numbered step is the first to fail.
# usage: test_f4.py k n [maxm]
# For each such pair:
#   2.1  least common composite (alpha, beta), j0; pattern of degrees 0, j0, 2 j0, ...
#   2.2  c0 with f = c0 o alpha, g = c0 o beta; alpha o c0 o alpha = beta o c0 o beta; alpha', c0' != 0
#   2.3  join graph on completely split fibres of r0 = alpha o f (connected?)
#   B    Theta_f = Theta_g ?   J_f = J_g (3.1) ?   "consequently": deg D^j H < (n-j) Theta for all j ?
#   4.1  (only its hypothesis-level form) the term bound deg D^j H + j Theta_g < n Theta_f for all j ?
#   4.2  Theta_alpha < Theta_f ?
import sys, itertools
from fractions import Fraction as Fr
from reflib import *

k, n = int(sys.argv[1]), int(sys.argv[2])
maxm = int(sys.argv[3]) if len(sys.argv) > 3 else 12
F = GF(k)

def decompose(u, alpha):
    """a with u = a o alpha, or None (alpha monic)."""
    d = deg(alpha); a = []
    while u:
        # divide u by alpha
        qt = [0] * max(0, len(u) - d); r = list(u)
        for i in range(len(u) - 1, d - 1, -1):
            c = r[i]
            if c:
                qt[i - d] = c
                for j in range(d + 1): r[i - d + j] ^= F.mul(c, alpha[j])
        r = trim(r)
        if deg(r) > 0: return None
        a.append(r[0] if r else 0)
        u = trim(qt)
    return trim(a)

big = {}
def bigfield(m):
    if m not in big:
        B = GF(m); modbits = [PRIM[k] >> i & 1 for i in range(k + 1)]
        e = next(x for x in range(2, B.q) if peval(B, modbits, x) == 0)
        emb = [0] * F.q
        for c in range(F.q):
            v = 0
            for i in range(k):
                if c >> i & 1: v ^= B.pw(e, i)
            emb[c] = v
        big[m] = (B, emb)
    return big[m]
def components(B, Pb, Qb, verts):
    par = {v: v for v in verts}
    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for poly in (Pb, Qb):
        first = {}
        for v in verts:
            y = peval(B, poly, v)
            if y in first: par[find(v)] = find(first[y])
            else: first[y] = v
    return len({find(v) for v in verts})
def join_test(P, Q, r0):
    t = c = 0
    for m in range(k, maxm + 1, k):
        B, emb = bigfield(m)
        Pb, Qb, rb = [emb[x] for x in P], [emb[x] for x in Q], [emb[x] for x in r0]
        fib = {}
        for x in range(B.q): fib.setdefault(peval(B, rb, x), []).append(x)
        for val, verts in fib.items():
            if len(verts) == deg(r0): t += 1; c += components(B, Pb, Qb, verts) == 1
        if t >= 3: break
    return t, c

seen = {}; total = 0; insep_pairs = 0; const_pairs = 0; pairs = []
for f in monic(F, n):
    total += 1
    key = tuple(pcomp(F, f, f))
    for g in seen.get(key, []):
        H = padd(f, g)
        if deg(H) <= 0: const_pairs += 1
        elif not hasse(f, 1): insep_pairs += 1
        else: pairs.append((g, f))
    seen.setdefault(key, []).append(f)
print('GF(%d) n=%d: %d monic polynomials, %d distinct f(f); collision pairs: %d with f-g constant, '
      '%d with f\'=0 and f-g not constant (outside Theorem 1), %d with f\'!=0 and f-g not constant (counterexamples to Theorem 1 over this field)'
      % (F.q, n, total, len(seen), const_pairs, insep_pairs, len(pairs)))
st = dict(L21=0, dual=0, L23t=0, L23c=0, thEq=0, Jeq=0, conseq=0, bound=0, p42=0, j0=dict())
shown = 0
for P, Q in pairs:
    N = n; H = padd(P, Q)
    assert hasse(Q, 1)
    powP, powQ = powers(F, P, N), powers(F, Q, N)
    degs, alpha, beta = common_composites(F, powP, powQ, N)
    j0 = deg(alpha); st['j0'][j0] = st['j0'].get(j0, 0) + 1
    st['L21'] += degs == list(range(0, N + 1, j0))
    c0 = decompose(P, alpha); c0b = decompose(Q, beta)
    dual = (c0 is not None and c0 == c0b and bool(hasse(alpha, 1)) and bool(hasse(c0, 1)) and
            pcomp(F, alpha, pcomp(F, c0, alpha)) == pcomp(F, beta, pcomp(F, c0, beta)))
    st['dual'] += dual
    r0 = pcomp(F, alpha, P)
    t, c = join_test(P, Q, r0); st['L23t'] += t; st['L23c'] += c
    thP, thQ = theta(P), theta(Q); th = max(thP, thQ)
    thEq = thP == thQ; Jeq = Jset(P, th) == Jset(Q, th)
    conseq = all(Fr(deg(hasse(H, j))) < (N - j) * th for j in range(1, N) if hasse(H, j))
    bound = all(Fr(deg(hasse(H, j))) + j * thQ < N * thP for j in range(1, N) if hasse(H, j))
    p42 = j0 >= 2 and theta(alpha) < thP
    st['thEq'] += thEq; st['Jeq'] += Jeq; st['conseq'] += conseq; st['bound'] += bound; st['p42'] += p42
    if shown < 6:
        shown += 1
        print('   f=%s g=%s  alpha=%s beta=%s c0=%s  Theta_f=%s Theta_g=%s J_f=%s J_g=%s  dual-ok=%s  '
              '(3.1)=%s consequently=%s  Theta_alpha=%s  4.2=%s' %
              (pstr(P), pstr(Q), pstr(alpha), pstr(beta), pstr(c0) if c0 else None, thP, thQ, sorted(Jset(P, th)), sorted(Jset(Q, th)),
               dual, Jeq, conseq, theta(alpha) if j0 >= 2 else None, p42))
m = len(pairs)
if m:
    print('   of these %d pairs: Lemma 2.1 pattern holds %d; dual (2.2) is a twisted collision %d; j0 histogram %s' % (m, st['L21'], st['dual'], st['j0']))
    print('   Lemma 2.3 on split fibres: tested %d, connected %d' % (st['L23t'], st['L23c']))
    print('   Lemma B: Theta_f = Theta_g in %d; J_f = J_g (3.1) in %d; "consequently" deg D^jH < (N-j)Theta holds in %d' % (st['thEq'], st['Jeq'], st['conseq']))
    print('   term bound used in Lemma 4.1 holds in %d; conclusion of Prop 4.2 (Theta_alpha < Theta_f) holds in %d' % (st['bound'], st['p42']))
