# Referee tests of PROOF.md sections 2 and 4 on pairs (P, Q) that are NOT twisted collisions.
# Over F_2 no non-trivial twisted collision exists (if the theorem is true), so Lemma 4.1 and
# Proposition 4.2 cannot be tested on collisions.  But their proofs use the collision only through
# the conclusion of Lemma B.  So the chain  Lemma 2.3 + Lemma 4.1 + Prop 4.2  proves this
# statement about ANY pair of monic P, Q of the same degree N >= 2 with P', Q' != 0 over a field
# of characteristic 2, H = P - Q, (alpha, beta) the least common composite, alpha' != 0, j0 >= 2:
#
#   (X)  if  deg D^j H + j*Theta_Q < N*Theta_P  for all j >= 1 with D^j H != 0,
#        then Theta_alpha < Theta_P.
#
# (For N not a power of 2 the hypothesis always holds and (X) says deg alpha is a power of 2.)
# usage: test_pairs.py k N J [maxm]     field GF(2^k), degree N, composites searched up to degree J
# Checks, for every unordered pair of monic P != Q of degree N with P(0) = Q(0) = 0, P', Q' != 0:
#   L21  the degrees at which new common composites appear are exactly 0, j0, 2 j0, ... (Lemma 2.1)
#   X    statement (X), in both orders (P,Q) and (Q,P)
#   L23  Lemma 2.3 at every value c whose r0-fibre splits completely in GF(2^m), m <= maxm: the
#        graph "same P-value or same Q-value" on the fibre is connected.  Control: for the
#        non-minimal composite (T^2+T) o r0 the same graph must have exactly 2 components.
# Normalising P(0) = Q(0) = 0 loses nothing: replacing P by P + c changes alpha to alpha(T - c).
import sys, itertools
from fractions import Fraction as Fr
from reflib import *

k, N, J = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
maxm = int(sys.argv[4]) if len(sys.argv) > 4 else 12
F = GF(k)
polys = [[0] + list(mid) + [1] for mid in itertools.product(range(F.q), repeat=N - 1)]
polys = [P for P in polys if hasse(P, 1)]
pw = [powers(F, P, J) for P in polys]
th = [theta(P) for P in polys]

big = {}
def bigfield(m):
    """GF(2^m) with the embedding of GF(2^k) (k | m) as a list emb[c]."""
    if m not in big:
        B = GF(m)
        if k == 1: emb = [0, 1]
        else:
            modbits = [PRIM[k] >> i & 1 for i in range(k + 1)]
            e = next(x for x in range(2, B.q) if peval(B, modbits, x) == 0)
            emb = [0] * F.q
            for c in range(F.q):
                v = 0
                for i in range(k):
                    if c >> i & 1: v ^= B.pw(e, i)
                emb[c] = v
            for a in range(F.q):
                for b in range(F.q): assert emb[F.mul(a, b)] == B.mul(emb[a], emb[b])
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

def join_test(P, Q, alpha):
    """returns (#split fibres tested, #connected, #control fibres tested, #control with 2 comps)"""
    res = [0, 0, 0, 0]
    r0 = pcomp(F, alpha, P)
    for m in range(k, maxm + 1, k):
        B, emb = bigfield(m)
        Pb, Qb, rb = [emb[c] for c in P], [emb[c] for c in Q], [emb[c] for c in r0]
        fib = {}
        for x in range(B.q): fib.setdefault(peval(B, rb, x), []).append(x)
        for c, verts in fib.items():
            if len(verts) == deg(r0):
                res[0] += 1; res[1] += components(B, Pb, Qb, verts) == 1
        # control: (T^2+T) o r0, fibre over d = c^2 + c is the union of the r0-fibres over c, c+1
        for c, verts in fib.items():
            c2 = c ^ 1
            if c < c2 and c2 in fib and len(verts) == deg(r0) and len(fib[c2]) == deg(r0):
                res[2] += 1; res[3] += components(B, Pb, Qb, verts + fib[c2]) == 2
        if res[0] >= 3 and res[2] >= 1: break
    return res

def hyp(P, Q, thP, thQ):
    H = padd(P, Q)
    return all(Fr(deg(hasse(H, j))) + j * thQ < N * thP for j in range(1, deg(H) + 1) if hasse(H, j))

st = dict(pairs=0, with_cc=0, j0ge2=0, insep=0, L21fail=0, X_hyp_true=0, X_fail=0, hyp_false=0,
          hyp_false_concl_false=0, fib=0, fib_conn=0, ctl=0, ctl_ok=0, nofibre=0)
j0hist = {}; examples = []
for a in range(len(polys)):
    for b in range(a + 1, len(polys)):
        P, Q = polys[a], polys[b]; st['pairs'] += 1
        degs, alpha, beta = common_composites(F, pw[a], pw[b], J)
        if alpha is None:
            if degs != [0]: st['L21fail'] += 1
            continue
        st['with_cc'] += 1; j0 = deg(alpha); j0hist[j0] = j0hist.get(j0, 0) + 1
        if degs != list(range(0, J + 1, j0)): st['L21fail'] += 1; print('L21 FAIL', pstr(P), pstr(Q), degs)
        assert pcomp(F, alpha, P) == pcomp(F, beta, Q)
        if j0 < 2: continue
        st['j0ge2'] += 1
        if not hasse(alpha, 1): st['insep'] += 1; continue
        assert hasse(beta, 1)
        tA, tB = theta(alpha), theta(beta)
        for (p, q, tp, tq, ta) in ((P, Q, th[a], th[b], tA), (Q, P, th[b], th[a], tB)):
            if hyp(p, q, tp, tq):
                st['X_hyp_true'] += 1
                if not ta < tp: st['X_fail'] += 1; print('X FAIL', pstr(p), pstr(q), pstr(alpha), tp, tq, ta)
                elif len(examples) < 4: examples.append((pstr(p), pstr(q), 'alpha=' + pstr(alpha), 'ThP=%s ThQ=%s ThAlpha=%s' % (tp, tq, ta)))
            else:
                st['hyp_false'] += 1
                if not ta < tp: st['hyp_false_concl_false'] += 1
        if not is_pow2(N): assert hyp(P, Q, th[a], th[b]) and hyp(Q, P, th[b], th[a])
        r = join_test(P, Q, alpha)
        st['fib'] += r[0]; st['fib_conn'] += r[1]; st['ctl'] += r[2]; st['ctl_ok'] += r[3]
        if r[0] == 0: st['nofibre'] += 1
        if r[0] != r[1]: print('L23 FAIL', pstr(P), pstr(Q), pstr(alpha), r)
ok = st['L21fail'] == 0 and st['X_fail'] == 0 and st['fib'] == st['fib_conn'] and st['ctl'] == st['ctl_ok']
print('GF(%d) N=%d J=%d maxm=%d: %s' % (F.q, N, J, maxm, 'OK' if ok else 'FAILURE'))
print('   pairs %(pairs)d, with a common composite of degree <= J %(with_cc)d, of those j0>=2: %(j0ge2)d (alpha\'=0 in %(insep)d, skipped)' % st)
print('   j0 histogram', dict(sorted(j0hist.items())), ' Lemma 2.1 pattern failures', st['L21fail'])
print('   (X): hypothesis true in %(X_hyp_true)d ordered cases, conclusion false in %(X_fail)d of them; '
      'hypothesis false in %(hyp_false)d, of which conclusion also false in %(hyp_false_concl_false)d' % st)
print('   Lemma 2.3: split fibres tested %(fib)d, connected %(fib_conn)d; pairs with no split fibre up to maxm: %(nofibre)d; '
      'control fibres %(ctl)d, with exactly 2 components %(ctl_ok)d' % st)
for e in examples: print('   e.g.', *e)
sys.exit(0 if ok else 1)
