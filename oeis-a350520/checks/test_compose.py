# Referee test of statement (X) of test_pairs.py in 2-power degree, where exhaustive small pairs
# give no instance with a true hypothesis.  Instances are built as P = A o R, Q = B o R with (A, B)
# a pair having a least common composite (alpha, beta) of degree j0 >= 2 and R any polynomial with
# R' != 0.  Then (alpha, beta) is also the least common composite of (P, Q), because
# u o A o R = v o B o R  iff  u o A = v o B.
#   (X)  deg D^j H + j*Theta_Q < N*Theta_P for all j >= 1 with D^j H != 0   ==>   Theta_alpha < Theta_P
# usage: test_compose.py k NA J degR...
import sys, itertools
from fractions import Fraction as Fr
from reflib import *

k, NA, J = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); degRs = [int(x) for x in sys.argv[4:]]
F = GF(k)
polys = [[0] + list(mid) + [1] for mid in itertools.product(range(F.q), repeat=NA - 1)]
polys = [P for P in polys if hasse(P, 1)]
pw = [powers(F, P, J) for P in polys]
base = []
for a in range(len(polys)):
    for b in range(a + 1, len(polys)):
        degs, alpha, beta = common_composites(F, pw[a], pw[b], J)
        if alpha is not None and deg(alpha) >= 2 and hasse(alpha, 1): base.append((polys[a], polys[b], alpha, beta))
print('GF(%d): %d base pairs (A,B) of degree %d with separable least common composite of degree 2..%d' % (F.q, len(base), NA, J))
def hyp(P, Q, thP, thQ, N):
    H = padd(P, Q)
    return all(Fr(deg(hasse(H, j))) + j * thQ < N * thP for j in range(1, deg(H) + 1) if hasse(H, j))
for dR in degRs:
    true = fail = false = false_concl_false = 0; vals = {}
    for mid in itertools.product(range(F.q), repeat=dR - 1):
        R = [0] + list(mid) + [1]
        if not hasse(R, 1): continue
        for A, B, alpha, beta in base:
            P, Q = pcomp(F, A, R), pcomp(F, B, R); N = deg(P)
            thP, thQ = theta(P), theta(Q)
            for (p, q, tp, tq, al) in ((P, Q, thP, thQ, alpha), (Q, P, thQ, thP, beta)):
                ta = theta(al)
                if hyp(p, q, tp, tq, N):
                    true += 1; key = (str(tp), str(ta)); vals[key] = vals.get(key, 0) + 1
                    if not ta < tp: fail += 1; print('X FAIL', pstr(p), pstr(q), pstr(al), tp, tq, ta)
                else:
                    false += 1; false_concl_false += not ta < tp
    print('  deg R = %d (N = %d): hypothesis true in %d ordered cases, conclusion false in %d; hypothesis false in %d, conclusion also false in %d'
          % (dR, NA * dR, true, fail, false, false_concl_false))
    print('     (Theta_P, Theta_alpha) seen with true hypothesis:', dict(sorted(vals.items())))
