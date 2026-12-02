# One SAT call per n: exists sum-free P on [1,n], complete on [N0,n], and a set Q of P
# with |Q|<=J, min Q>=dmin, ratios >=K, such that every representation of n by <=3 elements of P meets Q.
import sys, time
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType


def solve(n, N0, J, dmin, K):
    pool = IDPool()
    p = lambda x: pool.id(('p', x))
    s = lambda x: pool.id(('s', x))
    cl = []
    for x in range(1, n + 1):
        for u in range(1, x // 2 + 1):
            cl.append([-p(u), -p(x - u), -p(x)])
        if x >= N0:
            ors = [p(x)]
            for u in range(1, x // 2 + 1):
                a = pool.id(('a', u, x - u))
                cl += [[-a, p(u)], [-a, p(x - u)]]
                ors.append(a)
            cl.append(ors)
        cl.append([-s(x), p(x)])
        if x < dmin:
            cl.append([-s(x)])
    for x in range(dmin, n + 1):
        for y in range(x + 1, n + 1):
            if y < K * x:
                cl.append([-s(x), -s(y)])
    cl += CardEnc.atmost(lits=[s(x) for x in range(1, n + 1)], bound=J, vpool=pool, encoding=EncType.seqcounter).clauses
    cl.append([-p(n), s(n)])
    for u in range(1, n // 2 + 1):
        cl.append([-p(u), -p(n - u), s(u), s(n - u)])
    for u in range(1, n // 3 + 1):
        for v in range(u, (n - u) // 2 + 1):
            w = n - u - v
            cl.append([-p(u), -p(v), -p(w), s(u), s(v), s(w)])
    sol = Cadical153(bootstrap_with=cl)
    if not sol.solve():
        return None
    m = set(l for l in sol.get_model() if l > 0)
    return [x for x in range(1, n + 1) if p(x) in m], [x for x in range(1, n + 1) if s(x) in m]


if __name__ == '__main__':
    N0, J, dmin, K, nlo, nhi = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
    t = time.time()
    last = None
    hits = []
    for n in range(nlo, nhi + 1):
        r = solve(n, N0, J, dmin, K)
        if r:
            hits.append(n)
            last = (n, r)
    print(f'N0={N0} J<={J} dmin={dmin} K={K} n in [{nlo},{nhi}]: blocked n = {hits}  ({round(time.time()-t)}s)', flush=True)
    if last:
        print('   last:', last, flush=True)
