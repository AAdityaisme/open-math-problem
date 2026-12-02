# Stage solver (k = 3).  Fixed finite L (elements <= T).  Find New inside [lo, Y] (no elements in (Y, X]) such that
#  (i) every n in [N0, X] is a sum of at most 3 elements of L u New;
#  (ii) every a in U has a witness n <= X: n is not a sum of at most 4 elements of (L u New) \ {a}.
# Usage: stage.py N0 lo Y X "L elements" "U elements" [want]
import sys, time
from pysat.solvers import Cadical153
from pysat.formula import IDPool
def solve(N0, lo, Y, X, L, U, want=1, k=3):
    pool = IDPool(); cl = []
    Lset = set(L)
    var = lambda v: pool.id(('x', v))
    def lit(v):                      # None = false, True = fixed true, int = variable
        if v in Lset: return True
        if lo <= v <= Y: return var(v)
        return None
    cand = [v for v in range(1, X + 1) if lit(v) is not None]
    z = lambda j, m: pool.id(('z', j, m))
    for j in range(1, k + 1):
        for m in range(1, X + 1):
            ors = [-z(j, m)]; sat = False
            l = lit(m)
            if j == 1:
                if l is True: sat = True
                elif l is not None: ors.append(l)
            else:
                ors.append(z(j - 1, m))
                if l is True: sat = True
                elif l is not None: ors.append(l)
                for v in cand:
                    if v >= m: break
                    lv = lit(v)
                    if lv is True: 
                        t = pool.id(('t', j, m, v)); cl.append([-t, z(j - 1, m - v)]); ors.append(t)
                    else:
                        t = pool.id(('t', j, m, v)); cl += [[-t, lv], [-t, z(j - 1, m - v)]]; ors.append(t)
            if not sat: cl.append(ors)
    for n in range(N0, X + 1): cl.append([z(k, n)])
    for a in U:
        y = lambda j, m: pool.id(('y', a, j, m))
        for j in range(1, k + 2):
            for m in range(1, X + 1):
                l = lit(m) if m != a else None
                if l is True: cl.append([y(j, m)])
                elif l is not None: cl.append([-l, y(j, m)])
                if j > 1:
                    cl.append([-y(j - 1, m), y(j, m)])
                    for v in cand:
                        if v >= m: break
                        if v == a: continue
                        lv = lit(v)
                        if lv is True: cl.append([-y(j - 1, m - v), y(j, m)])
                        else: cl.append([-lv, -y(j - 1, m - v), y(j, m)])
        ws = []
        for n in range(a + 1, X + 1):
            w = pool.id(('w', a, n)); ws.append(w); cl.append([-w, -y(k + 1, n)])
        cl.append(ws)
    s = Cadical153(bootstrap_with=cl); res = []
    while len(res) < want and s.solve():
        mset = set(l for l in s.get_model() if l > 0)
        New = [v for v in range(lo, Y + 1) if v not in Lset and var(v) in mset]
        wit = {a: [n for n in range(a + 1, X + 1) if pool.id(('w', a, n)) in mset][:3] for a in U}
        res.append((New, wit)); s.add_clause([-var(v) if var(v) in mset else var(v) for v in range(lo, Y + 1) if v not in Lset])
    return res, len(cl)
def check(N0, X, A, U, k=3):
    A = sorted(set(A)); S = [set([0])]
    for j in range(1, k + 2): S.append(S[-1] | {s + a for s in S[-1] for a in A if s + a <= X})
    miss = [n for n in range(N0, X + 1) if n not in S[k]]
    out = {}
    for a in U:
        B = [v for v in A if v != a]; R = {0}
        for j in range(k + 1): R = R | {s + v for s in R for v in B if s + v <= X}
        out[a] = [n for n in range(a + 1, X + 1) if n not in R][:4]
    return miss, out
if __name__ == '__main__':
    N0, lo, Y, X = [int(v) for v in sys.argv[1:5]]
    L = [int(v) for v in sys.argv[5].split()]; U = [int(v) for v in sys.argv[6].split()]
    want = int(sys.argv[7]) if len(sys.argv) > 7 else 1
    t = time.time(); res, ncl = solve(N0, lo, Y, X, L, U, want)
    if not res: print('UNSAT', sys.argv[1:5], 'clauses', ncl, round(time.time() - t), 's', flush=True)
    for New, wit in res:
        miss, out = check(N0, X, L + New, U)
        print('SAT lo', lo, 'Y', Y, 'X', X, 'New =', New, 'wit', wit, 'check: missed', miss[:5], 'witnesses', out, round(time.time() - t), 's', flush=True)
