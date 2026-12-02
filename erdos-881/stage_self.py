# Self-witnessing level (k = 3).  Fixed L.  Find a nonempty New in [lo, Y] (no elements in (Y, X]) with
#  (i) [N0, X] inside 3(L u New);  (ii) every element a of New has a witness n <= X at order 4 (n not in 4((L u New) \ {a})).
# Usage: stage_self.py N0 lo Y X "L" [want]
import sys, time
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from stage import check
def solve(N0, lo, Y, X, L, want=1, k=3):
    pool = IDPool(); cl = []; Lset = set(L)
    var = lambda v: pool.id(('x', v))
    def lit(v):
        if v in Lset: return True
        if lo <= v <= Y: return var(v)
        return None
    cand = [v for v in range(1, X + 1) if lit(v) is not None]
    z = lambda j, m: pool.id(('z', j, m))
    for j in range(1, k + 1):
        for m in range(1, X + 1):
            ors = [-z(j, m)]; sat = False; l = lit(m)
            if l is True: sat = True
            elif l is not None: ors.append(l)
            if j > 1:
                ors.append(z(j - 1, m))
                for v in cand:
                    if v >= m: break
                    lv = lit(v); t = pool.id(('t', j, m, v)); ors.append(t)
                    cl.append([-t, z(j - 1, m - v)])
                    if lv is not True: cl.append([-t, lv])
            if not sat: cl.append(ors)
    for n in range(N0, X + 1): cl.append([z(k, n)])
    newc = [v for v in range(lo, Y + 1) if v not in Lset]
    cl.append([var(v) for v in newc])
    for a in newc:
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
        cl.append([-var(a)] + ws)
    s = Cadical153(bootstrap_with=cl); res = []
    while len(res) < want and s.solve():
        mset = set(l for l in s.get_model() if l > 0)
        New = [v for v in newc if var(v) in mset]
        res.append(New); s.add_clause([-var(v) if var(v) in mset else var(v) for v in newc])
    return res, len(cl)
if __name__ == '__main__':
    N0, lo, Y, X = [int(v) for v in sys.argv[1:5]]
    L = [int(v) for v in sys.argv[5].split()]; want = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    t = time.time(); res, ncl = solve(N0, lo, Y, X, L, want)
    if not res: print('UNSAT', sys.argv[1:5], 'clauses', ncl, round(time.time() - t), 's', flush=True)
    for New in res:
        miss, out = check(N0, X, L + New, New)
        print('SAT lo', lo, 'Y', Y, 'X', X, 'New =', New, 'check: missed', miss[:5], 'witnesses', out, round(time.time() - t), 's', flush=True)
