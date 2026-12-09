"""Cross-check of odd5.py: solve at odd-part bound M, then brute-force every solution of x + 14y = 2z with x, y <= X
whose odd parts are <= M. usage: odd5_check.py M X"""
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from odd5 import clauses
from pysat.solvers import Solver
M = int(sys.argv[1]); r = 5
cl, var = clauses(M, r)
with Solver(name='cadical195', bootstrap_with=cl) as s:
    assert s.solve()
    m = set(l for l in s.get_model() if l > 0)
f = {n: next(k for k in range(r) if var(n, k) in m) for n in range(1, M + 1, 2)}
def sp(n):
    v = 0
    while n % 2 == 0: n //= 2; v += 1
    return v, n
def col(n):
    v, o = sp(n); return (f[o] + v) % r
checked = bad = 0
X = int(sys.argv[2])
for x in range(2, X + 1, 2):
    for y in range(1, X + 1):
        z = x // 2 + 7 * y
        if all(sp(n)[1] <= M for n in (x, y, z)):
            checked += 1
            if col(x) == col(y) == col(z): bad += 1
print(f"M={M}: brute check of {checked} solutions with odd parts <= M, x,y <= {X}: {bad} monochromatic")
