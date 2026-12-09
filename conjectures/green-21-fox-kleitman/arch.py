"""Archimedean colourings for a*x + b*y = c*z (a, b, c > 0): colour n by the cell of (log n mod P), with the
circle R/PZ cut into N equal closed cells and each cell given one of r colours by a SAT solver.

For x, y with log x in cell i (+ kP) and log y in cell j, log z = F(log x, log y),
F(v, u) = log((a e^v + b e^u) / c), is increasing in both arguments and F(v + t, u + t) = F(v, u) + t,
so log z lies in [F(i w + kP, j w), F(i w + kP, j w) + w] (w = P / N).  Every cell meeting that interval
(mod P) may not share the colour of cells i and j.  |k| <= K is handled exactly; for |k| > K the range is
inside [i w + log(a/c), (i+1) w + log(a/c) + eps] (k > K) or [j w + log(b/c), (j+1) w + log(b/c) + eps'],
which gives pair constraints.  Intervals are widened by 1e-9 against rounding.

usage: arch.py a b c r P N [K] [--check X]
"""
import sys
from math import exp, floor, log

from pysat.solvers import Solver

PAD = 1e-9


def cells_meeting(lo, hi, P, N):
    w = P / N
    lo, hi = lo - PAD, hi + PAD
    out = set()
    k0 = floor(lo / w)
    for k in range(k0, floor(hi / w) + 1):
        out.add(k % N)
    return out


def constraints(a, b, c, P, N, K):
    w = P / N
    F = lambda v, u: log(a * exp(v - u) + b) + u - log(c)
    tri = set()
    for i in range(N):
        for j in range(N):
            for k in range(-K, K + 1):
                lo = F(i * w + k * P, j * w)
                for l in cells_meeting(lo, lo + w, P, N):
                    tri.add(tuple(sorted({i, j, l})))
    eps = log(1 + (b / a) * exp(w - K * P))
    eps2 = log(1 + (a / b) * exp(-K * P))
    for i in range(N):
        for l in cells_meeting(i * w + log(a / c), (i + 1) * w + log(a / c) + eps, P, N):
            tri.add(tuple(sorted({i, l})))
        for l in cells_meeting(i * w + log(b / c), (i + 1) * w + log(b / c) + eps2, P, N):
            tri.add(tuple(sorted({i, l})))
    return tri


def main():
    a, b, c, r = map(int, sys.argv[1:5])
    P, N = float(sys.argv[5]), int(sys.argv[6])
    K = int(sys.argv[7]) if len(sys.argv) > 7 and not sys.argv[7].startswith("-") else 12
    tri = constraints(a, b, c, P, N, K)
    if any(len(t) == 1 for t in tri):
        print(f"P={P} N={N}: a cell meets itself: UNSAT")
        return
    var = lambda i, k: i * r + k + 1
    cl = [[var(i, k) for k in range(r)] for i in range(N)]
    cl += [[-var(i, k) for i in t] for t in tri for k in range(r)]
    cl.append([var(0, 0)])
    with Solver(name="cadical195", bootstrap_with=cl) as s:
        if not s.solve():
            print(f"P={P} N={N}: UNSAT ({len(tri)} constraints)")
            return
        m = set(l for l in s.get_model() if l > 0)
    col = [next(k for k in range(r) if var(i, k) in m) for i in range(N)]
    print(f"P={P} N={N}: SAT colouring {''.join(map(str, col))}")
    if "--check" in sys.argv:
        X = int(sys.argv[sys.argv.index("--check") + 1])
        chi = lambda n: col[int((log(n) % P) / (P / N)) % N]
        bad = 0
        for x in range(1, X + 1):
            for y in range(1, X + 1):
                s_ = a * x + b * y
                if s_ % c == 0 and chi(x) == chi(y) == chi(s_ // c):
                    bad += 1
        print(f"   integer recheck x, y <= {X}: {bad} monochromatic")


if __name__ == "__main__":
    main()
