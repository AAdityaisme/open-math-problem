"""Heuristic probe: is the augmented hypergraph of a*x + b*y = c*z on the S-smooth numbers r-colourable
by a colouring that depends only on the exponent vector modulo m = (m_p)_{p in S}?

Patterns come from the coprime S-unit solutions u + v = w with w <= W (complete lists exist only for
small S; with a finite W this is a probe, not a proof). Positive solutions of a*x + b*y = c*z inside the
S-units correspond to a*x = k*u, b*y = k*v, c*z = k*w; augmented edges add the pairs from x = 0 or y = 0.

usage: torus.py a b c r S W m_1,...,m_k [--show]
"""
import sys
from itertools import product
from math import gcd

from pysat.solvers import Solver


def smooth(primes, n):
    out = [1]
    for p in primes:
        nxt = []
        for v in out:
            while v <= n:
                nxt.append(v)
                v *= p
        out = nxt
    return sorted(out)


def expo(n, S):
    e = []
    for p in S:
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        e.append(k)
    return tuple(e) if n == 1 else None


def unit_solutions(S, W):
    L = smooth(S, W)
    Ls = set(L)
    out = [(0, 1, 1)]
    for i, u in enumerate(L):
        for w in L[i + 1:]:
            v = w - u
            if v >= u and v in Ls and gcd(u, v) == 1:
                out.append((u, v, w))
                if v != u:
                    out.append((v, u, w))
    return out


def patterns(a, b, c, S, W):
    """Exponent patterns (relative vectors) of edges, as frozensets of vectors in Z^k."""
    pats = set()
    for u, v, w in unit_solutions(S, W) + [(1, 0, 1)]:
        x, y, z = u * b * c, v * a * c, w * a * b
        sols = [(x, y, z)]
        pts = [expo(t, S) for t in (x, y, z) if t]
        if any(p is None for p in pts):
            continue
        base = pts[0]
        pats.add(frozenset(tuple(q - b0 for q, b0 in zip(p, base)) for p in pts))
    return pats


def main():
    a, b, c, r = map(int, sys.argv[1:5])
    S = [int(p) for p in sys.argv[5].split(",")]
    W = int(sys.argv[6])
    m = [int(t) for t in sys.argv[7].split(",")]
    pats = patterns(a, b, c, S, W)
    cells = list(product(*[range(k) for k in m]))
    idx = {cell: i for i, cell in enumerate(cells)}
    var = lambda cell, col: idx[cell] * r + col + 1
    cl = [[var(cell, col) for col in range(r)] for cell in cells]
    for P in pats:
        for t in cells:
            pts = {tuple((q + s) % k for q, s, k in zip(p, t, m)) for p in P}
            if len(pts) == 1:
                print(f"pattern {sorted(P)} collapses mod {m}: impossible")
                return
            for col in range(r):
                cl.append([-var(pt, col) for pt in pts])
    cl.append([var(cells[0], 0)])
    print(f"S={S} W={W} patterns={len(pats)} cells={len(cells)} clauses={len(cl)}", flush=True)
    with Solver(name="cadical195", bootstrap_with=cl) as s:
        ok = s.solve()
        print("SAT" if ok else "UNSAT")
        if ok and "--show" in sys.argv:
            mod = set(l for l in s.get_model() if l > 0)
            print({cell: next(col for col in range(r) if var(cell, col) in mod) for cell in cells})


if __name__ == "__main__":
    main()
