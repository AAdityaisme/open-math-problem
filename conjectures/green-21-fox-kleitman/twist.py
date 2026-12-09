"""Search r-colourings of the positive integers avoiding a*x + b*y = c*z of the twisted form
    colour(n) = f(m) + sum_p e_p * v_p(n)  (mod r),   n = (prod_{p in T} p^{v_p(n)}) * m,  gcd(m, T) = 1,
with f free on m <= M and the exponents e_p in Z/r enumerated (all choices up to scaling by units of Z/r).
Constraints come from every positive solution with x, y <= X whose T-free parts are all <= M, so UNSAT for
every exponent choice proves that no colouring of this form exists; a SAT colouring is then rechecked on all
solutions with x, y <= --check (it is only defined where m <= M).

usage: twist.py a b c r T(comma primes) M X [--check X2]
"""
import sys
from itertools import product
from math import gcd

from pysat.solvers import Solver


def split(n, T):
    v = []
    for p in T:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        v.append(e)
    return v, n


def solutions(a, b, c, X):
    for x in range(1, X + 1):
        for y in range(1, X + 1):
            s = a * x + b * y
            if s % c == 0:
                yield x, y, s // c


def main():
    a, b, c, r = map(int, sys.argv[1:5])
    T = list(map(int, sys.argv[5].split(",")))
    M, X = int(sys.argv[6]), int(sys.argv[7])
    check = int(sys.argv[sys.argv.index("--check") + 1]) if "--check" in sys.argv else 0
    sols = []
    ms = set()
    for x, y, z in solutions(a, b, c, X):
        parts = [split(n, T) for n in (x, y, z)]
        if all(m <= M for _, m in parts):
            sols.append(parts)
            ms.update(m for _, m in parts)
    ms = sorted(ms)
    idx = {m: i for i, m in enumerate(ms)}
    var = lambda m, k: idx[m] * r + k + 1
    print(f"T={T} M={M} X={X}: {len(sols)} solutions, {len(ms)} free classes", flush=True)
    units = [u for u in range(1, r) if gcd(u, r) == 1]
    seen = set()
    found = 0
    for e in product(range(r), repeat=len(T)):
        key = min(tuple(u * t % r for t in e) for u in units)
        if key in seen:
            continue
        seen.add(key)
        cl = [[var(m, k) for k in range(r)] for m in ms]
        for parts in sols:
            sh = [sum(ei * vi for ei, vi in zip(e, v)) % r for v, _ in parts]
            for col in range(r):
                cl.append([-var(m, (col - s) % r) for (_, m), s in zip(parts, sh)])
        with Solver(name="cadical195", bootstrap_with=cl) as s:
            ok = s.solve()
            if not ok:
                continue
            mod = set(l for l in s.get_model() if l > 0)
        f = {m: next(k for k in range(r) if var(m, k) in mod) for m in ms}
        found += 1
        print(f"e={e}: SAT  f on first classes: {[(m, f[m]) for m in ms[:24]]}", flush=True)
        if "--dump" in sys.argv:
            print("F", " ".join(f"{m}:{f[m]}" for m in ms), flush=True)
        if check:
            col = lambda n: (f[split(n, T)[1]] + sum(ei * vi for ei, vi in zip(e, split(n, T)[0]))) % r
            bad = [(x, y, z) for x, y, z in solutions(a, b, c, check)
                   if all(split(n, T)[1] in f for n in (x, y, z)) and col(x) == col(y) == col(z)]
            print(f"   recheck on x, y <= {check}: {len(bad)} monochromatic", flush=True)
    print(f"{len(seen)} exponent choices, {found} SAT", flush=True)


if __name__ == "__main__":
    main()
