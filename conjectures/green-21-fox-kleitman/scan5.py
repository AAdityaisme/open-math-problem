"""Scan equations a*x + b*y = c*z for r-colourings of the p-adic class kind (padic.py). Prints the equations
for which no listed class system admits an r-colouring, i.e. the candidates for being r-regular.

usage: scan5.py r N [--jobs 8]           (all primitive non-Rado a <= b, max(a,b,c) <= N)
       scan5.py r "a,b,c;a,b,c"           (a given list)
"""
import sys
from math import gcd
from multiprocessing import Pool

from padic import colour

SYSTEMS = [(p, m, k) for k in (1, 2) for m in (1, 2, 3, 4, 5, 6) for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 61, 71)
           if p**k * m <= 400 and (k == 1 or p <= 7)]


def first_colouring(job):
    (a, b, c), r = job
    for p, m, k in SYSTEMS:
        if colour(a, b, c, r, p, m, k) is not None:
            return (a, b, c), (p, m, k)
    return (a, b, c), None


def main():
    r = int(sys.argv[1])
    arg = sys.argv[2]
    if ";" in arg or "," in arg:
        eqs = [tuple(map(int, t.split(","))) for t in arg.split(";") if t]
    else:
        N = int(arg)
        eqs = [(a, b, c) for c in range(1, N + 1) for a in range(1, N + 1) for b in range(a, N + 1)
               if a != c and b != c and a + b != c and gcd(gcd(a, b), c) == 1]
    jobs = int(sys.argv[sys.argv.index("--jobs") + 1]) if "--jobs" in sys.argv else 8
    survivors = 0
    with Pool(jobs) as pool:
        for eq, sys_ in pool.imap_unordered(first_colouring, [(e, r) for e in eqs], chunksize=4):
            if sys_ is None or "-v" in sys.argv:
                print(*eq, sys_, flush=True)
                survivors += sys_ is None
    print(f"# {len(eqs)} equations, {survivors} with no {r}-colouring of these kinds", flush=True)


if __name__ == "__main__":
    main()
