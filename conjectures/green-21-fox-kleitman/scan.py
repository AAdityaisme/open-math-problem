"""For each equation a*x + b*y = c*z, test r-colourability of the augmented hypergraph (aug.py) on
growing supports, with a conflict budget. Prints the first support that is UNSAT, or the last SAT one.

usage: scan.py r "a,b,c;a,b,c;..." (or @file) [--supports spec1|spec2|...] [--budget conflicts]
support specs may use the token P for the equation's primes, e.g. "smooth:P:3000".
"""
import sys
from multiprocessing import Pool

from pysat.solvers import Solver

from aug import cnf, edges, greedy_clique, vertices


def primes_of(n):
    out, p = set(), 2
    while p * p <= n:
        while n % p == 0:
            out.add(p)
            n //= p
        p += 1
    if n > 1:
        out.add(n)
    return out


def eq_primes(a, b, c):
    s = {2, 3, 5, 7}
    for n in (a, b, c, a + b, abs(c - a), abs(c - b)):
        if n:
            s |= primes_of(n)
    return ",".join(map(str, sorted(s)))


def run(job):
    (a, b, c), r, supports, budget = job
    last = None
    for spec in supports:
        V = vertices(spec.replace("P", eq_primes(a, b, c)))
        E = edges(a, b, c, V, False)
        cl, _ = cnf(V, E, r, greedy_clique(V, E, r))
        with Solver(name="cadical195", bootstrap_with=cl) as s:
            s.conf_budget(budget)
            res = s.solve_limited()
        tag = {True: "SAT", False: "UNSAT", None: "UNKNOWN"}[res]
        last = f"{spec} |V|={len(V)} {tag}"
        if res is not True:
            break
    return (a, b, c), last


def main():
    r = int(sys.argv[1])
    src = open(sys.argv[2][1:]).read() if sys.argv[2].startswith("@") else sys.argv[2]
    eqs = [tuple(map(int, t.split(","))) for t in src.replace("\n", ";").split(";") if t.strip()]
    opt = lambda k, d: sys.argv[sys.argv.index(k) + 1] if k in sys.argv else d
    supports = opt("--supports", "smooth:P:500|smooth:P:3000|smooth:P:20000|int:1500").split("|")
    budget = int(opt("--budget", "200000"))
    with Pool(int(opt("--jobs", "4"))) as pool:
        for eq, last in pool.imap(run, [(e, r, supports, budget) for e in eqs]):
            print(*eq, last, flush=True)


if __name__ == "__main__":
    main()
