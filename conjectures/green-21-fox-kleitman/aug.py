"""Augmented r-colouring CNF for a1*x + a2*y = a3*z (a_i > 0) on a finite vertex set V.

An edge is the set of positive coordinates of a solution with x, y >= 0 and z > 0 (all in V).
UNSAT means every r-colouring of V has a monochromatic edge; by Golowich's colour focusing
(arXiv:1404.3384, Cor. 2.3; transfer in NOTES.md) every r-colouring of the positive integers then has a
monochromatic positive solution, so minColours (a1, a2, -a3) >= r + 1.
With --plain only genuine positive solutions are used (then UNSAT is directly a finite proof).

usage: aug.py a1 a2 a3 r V-spec [--plain] [--cnf out.cnf] [--solve]
V-spec: "smooth:2,3,5,7:N" (S-smooth numbers <= N), "int:N" ({1..N}) "box:2^4,3^2,7^3" (2^i 3^j 7^k, i<=4, ...)
or "pow2:M:I" (2^i * o, o odd <= M, i <= I).
"""
import sys
from itertools import combinations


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


def vertices(spec):
    kind, *rest = spec.split(":")
    if kind == "int":
        return list(range(1, int(rest[0]) + 1))
    if kind == "pow2":
        M, I = int(rest[0]), int(rest[1])
        return sorted({o << i for o in range(1, M + 1, 2) for i in range(I + 1)})
    if kind == "box":
        out = [1]
        for pe in rest[0].split(","):
            p, e = map(int, pe.split("^"))
            out = [v * p**i for v in out for i in range(e + 1)]
        return sorted(out)
    return smooth([int(p) for p in rest[0].split(",")], int(rest[1]))


def edges(a1, a2, a3, V, plain):
    Vs = set(V)
    E = set()
    for z in V:
        for y in [0] + V:
            r = a3 * z - a2 * y
            if r < 0:
                break
            if r % a1:
                continue
            x = r // a1
            if (x == 0 or y == 0) and plain:
                continue
            if x and x not in Vs:
                continue
            if x == 0 and y == 0:
                continue
            E.add(frozenset(v for v in (x, y, z) if v))
    return sorted(E, key=lambda e: (len(e), sorted(e)))


def cnf(V, E, r, clique):
    idx = {v: i for i, v in enumerate(V)}
    var = lambda v, c: idx[v] * r + c + 1
    cl = [[var(v, c) for c in range(r)] for v in V]
    for e in E:
        for c in range(r):
            cl.append([-var(v, c) for v in e])
    for c, v in enumerate(clique):
        cl.append([var(v, c)])
    return cl, len(V) * r


def greedy_clique(V, E, r):
    pairs = {}
    for e in E:
        if len(e) == 2:
            a, b = sorted(e)
            pairs.setdefault(a, set()).add(b)
            pairs.setdefault(b, set()).add(a)
    best = []
    for v in V[:200]:
        cur = [v]
        for w in sorted(pairs.get(v, ())):
            if all(w in pairs.get(u, ()) for u in cur):
                cur.append(w)
        if len(cur) > len(best):
            best = cur
    return best[:r]


def main():
    a1, a2, a3, r = map(int, sys.argv[1:5])
    V = vertices(sys.argv[5])
    plain = "--plain" in sys.argv
    E = edges(a1, a2, a3, V, plain)
    clique = greedy_clique(V, E, r)
    cl, nv = cnf(V, E, r, clique)
    print(f"|V|={len(V)} edges={len(E)} (pairs {sum(len(e)==2 for e in E)}) clauses={len(cl)} clique={clique}", flush=True)
    if "--cnf" in sys.argv:
        with open(sys.argv[sys.argv.index("--cnf") + 1], "w") as f:
            f.write(f"p cnf {nv} {len(cl)}\n")
            f.writelines(" ".join(map(str, c)) + " 0\n" for c in cl)
    if "--solve" in sys.argv:
        from pysat.solvers import Solver
        with Solver(name="cadical195", bootstrap_with=cl) as s:
            ok = s.solve()
            print("SAT" if ok else "UNSAT", flush=True)
            if ok:
                m = set(l for l in s.get_model() if l > 0)
                col = {v: next(c for c in range(r) if i * r + c + 1 in m) for i, v in enumerate(V)}
                for e in E:
                    assert len({col[v] for v in e}) > 1
                print("model checked against all edges")
                if "--show" in sys.argv:
                    print(" ".join(f"{v}:{col[v]}" for v in V[:400]))


if __name__ == "__main__":
    main()
