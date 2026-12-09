"""The twisted family for x + 14y = 2z: colour(n) = f(odd part of n) + v_2(n) mod r, f free on odd numbers.
Monochromatic solutions (x, y, z) = (2s, t, s + 7t), s = 2^sig s', t = 2^tau t', correspond exactly to
(RESULT.md, section 5):
  A(d), d = tau - sig >= 1:  w = s' + 7 * 2^d * t',            f(w) = f(s') + 1 = f(t') + d
  B(d), d = sig - tau >= 1:  w = 2^d * s' + 7 * t',            f(w) = f(t') = f(s') + d + 1
  C,    sig = tau:           s' + 7 t' = 2^nu * w (w odd),     f(t') = f(s') + 1 = f(w) + nu
This writes every such clause with s', t', w <= M and solves it.  UNSAT proves no colouring of this form exists.

usage: odd5.py M [r] [--show] [--cnf out.cnf]
"""
import sys

from pysat.solvers import Solver


def triples(M):
    odds = range(1, M + 1, 2)
    for d in range(1, M.bit_length() + 1):
        for s in odds:
            if s + 7 * (1 << d) > M:
                break
            for t in odds:
                w = s + 7 * (t << d)
                if w > M:
                    break
                yield "A", d, s, t, w
        for s in odds:
            if (s << d) + 7 > M:
                break
            for t in odds:
                w = (s << d) + 7 * t
                if w > M:
                    break
                yield "B", d, s, t, w
    for s in odds:
        for t in odds:
            u = s + 7 * t
            nu = (u & -u).bit_length() - 1
            w = u >> nu
            if w <= M:
                yield "C", nu, s, t, w


def clauses(M, r):
    var = lambda n, k: ((n - 1) // 2) * r + (k % r) + 1
    cl = [[var(n, k) for k in range(r)] for n in range(1, M + 1, 2)]
    for kind, d, s, t, w in triples(M):
        for k in range(r):
            if kind == "A":
                cl.append([-var(s, k), -var(w, k + 1), -var(t, k + 1 - d)])
            elif kind == "B":
                cl.append([-var(s, k), -var(t, k + d + 1), -var(w, k + d + 1)])
            else:
                cl.append([-var(s, k), -var(t, k + 1), -var(w, k + 1 - d)])
    return cl, var


def main():
    M = int(sys.argv[1])
    r = int(sys.argv[2]) if len(sys.argv) > 2 and not sys.argv[2].startswith("-") else 5
    cl, var = clauses(M, r)
    if "--cnf" in sys.argv:
        with open(sys.argv[sys.argv.index("--cnf") + 1], "w") as f:
            f.write(f"p cnf {((M + 1) // 2) * r} {len(cl)}\n")
            f.writelines(" ".join(map(str, c)) + " 0\n" for c in cl)
        print(f"wrote {len(cl)} clauses")
        return
    with Solver(name="cadical195", bootstrap_with=cl) as s:
        ok = s.solve()
        print(f"M={M} r={r} clauses={len(cl)} {'SAT' if ok else 'UNSAT'}", flush=True)
        if ok and "--show" in sys.argv:
            m = set(l for l in s.get_model() if l > 0)
            f = {n: next(k for k in range(r) if var(n, k) in m) for n in range(1, M + 1, 2)}
            print("".join(str(f[n]) for n in range(1, min(M, 2000) + 1, 2)))


if __name__ == "__main__":
    main()
