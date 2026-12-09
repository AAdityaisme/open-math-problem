"""Write and audit a lower-bound certificate for a*x + b*y = c*z (a, b, c > 0).

  cert.py write a b c r V-spec out.cnf   write the augmented r-colouring CNF on V (no symmetry breaking)
                                         and a header comment listing V, then shrink V to a minimal
                                         UNSAT vertex set if --core is given
  cert.py audit out.cnf                  re-derive everything from the header and check each clause:
                                         variable (i*r + k + 1) means "V[i] has colour k"; every clause is
                                         either "V[i] has some colour" (one per vertex) or "not all of an
                                         augmented solution's coordinates have colour k", where the solution
                                         (x, y, z) with x, y >= 0, z > 0, a*x + b*y = c*z is found and printed

UNSAT of the CNF (checked with drat-trim) means: every r-colouring of V has a monochromatic augmented
solution, hence (colour focusing, RESULT.md section 2) minColours (a, b, -c) >= r + 1.
"""
import sys
from itertools import product

from aug import edges, vertices


def write(a, b, c, r, V, path):
    E = edges(a, b, c, V, False)
    idx = {v: i for i, v in enumerate(V)}
    cl = [[idx[v] * r + k + 1 for k in range(r)] for v in V]
    cl += [[-(idx[v] * r + k + 1) for v in sorted(e)] for e in E for k in range(r)]
    with open(path, "w") as f:
        f.write(f"c equation {a} {b} {c} colours {r}\n")
        f.write("c V " + " ".join(map(str, V)) + "\n")
        f.write(f"p cnf {len(V) * r} {len(cl)}\n")
        f.writelines(" ".join(map(str, x)) + " 0\n" for x in cl)
    return cl


def unsat(cl):
    from pysat.solvers import Solver
    with Solver(name="cadical195", bootstrap_with=cl) as s:
        return not s.solve()


def core(a, b, c, r, V):
    E = edges(a, b, c, V, False)
    cur = list(V)

    def cl_of(W):
        S = set(W)
        idx = {v: i for i, v in enumerate(W)}
        out = [[idx[v] * r + k + 1 for k in range(r)] for v in W]
        out += [[-(idx[v] * r + k + 1) for v in e] for e in E if e <= S for k in range(r)]
        return out

    assert unsat(cl_of(cur))
    for v in sorted(V, reverse=True):
        t = [w for w in cur if w != v]
        if unsat(cl_of(t)):
            cur = t
    return cur


def witness(a, b, c, nums):
    """An augmented solution whose set of positive coordinates is exactly nums."""
    S = set(nums)
    for x, y, z in product(sorted(S | {0}), repeat=3):
        if z > 0 and (x or y) and a * x + b * y == c * z and {v for v in (x, y, z) if v} == S:
            return x, y, z
    return None


def audit(path):
    lines = open(path).read().splitlines()
    t = lines[0].split()
    a, b, c, r = int(t[2]), int(t[3]), int(t[4]), int(t[6])
    V = list(map(int, lines[1].split()[2:]))
    assert len(set(V)) == len(V) and all(v > 0 for v in V)
    hdr = next(l for l in lines if l.startswith("p cnf"))
    nv, nc = map(int, hdr.split()[2:])
    assert nv == len(V) * r
    clauses = [list(map(int, l.split()))[:-1] for l in lines if l and l[0] not in "cp"]
    assert len(clauses) == nc
    covered = set()
    for cl in clauses:
        if all(l > 0 for l in cl):
            i = (cl[0] - 1) // r
            assert sorted(cl) == [i * r + k + 1 for k in range(r)], cl
            covered.add(i)
            continue
        assert all(l < 0 for l in cl), cl
        ks = {(-l - 1) % r for l in cl}
        assert len(ks) == 1, cl
        nums = [V[(-l - 1) // r] for l in cl]
        w = witness(a, b, c, nums)
        assert w is not None, (cl, nums)
    assert covered == set(range(len(V)))
    print(f"audit ok: equation {a}x + {b}y = {c}z, {r} colours, |V|={len(V)}, {len(clauses)} clauses, "
          f"every negative clause is an augmented solution")


def main():
    if sys.argv[1] == "audit":
        audit(sys.argv[2])
        return
    a, b, c, r = map(int, sys.argv[2:6])
    V = vertices(sys.argv[6])
    if "--core" in sys.argv:
        V = core(a, b, c, r, V)
    cl = write(a, b, c, r, V, sys.argv[7])
    print(f"wrote {sys.argv[7]}: |V|={len(V)} clauses={len(cl)} unsat={unsat(cl)}")


if __name__ == "__main__":
    main()
