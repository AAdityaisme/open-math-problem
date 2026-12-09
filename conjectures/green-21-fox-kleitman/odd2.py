"""Reduced problem for x + 14y = 2z (RESULT.md, section on the twisted family): 2-colour the odd positive
integers (True/False) so that, with w = 2^d s + 7t for odd s, t and d >= 1,
  (i)   d = 4 mod 5: s, t, w not all the same colour;
  (ii)  d = 1 mod 5: not (s False, t True, w True);
  (iii) d = 2 mod 5: not (s True, t False, w False).
Then colour(n) = 2*[odd part of n is True] + v_2(n) mod 5 is a 5-colouring with no monochromatic solution.

usage: odd2.py M        (SAT on odd numbers <= M, all constraints with w <= M)
"""
import sys

from pysat.solvers import Solver


def clauses(M):
    var = lambda n: (n + 1) // 2
    cl = []
    for d in range(1, M.bit_length() + 1):
        r = d % 5
        if r not in (4, 1, 2):
            continue
        for s in range(1, M + 1, 2):
            if (s << d) + 7 > M:
                break
            for t in range(1, M + 1, 2):
                w = (s << d) + 7 * t
                if w > M:
                    break
                a, b, c = var(s), var(t), var(w)
                if r == 4:
                    cl += [[-a, -b, -c], [a, b, c]]
                elif r == 1:
                    cl.append([a, -b, -c])
                else:
                    cl.append([-a, b, c])
    return cl, var


def main():
    M = int(sys.argv[1])
    cl, var = clauses(M)
    with Solver(name="cadical195", bootstrap_with=cl) as s:
        ok = s.solve()
        print(f"M={M} clauses={len(cl)} {'SAT' if ok else 'UNSAT'}", flush=True)
        if ok and "--show" in sys.argv:
            m = set(l for l in s.get_model() if l > 0)
            print("".join("1" if var(n) in m else "0" for n in range(1, min(M, 400) + 1, 2)))


if __name__ == "__main__":
    main()
