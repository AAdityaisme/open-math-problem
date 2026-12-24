"""Exact check of the Bala congruences for A193281 (m=2), A246689 (m=3) and the general exponent m.

a_m(n) = n! [x^n] exp(sum_{k>=1} x^k/ceil(k/m)), computed by the OEIS recurrence (Manyama),
independently of the product formula used in the proof.
"""
from fractions import Fraction
from math import factorial, prod
import sys

def seq(m, N):
    c = [Fraction(1)]
    for n in range(1, N + 1):
        c.append(sum(Fraction(k, -(-k // m)) * c[n - k] for k in range(1, n + 1)) / n)
    a = [x * factorial(n) for n, x in enumerate(c)]
    assert all(x.denominator == 1 for x in a)
    return [int(x) for x in a]

def product_formula(m, N):
    out, p = [0] * (N + 1), [1] + [0] * N
    for j in range(N + 1):
        if j:
            f = [1] * (m - 1) + [j]
            p = [sum(f[i] * p[d - i] for i in range(min(d, m - 1) + 1)) for d in range(N + 1)]
        for n in range(j, N + 1):
            out[n] += prod(range(j + 1, n + 1)) * p[n - j]
    return out

N = int(sys.argv[1])
assert seq(2, 8) == [1, 1, 3, 10, 49, 271, 1861, 14218, 125945]
assert seq(3, 8) == [1, 1, 3, 13, 61, 381, 2791, 22513, 210393]
for m in range(2, 8):
    a = seq(m, N)
    assert a[:41] == product_formula(m, 40)
    bad = [n for n in range(2, N + 1) if (a[n] - 1) % (n * (n - 1))]
    if m == 2:
        assert bad == list(range(3, N + 1, 2)) and all((a[n] - 1) % (n * (n - 1) // 2) == 0 for n in range(2, N + 1))
    else:
        assert not bad
    print(f"m={m}: ok for 2 <= n <= {N}; failures of mod n(n-1): {'exactly the odd n' if bad else 'none'}", flush=True)
