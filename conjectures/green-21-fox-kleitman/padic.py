"""Exact search for r-colourings of the positive integers avoiding a*x + b*y = c*z (a, b, c > 0) whose colour
depends only on the class (v_p(n) mod m, n / p^{v_p(n)} mod p^k).

realised(a, b, c, p, m, k) lists every class triple (cls x, cls y, cls z) of a positive solution. The argument:
with A = a*x, B = b*y, C = c*z and A + B = C, the least p-adic valuation t among A, B, C occurs at least twice.
Write a = p^al a1 etc. Units are lifted freely modulo p^k, so a residue condition modulo p^k is necessary and
sufficient (see RESULT.md). Cases: all three valuations t; two at t and the third at t + d, d >= 1, where d
matters only through min(d, k) and d mod m, so d = 1 .. k + m - 1 covers all.
Integrality at primes other than p is free by CRT because gcd(a, b, c) = 1.

usage: padic.py a b c r p m k        (prints a colouring or UNSAT)
"""
import sys
from math import gcd

from pysat.solvers import Solver


def split(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v, n


def realised(a, b, c, p, m, k):
    q = p**k
    U = [u for u in range(1, q) if u % p]
    (al, a1), (be, b1), (ga, c1) = split(a, p), split(b, p), split(c, p)
    a1, b1, c1 = a1 % q, b1 % q, c1 % q
    inv = lambda t: pow(t, -1, q)
    R = set()

    def add(t, ex, ey, ez, ux, uy, uz):
        R.add((((t + ex) % m, ux), ((t + ey) % m, uy), ((t + ez) % m, uz)))

    for t in range(m):
        for ux in U:
            for uy in U:
                s = (a1 * ux + b1 * uy) % q
                if s % p:
                    uz = s * inv(c1) % q
                    add(t, -al, -be, -ga, ux, uy, uz)
                for d in range(1, k + m):
                    if d < k:
                        if s % p**d == 0 and (s // p**d) % p:
                            w = s // p**d
                            for uz in U:
                                if (uz * c1) % p ** (k - d) == w % p ** (k - d):
                                    add(t, -al, -be, d - ga, ux, uy, uz)
                    elif s == 0:
                        for uz in U:
                            add(t, -al, -be, d - ga, ux, uy, uz)
        for ux in U:
            for uz in U:
                s = (c1 * uz - a1 * ux) % q
                for d in range(1, k + m):
                    if d < k:
                        if s % p**d == 0 and (s // p**d) % p:
                            w = s // p**d
                            for uy in U:
                                if (uy * b1) % p ** (k - d) == w % p ** (k - d):
                                    add(t, -al, d - be, -ga, ux, uy, uz)
                    elif s == 0:
                        for uy in U:
                            add(t, -al, d - be, -ga, ux, uy, uz)
        for uy in U:
            for uz in U:
                s = (c1 * uz - b1 * uy) % q
                for d in range(1, k + m):
                    if d < k:
                        if s % p**d == 0 and (s // p**d) % p:
                            w = s // p**d
                            for ux in U:
                                if (ux * a1) % p ** (k - d) == w % p ** (k - d):
                                    add(t, d - al, -be, -ga, ux, uy, uz)
                    elif s == 0:
                        for ux in U:
                            add(t, d - al, -be, -ga, ux, uy, uz)
    return R


def colour(a, b, c, r, p, m, k):
    R = realised(a, b, c, p, m, k)
    if any(x == y == z for x, y, z in R):
        return None
    cls = sorted({t for tr in R for t in tr} | {(e, u) for e in range(m) for u in range(1, p**k) if u % p})
    idx = {t: i for i, t in enumerate(cls)}
    var = lambda t, col: idx[t] * r + col + 1
    cl = [[var(t, col) for col in range(r)] for t in cls]
    for tr in R:
        s = set(tr)
        for col in range(r):
            cl.append([-var(t, col) for t in s])
    cl.append([var(cls[0], 0)])
    with Solver(name="cadical195", bootstrap_with=cl) as s:
        if not s.solve():
            return None
        mod = set(l for l in s.get_model() if l > 0)
        return {t: next(col for col in range(r) if var(t, col) in mod) for t in cls}


def brute_check(a, b, c, p, m, k, col, X):
    def cl(n):
        v, u = split(n, p)
        return (v % m, u % p**k)

    for x in range(1, X):
        for y in range(1, X):
            s = a * x + b * y
            if s % c == 0:
                z = s // c
                assert not (col[cl(x)] == col[cl(y)] == col[cl(z)]), (x, y, z)


def main():
    a, b, c, r, p, m, k = map(int, sys.argv[1:8])
    col = colour(a, b, c, r, p, m, k)
    if col is None:
        print("UNSAT")
        return
    brute_check(a, b, c, p, m, k, col, 300)
    print("colouring found and checked on x, y < 300:", col)


if __name__ == "__main__":
    main()
