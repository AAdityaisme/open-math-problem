"""Rado's quotient colourings: for a prime p not dividing a*b*c and a subgroup H of index d in (Z/p)^*,
colour n by the coset of (n / p^{v_p(n)}) mod p in (Z/p)^*/H. For a*x + b*y = c*z (a, b, c > 0) this
d-colouring has no monochromatic positive solution iff (proof in RESULT.md)
  a/c, b/c, -a/b are not in H, and a*e1 + b*e2 = c*e3 has no solution with e1, e2, e3 in H.

usage: quotient.py a b c [--dmax 5] [--pmax 2000]       (prints every valid (p, d), smallest d first)
       quotient.py --scan N [--dmax 5] [--pmax 2000]  (equations with max(a,b,c) <= N and no valid colouring)
"""
import sys
from math import gcd


def primes(n):
    s = bytearray([1]) * (n + 1)
    s[:2] = b"\0\0"
    for i in range(2, int(n**0.5) + 1):
        if s[i]:
            s[i * i :: i] = bytearray(len(s[i * i :: i]))
    return [i for i in range(n + 1) if s[i]]


def generator(p):
    phi = p - 1
    fs = [q for q in primes(phi) if phi % q == 0] if p < 10**6 else None
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in fs):
            return g
    return 1


_cache = {}


def subgroup(p, d):
    key = (p, d)
    if key not in _cache:
        g = generator(p)
        h = pow(g, d, p)
        H, x = set(), 1
        for _ in range((p - 1) // d):
            H.add(x)
            x = x * h % p
        _cache[key] = H
    return _cache[key]


def valid(a, b, c, p, d):
    if (a * b * c) % p:
        H = subgroup(p, d)
        inv = lambda t: pow(t, p - 2, p)
        if a * inv(c) % p in H or b * inv(c) % p in H or (-a * inv(b)) % p in H:
            return False
        cH = {c * e % p for e in H}
        bH = [b * e % p for e in H]
        for e1 in H:
            t = a * e1 % p
            if any((t + s) % p in cH for s in bH):
                return False
        return True
    return False


def colourings(a, b, c, dmax, pmax):
    for p in primes(pmax):
        for d in range(2, dmax + 1):
            if (p - 1) % d == 0 and valid(a, b, c, p, d):
                yield p, d


def non_rado(a, b, c):
    return a != c and b != c and a + b != c and gcd(gcd(a, b), c) == 1


def main():
    opt = lambda k, dflt: int(sys.argv[sys.argv.index(k) + 1]) if k in sys.argv else dflt
    dmax, pmax = opt("--dmax", 5), opt("--pmax", 2000)
    if "--scan" in sys.argv:
        N = opt("--scan", 30)
        for c in range(1, N + 1):
            for a in range(1, N + 1):
                for b in range(a, N + 1):
                    if non_rado(a, b, c) and next(colourings(a, b, c, dmax, pmax), None) is None:
                        print(a, b, c, flush=True)
        return
    a, b, c = map(int, sys.argv[1:4])
    found = sorted(colourings(a, b, c, dmax, pmax), key=lambda t: (t[1], t[0]))
    print(found[:20] if found else "none")


if __name__ == "__main__":
    main()
