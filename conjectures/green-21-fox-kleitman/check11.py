"""Brute-force check of the 5-colouring of 2x + 7y = 14z: colour n by the unit part of n
(n / 11^{v_11(n)}) mod 11, up to sign (RESULT.md 3.3). usage: python3 check11.py [X=4000]"""
import sys


def col(n):
    while n % 11 == 0:
        n //= 11
    u = n % 11
    return min(u, 11 - u)


X = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
cnt = bad = 0
for x in range(1, X + 1):
    for y in range(1, X + 1):
        s = 2 * x + 7 * y
        if s % 14 == 0:
            cnt += 1
            bad += col(x) == col(y) == col(s // 14)
print(f"{cnt} solutions with x, y <= {X}; monochromatic: {bad}; colours used: {sorted({col(n) for n in range(1, 500)})}")
