# Literal OEIS definitions -> reduction by x^2 -> x + c -> compare with Barker's g.f. and the published terms.
import json, sys
from math import comb
N = int(sys.argv[1]) if len(sys.argv) > 1 else 400

def red(p, c):  # p: list of int coeffs, low degree first; literal "replace x^2 by x + c" from the top
    p = p[:]
    for k in range(len(p) - 1, 1, -1):
        t = p[k]; p[k] = 0; p[k - 1] += t; p[k - 2] += c * t
    return (p + [0, 0])[:2]

def padd(a, b):
    n = max(len(a), len(b)); return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]
def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i + j] += x * y
    return r
def ppow(a, n):
    r = [1]
    for _ in range(n): r = pmul(r, a)
    return r

def a157751(n):  # F(0)=1, F(n)=(x+1)F(n-1,x)+F(n-1,-x)
    p = [1]
    for _ in range(n):
        p = padd(pmul([1, 1], p), [(-1) ** i * v for i, v in enumerate(p)])
    return p
def binet(n, sign):  # ((x+d)^n + sign (x-d)^n)/(2 or 2d), d^2 = x+4, expanded by the binomial theorem
    r = [0]
    for k in range(n + 1):
        if sign == 1 and k % 2 == 0: r = padd(r, [comb(n, k) * v for v in pmul([0] * (n - k) + [1], ppow([4, 1], k // 2))])
        if sign == -1 and k % 2 == 1: r = padd(r, [comb(n, k) * v for v in pmul([0] * (n - k) + [1], ppow([4, 1], (k - 1) // 2))])
    return r

def series(num, den, n):  # coefficients of num/den, den[0] = 1
    out = []
    for i in range(n):
        s = (num[i] if i < len(num) else 0) - sum(den[j] * out[i - j] for j in range(1, min(i, len(den) - 1) + 1))
        out.append(s)
    return out

E = {  # entry: (a(n) for n>=1, numerator, denominator) with g.f. sum_{n>=1} a(n) x^n
 'A192313': (lambda n: red(a157751(n - 1), 1)[0], [0, 1, -2, -2, 1], [1, -4, 1, 6, 1]),     # x(x+1)(x^2-3x+1)
 'A192337': (lambda n: red(a157751(n - 1), 1)[1], [0, 0, 1, -1, -1], [1, -4, 1, 6, 1]),     # -x^2(x^2+x-1)
 'A192339': (lambda n: red(a157751(n - 1), 2)[1], [0, 0, 1, -1, -2], [1, -4, -1, 10, 4]),   # -x^2(x+1)(2x-1)
 'A192345': (lambda n: red(binet(n - 1, 1), 1)[1], [0, 0, 1, 0, 3], [1, -2, -10, 6, 9]),    # x^2(3x^2+1)
 'A192374': (lambda n: red(binet(n, -1), 1)[1], [0, 0, 2], [1, -2, -10, 6, 9]),             # 2x^2
}
for a, (f, num, den) in E.items():
    d = json.load(open(f'oeis/{a}.json')); d = d[0] if isinstance(d, list) else d['results'][0]
    pub = [int(t) for t in d['data'].split(',')]
    seq = [f(n) for n in range(1, N + 1)]
    gf = series(num, den, N + 1)[1:]
    print(a, 'published', len(pub), 'match', seq[:len(pub)] == pub, '| gf match to n =', N, seq == gf)
