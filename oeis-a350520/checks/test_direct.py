# Referee test of the displayed formula in the proof of Lemma B, without Hasse derivatives:
#     G(t + xi) - G(t) = sum_m c_m t^(E_m) xi^(2^m) + (smaller),   G = P o s o P,  deg xi = th.
# Substitute t = tau^d and xi = c*tau^a (th = a/d, c an indeterminate, so deg xi = th in units of
# deg t) and expand in F_2[c][tau].  The coefficient of the top power of tau must be
# sum_{m : c_m = 1} c^(2^m), and the top power must be d*W with W = k N^2 th or N^2 Lambda.
# Polynomials in (c, tau): dict tau-exponent -> bitmask in c.
import random, sys
from fractions import Fraction as Fr

def cmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
    return r
def mul(A, B):
    R = {}
    for i, x in A.items():
        for j, y in B.items():
            v = R.get(i + j, 0) ^ cmul(x, y)
            if v: R[i + j] = v
            else: R.pop(i + j, None)
    return R
def add(A, B):
    R = dict(A)
    for j, y in B.items():
        v = R.get(j, 0) ^ y
        if v: R[j] = v
        else: R.pop(j, None)
    return R
def ev(f, X):          # f: int bitmask over F_2, X bivariate
    acc = {}
    for kk in range(f.bit_length() - 1, -1, -1):
        acc = mul(acc, X)
        if f >> kk & 1: acc = add(acc, {0: 1})
    return acc
def dh(f, k):
    for j in range(f.bit_length() - 1, k - 1, -1):
        if f >> j & 1 and (j & k) == k: return j - k
    return None
pow2 = lambda x: x & (x - 1) == 0
fails = checks = 0
def one(P, s):
    global fails, checks
    N = P.bit_length() - 1; k = s.bit_length() - 1
    dP = {j: dh(P, j) for j in range(1, N) if dh(P, j) is not None}
    ds = {i: dh(s, i) for i in range(1, k + 1) if dh(s, i) is not None}
    thP = max(Fr(d, N - j) for j, d in dP.items())
    slopes = {thP} | {Fr(d, N - j) for j in range(1, N) for d in range(0, N - j) if Fr(d, N - j) >= thP}
    for th in slopes:
        a, d = th.numerator, th.denominator
        JP = {j for j, dd in dP.items() if dd == (N - j) * th} | {N}
        lam = max(dd + i * th for i, dd in ds.items())
        Is = {i for i, dd in ds.items() if dd + i * th == lam}
        par = {}
        if lam == k * th:
            W = k * N * N * th
            for j in JP:
                for i in Is:
                    for l in JP: par[j * i * l] = par.get(j * i * l, 0) ^ 1
        else:
            W = N * N * lam
            for i in Is:
                for l in JP: par[N * i * l] = par.get(N * i * l, 0) ^ 1
        want = sum(1 << e for e, v in par.items() if v)
        T = {d: 1}; X = {d: 1, a: 2} if a != d else None
        if a == 0: X = {d: 1, 0: 2}
        G1 = ev(P, ev(s, ev(P, X))); G0 = ev(P, ev(s, ev(P, T)))
        D = add(G1, G0)
        top = max(D)
        checks += 1
        if not (top == W * d and D[top] == want and want != 0):
            fails += 1
            if fails < 20: print('FAIL', bin(P), bin(s), th, top, W * d, bin(D[top]), bin(want))
for N, K in ((2, 5), (4, 3)):
    for low in range(1 << N):
        P = 1 << N | low
        if dh(P, 1) is None: continue
        for k in range(1, K + 1):
            for slow in range(1 << k): one(P, 1 << k | slow)
    print('direct expansion, exhaustive N=%d, deg s <= %d: cumulative checks %d fails %d' % (N, K, checks, fails), flush=True)
random.seed(5)
for _ in range(60):
    P = 1 << 8 | random.getrandbits(8)
    if dh(P, 1) is None: continue
    one(P, random.choice([2, 3, 4, 5, 6, 7]))
print('direct expansion, random N=8, deg s <= 2: cumulative checks %d fails %d' % (checks, fails))
sys.exit(1 if fails else 0)
