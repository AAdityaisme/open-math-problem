"""Nathanson binary-partition bases, fast E_a via convolution identity.
(f - d_a)^{*h}(n) = sum_k C(h,k)(-1)^k f^{*(h-k)}(n - k a)."""
import numpy as np, itertools, sys
from math import comb

def class_fn(prefix, period):
    p = len(prefix); m = len(period)
    return lambda b: prefix[b] if b < p else period[(b - p) % m]

def build_f(cls, h, L):
    N = 1 << L
    f = np.zeros(N, dtype=np.int64)
    for i in range(h):
        bits = [b for b in range(L) if cls(b) == i]
        vals = np.zeros(1, dtype=np.int64)
        for b in bits:
            vals = np.concatenate([vals, vals + (1 << b)])
        f[vals[1:]] = 1
    return f

def conv(a, b, N):
    n = 2 * N
    fa = np.fft.rfft(a.astype(np.float64), n); fb = np.fft.rfft(b.astype(np.float64), n)
    return np.rint(np.fft.irfft(fa * fb, n)[:N]).astype(np.int64)

def powers(f, h, N):
    P = [None, f]
    for k in range(2, h + 1):
        P.append(conv(P[-1], f, N))
    return P  # P[k] = f^{*k}

def Ea(P, h, a, N):
    """boolean array: n in E_a"""
    tot = P[h].copy()
    for k in range(1, h + 1):
        s = k * a
        if s >= N: break
        if k == h:
            tot[s] += (-1) ** k
        else:
            tot[s:] += comb(h, k) * (-1) ** k * P[h - k][:N - s]
    return (P[h] > 0) & (tot == 0)

def profile(e, L):
    return [int(e[1 << k: 1 << (k + 1)].sum()) for k in range(L)]

def dead_list(prefix, period, h, L, amax, tail):
    cls = class_fn(prefix, period)
    N = 1 << L
    f = build_f(cls, h, L)
    P = powers(f, h, N)
    dead = []
    for a in range(1, amax):
        if not f[a]: continue
        e = Ea(P, h, a, N)
        if e[1 << (L - tail):].sum() == 0:
            dead.append(a)
    return dead

if __name__ == '__main__':
    h = int(sys.argv[1]); L = int(sys.argv[2])
    # validate against ea.py style on h=2
    for m in range(2, 6):
        for pat in itertools.product(range(h), repeat=m):
            if pat[0] != 0 or len(set(pat)) < h: continue
            d = dead_list((), pat, h, L, 64, 2 * m)
            print(pat, d)
