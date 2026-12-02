"""Theorem T' check: sigma(q) = max_n r_k(n-q) / r_{k+1}(n) for several bases (0 in A).

r_h counts ordered h-tuples here (np convolution), which changes sigma by at most a factor (k+1)!,
so "sigma -> 0 along some q" is unaffected. Usage: python3 sigma.py X
"""
import sys
import numpy as np


def conv(a, b):
    n = len(a) + len(b) - 1
    m = 1 << (n - 1).bit_length()
    return np.rint(np.fft.irfft(np.fft.rfft(a, m) * np.fft.rfft(b, m), m)[: len(a)])


def counts(A, X, h):
    ind = np.zeros(X + 1)
    ind[list(A)] = 1
    out = ind.copy()
    for _ in range(h - 1):
        out = conv(out, ind)
    return out


def sigma(A, X, k):
    rk, rk1 = counts(A, X, k), counts(A, X, k + 1)
    N0 = max([n for n in range(X + 1) if rk[n] == 0], default=-1) + 1
    qs = [q for q in A if X // 50 <= q <= X // 4]
    return N0, qs, [float((rk[np.arange(q + N0, X + 1) - q] / rk1[q + N0 :]).max()) for q in qs]


def greedy(seed, N0, X, k):
    """Eventually greedy basis of order k: n > N0 joins A iff n is not a sum of k smaller elements."""
    inA = np.zeros(X + 1, dtype=bool)
    inA[0] = True
    S = [np.zeros(X + 1, dtype=bool) for _ in range(k + 1)]
    for s in S:
        s[0] = True
    for n in range(1, X + 1):
        if (n in seed) if n <= N0 else not S[k][n]:
            inA[n] = True
            for _ in range(k):
                for j in range(k, 0, -1):
                    S[j][n:] |= S[j - 1][: X + 1 - n]
    return list(np.nonzero(inA)[0])


def digit_classes(X, base, k):
    sets = []
    for r in range(k):
        out, i = [0], 0
        while base**i <= X:
            if i % k == r:
                out = [x + d * base**i for x in out for d in range(base) if x + d * base**i <= X]
            i += 1
        sets.append(set(out))
    return sorted(set().union(*sets))


def report(name, A, X, k):
    N0, qs, s = sigma(A, X, k)
    parts = np.array_split(np.array(s), 4)
    print(f"{name:14s} k={k} N0={N0:3d} #q={len(qs):4d} min sigma by quarter of q-range:",
          [round(float(p.min()), 4) for p in parts])


if __name__ == "__main__":
    X = int(sys.argv[1]) if len(sys.argv) > 1 else 8000
    rng = np.random.default_rng(5)
    report("odds", [0] + list(range(1, X + 1, 2)), X, 2)
    report("csf {1,4}", greedy({1, 4}, 4, X, 2), X, 2)
    report("csf {7}", greedy({7}, 7, X, 2), X, 2)
    report("random k=2", [0] + [n for n in range(1, X + 1) if rng.random() < min(1, 3 / np.sqrt(n))], X, 2)
    report("digits b4 k=2", digit_classes(X, 2, 2), X, 2)
    report("random k=3", [0, 1] + [n for n in range(2, X + 1) if rng.random() < min(1, 2.5 * n ** (-2 / 3))], X, 3)
    report("greedy3 {1,2}", greedy({1, 2}, 2, X, 3), X, 3)
    report("digits b2 k=3", digit_classes(X, 2, 3), X, 3)
