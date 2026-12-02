# Sanity check of Theorem P2 (REPORT.md section 5a). numpy only: python3 p2check.py
def run_records(seed_els, M, N):
    P = 0
    for a in seed_els: P |= 1 << a
    R = 0
    for a in seed_els: R |= 1 << (M - 1 - a)
    last = max(seed_els) if seed_els else M - 1
    rec = 0; out = []; cnt = len(seed_els)
    for n in range(M, N + 1):
        R <<= 1
        if P & R == 0:
            P |= 1 << n; R |= 1; cnt += 1
            if n - last - 1 > rec:
                rec = n - last - 1; out.append((rec, last))
            last = n
    return out, cnt, P
# Which pairs {d<b} of P block some n <= N?  (blocks = n >= M not in T u 2T u 3T but in P u 2P u 3P)
import sys, numpy as np
def conv(a, b, n):
    L = 1 << (2 * n).bit_length()
    return np.rint(np.fft.irfft(np.fft.rfft(a, L) * np.fft.rfft(b, L), L)[:n + 1])
for seed, M in [([], 1), ([3], 8), ([1, 6], 7), ([1, 4, 6, 7, 8], 9), ([1, 2, 7, 8, 10, 11, 12], 13)]:
    N = 1400; lim = 260
    rec, cnt, Pb = run_records(seed, M, N)
    els = [a for a in range(1, N + 1) if Pb >> a & 1]
    ind = np.zeros(N + 1); ind[els] = 1
    bad_pairs = []; singles = []
    small = [e for e in els if e <= lim]
    def blocked(rem):
        t = ind.copy(); t[rem] = 0; t0 = t.copy(); t0[0] = 1
        two = (conv(t0, t0, N) > 0).astype(float)
        three = conv(two, t0, N) > 0
        return [int(x) for x in np.nonzero(~three[:N + 1])[0] if x >= max(M, min(rem))]
    for d in small:
        if blocked([d]): singles.append(d)
    for i, d in enumerate(small):
        for b in small[i + 1:]:
            bl = blocked([d, b])
            if bl and not (d in singles or b in singles): bad_pairs.append((d, b, bl[:3]))
    print('seed', seed, 'M', M, '| single blockers:', singles, '| blocking pairs (neither a single blocker):', len(bad_pairs), 'largest d:', max((p[0] for p in bad_pairs), default=None), bad_pairs[-3:], flush=True)
