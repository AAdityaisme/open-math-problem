# Every seed S in [1, M-1] (all subsets), rule n in P iff n not in P+P for n >= M, up to N.
# Reports eventual period (exact on [N/3, N]), pre-period, max gap, and whether the seed is sum-free.
import sys, numpy as np
def gen(seed, M, N):
    P = seed; R = 0
    for a in range(1, M):
        if P >> a & 1: R |= 1 << (M - 1 - a)
    for n in range(M, N + 1):
        R <<= 1
        if P & R == 0: P |= 1 << n; R |= 1
    return np.frombuffer(bin(P)[2:].zfill(N + 1)[::-1].encode(), dtype=np.uint8) - 48
def period(ind, N):
    s = ind.tobytes(); W = 3000
    i = s.rfind(s[-W:], 0, len(s) - 1)
    if i < 0: return None, None
    p = len(s) - W - i; lo = N // 3
    if p > N // 3 or not np.array_equal(ind[lo:N - p + 1], ind[lo + p:]): return None, None
    st = lo
    while st > 1 and ind[st - 1] == ind[st - 1 + p]: st -= 1
    return p, st
def sumfree(seed, M):
    els = [a for a in range(1, M) if seed >> a & 1]; s = set(els)
    return not any(a + b in s for a in els for b in els)
N = int(sys.argv[1]); out = open(sys.argv[3], 'w')
for M in range(1, int(sys.argv[2]) + 1):
    worst_p = (0, None); worst_g = (0, None); bad = []
    for seed in range(0, 1 << M, 2):
        ind = gen(seed, M, N)
        p, st = period(ind, N)
        pos = np.nonzero(ind)[0]; pos = pos[pos >= M]
        g = int(np.diff(pos).max()) - 1 if len(pos) > 1 else 0
        els = [a for a in range(1, M) if seed >> a & 1]
        out.write(f'{M}\t{els}\t{int(sumfree(seed, M))}\t{p}\t{st}\t{g}\n')
        if p is None: bad.append(els)
        elif p > worst_p[0]: worst_p = (p, els, st)
        if g > worst_g[0]: worst_g = (g, els)
    out.flush()
    print('M', M, 'seeds', 1 << (M - 1), 'not periodic by N:', len(bad), bad[:6], '| longest period', worst_p, '| max gap', worst_g, flush=True)
