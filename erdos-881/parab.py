# Paraboloid blocks: A = {k + Q*l + Q^2*(k^2+l^2)} (d=2) or {k + Q*k^2} (d=1). Which elements are needed at order 4,
# and how long is the longest interval covered by 3A?
import sys
def cov(L, h, lim):
    mask = (1 << (lim + 1)) - 1; S = 1
    for _ in range(h):
        T = S
        for a in L: T |= S << a
        S = T & mask
    return S
def longest_run(S, lim):
    best = (0, 0, 0); i = 0
    while i <= lim:
        if (S >> i) & 1:
            j = i
            while j + 1 <= lim and (S >> (j + 1)) & 1: j += 1
            if j - i + 1 > best[0]: best = (j - i + 1, i, j)
            i = j + 1
        else: i += 1
    return best
d, K, Q = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
if d == 1: A = sorted({k + Q * k * k for k in range(K)} - {0})
else: A = sorted({k + Q * l + Q * Q * (k * k + l * l) for k in range(K) for l in range(K)} - {0})
M = A[-1]; lim = 4 * M
S3 = cov(A, 3, lim); run = longest_run(S3, 3 * M)
print('d', d, 'K', K, 'Q', Q, '|A|', len(A), 'max', M, 'longest run of 3A: length', run[0], 'from', run[1], 'to', run[2], 'density of 3A in [0,3M]', round(bin(S3 & ((1 << (3 * M + 1)) - 1)).count('1') / (3 * M + 1), 3))
need4a = 0; needany = 0; needrun = 0
for a in A:
    R = cov([v for v in A if v != a], 4, lim)
    if not (R >> (4 * a)) & 1: need4a += 1
    miss = ~R & S3 & ((1 << (3 * M + 1)) - 1)          # numbers in 3A that need a at order 4
    if miss: needany += 1
    if (miss >> run[1]) & ((1 << run[0]) - 1): needrun += 1
print('  needed for 4a:', need4a, ' needed for some n in 3A:', needany, ' needed for some n inside the longest run:', needrun, 'of', len(A))
