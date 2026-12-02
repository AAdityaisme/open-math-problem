# Simulated annealing: sets L with r elements, 3(L u 0) covering [0,X], X >= max L,
# maximise the number of elements a needed for some n <= X (n not a sum of <= 4 elements of L\{a}).
import sys, random, math
def cov(L, h, lim):
    mask = (1 << (lim + 1)) - 1; S = 1
    for _ in range(h):
        T = S
        for a in L: T |= S << a
        S = T & mask
    return S
def score(L):
    top = L[-1]; S3 = cov(L, 3, 3 * top)
    X = (~S3 & (S3 + 1)).bit_length() - 2
    if X < top: return -1, X, []
    need = []
    full = (1 << (X + 1)) - 1
    for a in L:
        R = cov([v for v in L if v != a], 4, X)
        if R != full: need.append(a)
    return len(need), X, need
def run(r, iters, seed):
    rnd = random.Random(seed)
    L = [1]
    while len(L) < r:
        S3 = cov(L, 3, 3 * L[-1]); X = (~S3 & (S3 + 1)).bit_length() - 2
        L.append(rnd.randint(L[-1] + 1, X + 1))
    s, X, need = score(L); best = (s, X, L[:], need)
    for it in range(iters):
        T = 0.6 * (1 - it / iters) + 0.05
        M = L[:]; i = rnd.randrange(1, r)
        lo = M[i - 1] + 1; hi = (M[i + 1] - 1) if i + 1 < r else M[i] + 12
        if rnd.random() < 0.3:
            d = rnd.choice([-3, -2, -1, 1, 2, 3])
            M = M[:i] + [v + d for v in M[i:]]
            if M[i] <= M[i - 1]: continue
        else:
            if hi < lo: continue
            M[i] = rnd.randint(lo, hi)
        s2, X2, need2 = score(M)
        if s2 < 0: continue
        if s2 >= s or rnd.random() < math.exp((s2 - s) / T):
            L, s, X, need = M, s2, X2, need2
            if (s, X) > best[:2]: best = (s, X, L[:], need)
    return best
r = int(sys.argv[1]); iters = int(sys.argv[2])
for seed in range(int(sys.argv[3])):
    b = run(r, iters, seed)
    print('r', r, 'seed', seed, 'needed', b[0], 'X', b[1], 'L', b[2], 'not needed', [v for v in b[2] if v not in b[3]], flush=True)
