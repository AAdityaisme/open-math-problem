# Test of Theorem R (recurring difference, k = 2).
# A = {0} u P, P a complete sum-free set from a seed.  Pick u with G = {t in P : t-u in P} large,
# B inside H = G - u with b_{i+1} > b_i + u and |G n [1, b_j - N0]| > 2j + j(j+1)/2, as dense as allowed.
# Then check that every n in [N0, N] is a sum of at most three elements of P \ B.
import sys, numpy as np
def gen(seed, M, N):
    P = 0
    for a in seed: P |= 1 << a
    R = 0                                   # R: bit a = [M-1-a in P]
    for a in seed:
        if M - 1 - a >= 0: R |= 1 << (M - 1 - a)
    for n in range(M, N + 1):
        R <<= 1                             # bit a = [n-a in P]
        if P & R == 0:
            P |= 1 << n; R |= 1
    return np.array([i for i in range(1, N + 1) if (P >> i) & 1])
def conv_ind(x, y, N):
    L = 1 << (2 * N + 2).bit_length()
    z = np.fft.irfft(np.fft.rfft(x.astype(float), L) * np.fft.rfft(y.astype(float), L), L)
    return z[:N + 1] > 0.5
def run(seed, M, N, N0):
    P = gen(seed, M, N)
    ind = np.zeros(N + 1, dtype=bool); ind[P] = True
    best = max(range(1, 200), key=lambda u: int(np.sum(ind[u:] & ind[:-u])))
    u = best
    G = np.array([t for t in P if t - u >= 1 and ind[t - u]])
    H = set((G - u).tolist())
    B = []; last = -10**9
    Gs = np.sort(G)
    for h in sorted(H):
        j = len(B) + 1
        if h > last + u and h >= N0 and np.searchsorted(Gs, h - N0, side="right") > 2 * j + j * (j + 1) // 2:
            B.append(h); last = h
    T = ind.copy(); T[B] = False
    T0 = T.copy(); T0[0] = True
    two = conv_ind(T0, T0, N); three = conv_ind(two, T0, N)
    missed = [n for n in range(N0, N + 1) if not three[n]]
    full0 = ind.copy(); full0[0] = True
    base2 = conv_ind(full0, full0, N)
    notbasis = [n for n in range(N0, N + 1) if not base2[n]]
    print(f"seed {seed} M {M} N {N}: |P| {len(P)} u {u} |G| {len(G)} |B| {len(B)} first B {B[:6]} "
          f"order-2 gaps in A: {len(notbasis)}  n >= {N0} missed by 3(A\\B): {len(missed)} {missed[:5]}")
if __name__ == "__main__":
    N = int(sys.argv[1])
    run([1, 2, 7, 8, 10, 11, 12], 13, N, 13)
    run([1, 3, 8, 20, 26], 27, N, 27)
    run([2, 15, 16, 23, 27], 28, N, 28)
    run([3], 8, N, 8)
    run([], 3, N, 3)
    run([3, 7, 10], 11, N, 11)
