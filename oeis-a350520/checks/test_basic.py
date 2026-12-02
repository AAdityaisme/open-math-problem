# Referee tests of PROOF.md sections 1.2 and 3.
#  A1  my Hasse derivative satisfies the Taylor formula p(a+b) = sum_k (D^k p)(a) b^k   (GF(256))
#  A2  (S2): for k not a power of 2 with lowest digit 2^i:  D^k u = D^(k-2^i) D^(2^i) u and
#      deg D^k u <= deg D^(2^i) u - (k - 2^i)   (this integer form gives (S2) for every Theta < 1)
#  A3  0 <= Theta_u <= 1, and Theta_u = 1 exactly when deg u is not a power of 2
#  C   Lemma B's symbol formula over F_2, for EVERY slope th with Theta_P <= th < 1 (the proof
#      uses th = max(Theta_P, Theta_Q), which can be larger than Theta_P):
#      max_i (deg D^i G + i*th) = W and the set of i attaining it is the support of the predicted
#      product, G = P o s o P.
import random, sys, os
MUT = os.environ.get('MUTATE')   # MUTATE=1 drops one factor J_P from the predicted product: the test must then fail
from fractions import Fraction as Fr
from reflib import *

random.seed(20261202)
fails = 0
def check(cond, *msg):
    global fails
    if not cond:
        fails += 1
        if fails < 30: print('FAIL', *msg)

# ---- A1
F8 = GF(8)
for _ in range(300):
    p = trim([random.randrange(256) for _ in range(random.randint(1, 20))])
    a, b = random.randrange(256), random.randrange(256)
    rhs = 0
    for k in range(len(p)):
        rhs ^= F8.mul(peval(F8, hasse(p, k), a), F8.pw(b, k))
    check(peval(F8, p, a ^ b) == rhs, 'Taylor', p, a, b)
print('A1 Taylor formula, 300 random cases over GF(256): fails so far', fails)

# ---- A2, A3
def s2_and_theta(F, u):
    M = deg(u); n = 0
    for k in range(1, M + 1):
        if is_pow2(k): continue
        low = k & -k
        dk, dl = hasse(u, k), hasse(u, low)
        check(hasse(dl, k - low) == dk, 'S2 identity', F.q, u, k)
        if dk:
            check(dl and deg(dk) <= deg(dl) - (k - low), 'S2 degree', F.q, u, k); n += 1
    if M >= 2 and hasse(u, 1):
        th = theta(u)
        check(0 <= th <= 1, 'theta range', u)
        check((th == 1) == (not is_pow2(M)), 'theta=1 iff not 2-power', F.q, u, th)
    return n
F1 = GF(1); cnt = inst = 0
for M in range(1, 11):
    for u in monic(F1, M): inst += s2_and_theta(F1, u); cnt += 1
print('A2/A3 over F_2: all', cnt, 'monic u of degree <= 10;', inst, 'non-vacuous (S2) instances; fails so far', fails)
for k in (2, 3, 4):
    F = GF(k); cnt = inst = 0
    for _ in range(4000):
        M = random.randint(2, 20)
        u = [random.randrange(F.q) if random.random() < 0.7 else 0 for _ in range(M)] + [random.randrange(1, F.q)]
        inst += s2_and_theta(F, u); cnt += 1
    print('A2/A3 over F_%d: %d random u (not nec. monic) of degree <= 20; %d (S2) instances; fails so far %d' % (F.q, cnt, inst, fails))

# ---- C  (bit-mask polynomials over F_2)
def bmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
    return r
def bcomp(f, g):
    acc = 0
    for k in range(f.bit_length() - 1, -1, -1): acc = bmul(acc, g) ^ (f >> k & 1)
    return acc
def bdeg_hasse(f, k):
    """deg D^k f, or None if D^k f = 0"""
    for j in range(f.bit_length() - 1, k - 1, -1):
        if f >> j & 1 and (j & k) == k: return j - k
    return None
def symbol_check(P, s, tag):
    N = P.bit_length() - 1; k = s.bit_length() - 1
    dP = {j: bdeg_hasse(P, j) for j in range(1, N)}
    dP = {j: d for j, d in dP.items() if d is not None}
    thP = max(Fr(d, N - j) for j, d in dP.items())
    ds = {i: bdeg_hasse(s, i) for i in range(1, k + 1)}
    ds = {i: d for i, d in ds.items() if d is not None}
    G = bcomp(P, bcomp(s, P)); dG = G.bit_length() - 1
    degG = {i: bdeg_hasse(G, i) for i in range(1, dG + 1)}
    degG = {i: d for i, d in degG.items() if d is not None}
    slopes = {thP} | {Fr(d, N - j) for j in range(1, N) for d in range(0, N - j) if Fr(d, N - j) >= thP}
    n = 0
    for th in slopes:
        if th >= 1: continue
        JP = {j for j, d in dP.items() if d == (N - j) * th} | {N}
        lam = max(d + i * th for i, d in ds.items())
        Is = {i for i, d in ds.items() if d + i * th == lam}
        check(all(is_pow2(j) for j in JP) and all(is_pow2(i) for i in Is), 'J or I not 2-powers', tag, bin(P), bin(s), th)
        par = {}
        if lam == k * th:
            W = k * N * N * th
            for j in JP:
                for i in Is:
                    for l in ({1} if MUT else JP): par[j * i * l] = par.get(j * i * l, 0) ^ 1
        else:
            W = N * N * lam
            for i in Is:
                for l in JP: par[N * i * l] = par.get(N * i * l, 0) ^ 1
        want = {e for e, v in par.items() if v}
        Wg = max(d + i * th for i, d in degG.items())
        got = {i for i, d in degG.items() if d + i * th == Wg}
        check(Wg == W and got == want, 'symbol', tag, bin(P), bin(s), th, sorted(got), sorted(want), Wg, W)
        n += 1
    return n
tot = 0; cases = 0
for N, K in ((2, 7), (4, 6), (8, 4)):
    for low in range(1 << N):
        P = 1 << N | low
        if bdeg_hasse(P, 1) is None: continue
        for k in range(1, K + 1):
            for slow in range(1 << k):
                s = 1 << k | slow
                tot += symbol_check(P, s, 'exh'); cases += 1
    print('C exhaustive N=%d, all s of degree 1..%d (including s with s\'=0): cases %d, (case,slope) checks %d, fails so far %d' % (N, K, cases, tot, fails), flush=True)
for N, K, R in ((8, 7, 300), (16, 3, 150), (16, 5, 40), (32, 2, 12)):
    for _ in range(R):
        P = 1 << N | random.getrandbits(N)
        if random.random() < 0.5: P &= ~random.getrandbits(N) | 1 << N
        if bdeg_hasse(P, 1) is None: continue
        k = random.randint(1, K); s = 1 << k | random.getrandbits(k)
        tot += symbol_check(P, s, 'rnd'); cases += 1
    print('C random N=%d, deg s <= %d: cumulative cases %d, checks %d, fails so far %d' % (N, K, cases, tot, fails), flush=True)
print('TOTAL FAILS', fails)
sys.exit(1 if fails else 0)
