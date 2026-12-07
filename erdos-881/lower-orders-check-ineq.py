"""Exact-arithmetic check of the appendix inequalities of lower-orders-proof.tex.

Every quantity is an integer or Fraction; worst-case parameter values allowed by
each inequality's hypotheses are plugged in. Also brute-forces the translator /
head lacunarity lemmas and the Case I head-cancellation of Lemma R4 on a toy set.
"""
from fractions import Fraction as Fr
from itertools import combinations_with_replacement as cwr
import sys

def consts(w):
    gamma = 8 * w - 2
    Lam = 1 << gamma
    DE = 1
    while DE < 8 * w:
        DE *= 2
    MQ = DE // 2
    D = max(64, 2 * w + 4)
    cst = DE * Lam
    A1 = w * (gamma + 1)
    A2 = 2 * A1
    i0 = 3 * w * w + 8 * w + 20
    C1 = 1 << i0
    return dict(gamma=gamma, Lam=Lam, DE=DE, MQ=MQ, D=D, cst=cst, A1=A1, A2=A2, i0=i0, C1=C1)

def iroot(n, k):
    lo, hi = 0, 1 << (n.bit_length() // k + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo

def level(w, i):
    c = consts(w)
    nu = 1 << i
    lo = 1 << (c['gamma'] * i)
    hi = c['Lam'] * lo
    K = nu ** 8
    E = lo // c['DE']
    assert E * c['DE'] == lo
    N = K ** (w - 1)
    return nu, lo, hi, K, E, N

results = []
def check(name, ok):
    results.append((name, ok))
    if not ok:
        print("FAIL", name)

def run(w, i):
    c = consts(w)
    nu, lo, hi, K, E, N = level(w, i)
    C1, A1, A2, DE, MQ, D, Lam, gamma = c['C1'], c['A1'], c['A2'], c['DE'], c['MQ'], c['D'], c['Lam'], c['gamma']
    tag = f"w={w},i={i}"
    sig = nu // C1 - 1
    assert C1 * (sig + 1) <= nu
    o = nu ** 9
    check(f"N1 {tag}", 8 * (o + w * K + 1) ** 4 * (sig + 1) <= E)
    check(f"N2 {tag}", 32 * N <= E)
    check(f"N3 {tag}", 128 * 512 * N * E + 128 * N * N * E + 128 * 512 * N * N <= 512 * N * N * E)
    check(f"N4 {tag}", 32 * nu * hi <= K ** w)
    g = 2 * A1 * K
    check(f"N5/N6 {tag}", 32 * nu * w * K ** w * (g + w * K + 1) ** (w - 1) * sig <= E * E)
    x = A2 * K
    check(f"N7 {tag} (o=kappa=nu)", 64 * (w - 1) * (nu + x + (w - 1) * nu + 1) ** 4 <= lo)
    budget = nu // C1
    check(f"N8 {tag} (bound form)", 64 * (w - 1) * (w - 1) ** w * budget * (x + 1) ** (w - 1) <= lo)
    o1 = iroot(nu // C1, w + 2) - 1
    assert C1 * (o1 + 1) ** (w + 2) <= nu < C1 * (o1 + 2) ** (w + 2)
    check(f"N8 {tag} (o max, kappa=0)", 64 * (w - 1) * (o1 + 1) ** (w + 2) * (x + 1) ** (w - 1) <= lo)
    k1 = iroot(nu // C1, w) - 1
    assert C1 * (k1 + 1) ** w <= nu < C1 * (k1 + 2) ** w
    check(f"N8 {tag} (kappa max, o=0)", 64 * (w - 1) * (x + 1) ** (w - 1) * ((w - 1) * k1 + 1) ** w <= lo)
    check(f"phase E>=512 {tag}", E >= 512 and N > 512)
    check(f"phase 8wE-4(w-1)E>4wE {tag}", lo >= 8 * w * E and 8 * w * E - 4 * (w - 1) * E > 4 * w * E)
    check(f"phase |J_b| interval {tag}", hi - 4 * w * E >= 4 and Fr(hi - 4 * w * E, 2) >= E)
    check(f"step (a) {tag}", hi < nu ** (gamma + 1))
    check(f"P1 count {tag}", 256 * (w - 1) * nu <= lo)
    check(f"plant interval {tag}", Fr(lo, 4 * (w - 1)) >= 8)
    j = i
    check(f"St1(i) {tag}", Fr(512 ** j, 2) + A1 * 256 ** j <= 512 ** j)
    check(f"St1(ii) {tag}", 4 * A1 <= 255 * 2 ** j)
    ia = i
    o = 512 ** ia // 4
    m0 = ia + 2
    check(f"St1(iii) {tag}", 6 * o + 4 * A2 * 256 ** m0 <= 512 ** (m0 + 1))
    m = m0 + 1
    check(f"St1(iv) {tag}", 3 * o + 4 * A2 * 256 ** m <= 512 ** (m + 1))
    t = 2 ** (m + 1)
    check(f"St1(v) {tag}", 6 * o + 8 * A2 * 256 ** m + 4 * A1 * 256 ** (m + 1) + 4 * t <= 512 ** (m + 2))
    ib = c['i0'] + 10
    check(f"St1(vi) w={w},ib={ib}", 8192 + 4 * A2 * 256 ** ib <= 512 ** ib)
    check(f"St2 {tag}", 64 * (Fr(3, 2) * o + Fr(9, 4) * o * o) <= lo)

def run_w_only(w):
    c = consts(w)
    C1, A1, A2, DE, MQ, D, Lam, gamma, i0 = (c[k] for k in ('C1','A1','A2','DE','MQ','D','Lam','gamma','i0'))
    check(f"DE range w={w}", 8 * w <= DE < 16 * w and 4 * w <= MQ < 8 * w and DE < Lam)
    check(f"step (b) Lam/MQ>=D+1 w={w}", Lam >= MQ * (D + 1) and Fr(Lam * Lam, 2 * MQ) > 2)
    check(f"step (c) w={w}", 4096 <= 3 * Lam)
    check(f"step (d) w={w}", 4 * 2048 < 512 ** (i0 + 10))
    check(f"8A2<C1 w={w}", 8 * A2 < C1 and 2 * A1 <= C1)
    check(f"N1 const w={w}", 648 * DE < C1)
    check(f"N5 const w={w}", 32 * w * (16 * w * w) ** (w - 1) * DE * DE < C1)
    check(f"N7 const w={w}", 2 ** 6 * w * (16 * w * w) ** 4 < C1)
    check(f"N8 const w={w}", 64 * (w - 1) ** (w + 1) * (16 * w * w) ** (w - 1) < C1)
    check(f"A2+w+1<=16w^2 w={w}", A2 + w + 1 <= 16 * w * w and 2 * A1 + w + 1 <= 16 * w * w)
    check(f"2^{{8w+3}}<=C1 (N4) w={w}", 2 ** (8 * w + 3) <= C1)
    check(f"256(w-1)<C1 w={w}", 256 * (w - 1) < C1)
    Dq = Fr(D)
    check(f"plant J lower >2 w={w}", (Dq - Fr(1, 4)) / (w - 1) > 2)
    check(f"plant g=w-1 low w={w}", Dq / (w - 1) - Fr(1, 2) > Fr(3, 2))
    up1 = Dq / (w - 1) + Fr(1, 2) + Fr(w - 2, 4 * (w - 1))
    check(f"plant g=w-1 up w={w}", up1 < Dq / (w - 1) + Fr(3, 4) and Dq / (w - 1) + Fr(3, 4) < Dq)
    check(f"plant g=w-2 low w={w}", 2 * Dq / (w - 1) - Fr(1, 2) > 3)
    up2 = (Dq + Fr(1, 2)) - Fr(w - 3, w - 1) * (Dq - Fr(1, 4))
    check(f"plant g=w-2 up w={w}", up2 < 2 * Dq / (w - 1) + Fr(3, 4) <= Dq / 2 + Fr(3, 4) < Dq)
    check(f"P3 packing 2(w-2)>w w={w}", 2 * (w - 2) > w)
    check(f"D-1>w w={w}", D - 1 > w)
    check(f"i0>gamma w={w}", i0 > gamma)

def exponents(w):
    beta, theta, gamma = 8, 9, 8 * w - 2
    return dict(
        N1=(4 * theta + 1, gamma),
        N2=(8 * (w - 1), gamma),
        N4=(gamma + 1, beta * w),
        N5=(1 + beta * w + beta * (w - 1) + 1, 2 * gamma),
        N7=(4 * beta + 1, gamma),
        N8=(8 * (w - 1) + 1, gamma),
    )

def st3(w, Q, q, m):
    c = consts(w)
    gamma, A2, Lam, i0 = c['gamma'], c['A2'], c['Lam'], c['i0']
    i2 = m + 2 + 16 * A2 * q
    a, b = 3 * Q, 4 * q
    s = -3
    def lt(s):
        return a * (1 << (gamma * max(0, -s))) < b * (1 << (gamma * max(0, s)))
    while not lt(s):
        s += 1
    j = i2 + s
    ok1 = b * (1 << (gamma * max(0, s - 1))) <= a * (1 << (gamma * max(0, 1 - s)))
    ok2 = a * (1 << (gamma * max(0, -s))) <= 6 * q * (1 << (gamma * max(0, s)))
    lhs = (512 ** (m + 2)) + 4 * A2 * (1 << (8 * i2))
    ok3 = lhs <= (1 << (9 * j))
    check(f"St3 w={w} Q={Q} q={q} m={m}: j={j}>=i0", j >= i0 and ok1 and ok2 and ok3)

def toy_lacunary():
    S = [0, 1]
    q = 4
    R = [0, 2, 3]
    tr, pairs = [], []
    cur = list(S)
    for r in R:
        pr = []
        for _ in range(2):
            x = r + q * (1 + 5 * max(cur) + 1)
            cur.append(x); tr.append(x); pr.append(x)
        pairs.append(tuple(pr))
    O = sorted(set(cur))
    def is_b2(X):
        nz = [x for x in X if x]
        seen = {}
        for k in (1, 2):
            for t in cwr(nz, k):
                s = sum(t)
                if s in seen and seen[s] != t:
                    return False
                seen[s] = t
        return True
    def bsh(X, P):
        for (c, cp) in P:
            lhs = {}
            for t in cwr(X, 2):
                lhs.setdefault(sum(t) + cp, []).append(tuple(sorted(t + (cp,))))
            for t in cwr(X, 2):
                v = sum(t) + c
                for mset in lhs.get(v, []):
                    if mset != tuple(sorted(t + (c,))):
                        return False
        return True
    check("toy Lemma tr: B2", is_b2(O))
    check("toy Lemma tr: Bsh", bsh(O, pairs))
    Qm, b = q, 1
    heads = {}
    curmax = max(O)
    for r in [r for r in range(Qm) if r != b]:
        h = curmax * 6 + 1
        while h % Qm != r:
            h += 1
        heads[r] = h
        curmax = h
    Oext = sorted(set(O) | set(heads.values()))
    check("toy heads: B2(O_ext)", is_b2(Oext))
    check("toy heads: Bsh(O_ext,Pc)", bsh(Oext, pairs))
    Op = [x for x in Oext if x != b]
    hd = set(heads.values())
    def hof(c):
        return heads[(-c) % Qm]
    r1 = next(r for r in (1, 2, 3) if r % Qm != b and (2 * r) % Qm != b)
    r2 = (b - r1) % Qm
    h1, h2 = heads[r1], heads[r2]
    bad = 0
    sums3 = {}
    for t in cwr(Op, 3):
        sums3.setdefault(sum(t), []).append(t)
    sums4 = {}
    for t in cwr(Op, 4):
        sums4.setdefault(sum(t), []).append(t)
    for c in Op:
        if (-c) % Qm != b:
            bad += len(sums3.get(b + c + hof(c), []))
        else:
            bad += len(sums4.get(b + c + h1 + h2, []))
    for c1, c2 in cwr(Op, 2):
        if (c1 + c2) % Qm == b:
            bad += len(sums3.get(c1 + c2 + h1 + h2 - b, []))
    check("toy R4 Case I (no X): no representations", bad == 0)

if __name__ == "__main__":
    for w in (5, 6, 7, 16):
        i0 = consts(w)['i0']
        for i in (i0, i0 + 1, i0 + 5, 2 * i0):
            run(w, i)
        print(f"w={w}: i0={i0}, sampled i in {{i0, i0+1, i0+5, 2*i0}} done", flush=True)
    for w in range(5, 301):
        run_w_only(w)
    bad_exp = []
    for w in range(5, 10001):
        for k, (l, r) in exponents(w).items():
            if not l <= r:
                bad_exp.append((w, k, l, r))
    check("nu-exponent ordering w=5..10000", not bad_exp)
    print("tightest nu-exponent slack at w=5:", {k: r - l for k, (l, r) in exponents(5).items()})
    for w in (5, 6):
        i0 = consts(w)['i0']
        for (Q, q) in ((1, 1), (1024, 1), (1, 7), (5000, 3), (1, 1024)):
            st3(w, Q, q, i0)
    toy_lacunary()
    fails = [n for n, ok in results if not ok]
    print(f"checks: {len(results)}, failures: {len(fails)}")
    sys.exit(1 if fails else 0)
