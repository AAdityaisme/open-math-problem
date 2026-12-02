# Referee's own helpers: GF(2^k) arithmetic, polynomials as coefficient lists (low degree first),
# Hasse derivatives, top slope, and the space of common composites.  Written from scratch.
from fractions import Fraction as Fr
import itertools

PRIM = {1: 0b11, 2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101, 6: 0b1000011, 7: 0b10000011,
        8: 0b100011101, 9: 0b1000010001, 10: 0b10000001001, 11: 0b100000000101,
        12: 0b1000001010011, 13: 0b10000000011011, 14: 0b100010001000011,
        15: 0b1000000000000011, 16: 0b10001000000001011}


class GF:
    def __init__(s, k):
        s.k = k; s.q = q = 1 << k; mod = PRIM[k]
        s.exp = [0] * (2 * (q - 1) + 2); s.log = [0] * q
        x = 1
        for i in range(q - 1):
            s.exp[i] = x; s.log[x] = i
            x <<= 1
            if x & q: x ^= mod
        assert x == 1 and len(set(s.exp[:q - 1])) == q - 1, "modulus not primitive"
        for i in range(q - 1, 2 * (q - 1) + 2): s.exp[i] = s.exp[i - (q - 1)]
        s.tab = [[s.mul_(a, b) for b in range(q)] for a in range(q)] if k <= 4 else None

    def mul_(s, a, b):
        return 0 if a == 0 or b == 0 else s.exp[s.log[a] + s.log[b]]

    def mul(s, a, b):
        return s.tab[a][b] if s.tab else s.mul_(a, b)

    def inv(s, a):
        assert a
        return s.exp[(s.q - 1 - s.log[a]) % (s.q - 1)]

    def pw(s, a, e):
        if e == 0: return 1
        if a == 0: return 0
        return s.exp[(s.log[a] * e) % (s.q - 1)]


def trim(a):
    while a and a[-1] == 0: a.pop()
    return a

def deg(a): return len(a) - 1          # zero polynomial: -1

def padd(a, b):
    if len(a) < len(b): a, b = b, a
    r = list(a)
    for i, c in enumerate(b): r[i] ^= c
    return trim(r)

def pmul(F, a, b):
    if not a or not b: return []
    r = [0] * (len(a) + len(b) - 1); m = F.mul
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y: r[i + j] ^= m(x, y)
    return trim(r)

def pcomp(F, f, g):
    acc = []
    for c in reversed(f):
        acc = pmul(F, acc, g)
        acc = padd(acc, [c] if c else [])
    return acc

def peval(F, f, x):
    acc = 0; m = F.mul
    for c in reversed(f): acc = m(acc, x) ^ c
    return acc

def hasse(a, k):
    # D^k x^j = C(j,k) x^(j-k); C(j,k) is odd iff the binary digits of k are among those of j
    return trim([a[j] if (j & k) == k else 0 for j in range(k, len(a))])

def theta(u):
    """Top slope: max over 1 <= k < M of deg(D^k u)/(M-k); needs M >= 2 and u' != 0."""
    M = deg(u)
    assert M >= 2 and hasse(u, 1)
    return max(Fr(deg(hasse(u, k)), M - k) for k in range(1, M) if hasse(u, k))

def Jset(u, th):
    M = deg(u)
    return {k for k in range(1, M) if hasse(u, k) and Fr(deg(hasse(u, k))) == (M - k) * th}

def monic(F, N):
    for low in itertools.product(range(F.q), repeat=N):
        yield list(low) + [1]

def is_pow2(m): return m >= 1 and m & (m - 1) == 0


def dependencies(F, cols):
    """cols: list of coefficient lists.  Returns the linear dependencies, each as (index, comb)
    where comb is a coefficient list with comb[index] = 1 expressing that column `index` is a
    combination of EARLIER columns: sum_i comb[i]*cols[i] = 0."""
    n = len(cols); R = max(len(c) for c in cols)
    basis = []; out = []; m = F.mul
    for idx, col in enumerate(cols):
        v = list(col) + [0] * (R - len(col)); comb = [0] * n; comb[idx] = 1
        for pr, bv, bc in basis:
            c = v[pr]
            if c:
                v = [x ^ m(c, y) for x, y in zip(v, bv)]
                comb = [x ^ m(c, y) for x, y in zip(comb, bc)]
        p = next((i for i, x in enumerate(v) if x), None)
        if p is None:
            out.append((idx, comb))
        else:
            iv = F.inv(v[p])
            basis.append((p, [m(iv, x) for x in v], [m(iv, x) for x in comb]))
    return out

def dependencies2(cols):
    """Same over F_2 with columns given as int bitmasks; comb is a bitmask over column indices."""
    basis = []; out = []
    for idx, v in enumerate(cols):
        comb = 1 << idx
        for pb, bv, bc in basis:
            if v >> pb & 1: v ^= bv; comb ^= bc
        if v == 0: out.append((idx, comb))
        else: basis.append((v.bit_length() - 1, v, comb))
    return out

def powers(F, P, J):
    r = [[1]]
    for _ in range(J): r.append(pmul(F, r[-1], P))
    return r

def common_composites(F, powP, powQ, J):
    """Columns in the order P^0, Q^0, P^1, Q^1, ..., P^J, Q^J.  Returns (degs, alpha, beta):
    degs = sorted list of j <= J at which a new common composite of exact degree j appears
    (0 is always there), and (alpha, beta) the one of least positive degree (None if none <= J)."""
    cols = []
    for j in range(J + 1): cols.append(powP[j]); cols.append(powQ[j])
    if F.q == 2:
        deps = dependencies2([sum(c << i for i, c in enumerate(col)) for col in cols])
        deps = [(idx, [(comb >> i) & 1 for i in range(len(cols))]) for idx, comb in deps]
    else:
        deps = dependencies(F, cols)
    degs = []; alpha = beta = None
    for idx, comb in deps:
        assert idx % 2 == 1, "a power of P depends on lower columns: impossible"
        j = idx // 2; degs.append(j)
        if j > 0 and alpha is None:
            alpha = trim([comb[2 * i] for i in range(J + 1)])
            beta = trim([comb[2 * i + 1] for i in range(J + 1)])
            assert deg(alpha) == j and deg(beta) == j and alpha[-1] == 1 and beta[-1] == 1
    return degs, alpha, beta

def pstr(a):
    return '[' + ','.join(str(c) for c in reversed(a)) + ']'
