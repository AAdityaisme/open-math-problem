"""Brute-force checks of the elementary lemmas in Yan, arXiv:2612.11282 (Lemmas 2.1, 2.2, eq. (4.1) 'lift'),
and of the wrapper that turns Theorem 1.1 at k = 4 into the 0-in-A statement. Finite random instances only."""
import random
from itertools import combinations, combinations_with_replacement

def exact(A, h, lim):
    s = {0}
    for _ in range(h):
        s = {x + a for x in s for a in A if x + a <= lim}
    return s

def atmost(A, h, lim):
    out, s = set(), {0}
    for _ in range(h):
        s = {x + a for x in s for a in A if x + a <= lim}
        out |= s
    return out

random.seed(881)
n_trans = n_lift = n_sep = n_wrap = n_chain = 0

for _ in range(400):
    A = set(random.sample(range(1, 26), random.randint(1, 8)))
    D = set(random.sample(sorted(A), random.randint(0, min(3, len(A)))))
    S_A = {1} | {a + 1 for a in A}
    lim = 70
    for j in range(1, 6):
        lhs = atmost(A - D, j, lim)
        rhs = exact(S_A - {d + 1 for d in D}, j, lim + j)
        for n in range(1, lim + 1):
            assert (n in lhs) == (n + j in rhs), ("trans", A, D, j, n)
            n_trans += 1

for _ in range(400):
    C = {1} | set(random.sample(range(2, 22), random.randint(0, 6)))
    for m in range(2, 6):
        T = {1} | {m * c for c in C}
        for j in range(1, 6):
            lim = 45
            big = atmost(T, m - 1 + j, m * lim + m - 1)
            small = atmost(C, j, lim)
            for u in range(1, lim + 1):
                assert (m * u + m - 1 in big) == (u in small), ("lift", C, m, j, u)
                n_lift += 1

def nbr(S):
    sums = {}
    for x, y in combinations_with_replacement(sorted(S), 2):
        sums.setdefault(x + y, []).append((x, y))
    N = {a: {a} for a in S}
    for reps in sums.values():
        if len(reps) > 1:
            for p, q in combinations(reps, 2):
                ent = set(p) | set(q)
                for a in ent:
                    N[a] |= ent
    return N, sums

for _ in range(300):
    S = set(random.sample(range(1, 400), random.randint(5, 14)))
    N, sums = nbr(S)
    for D in combinations(sorted(S), 3):
        if any(N[a] & N[b] for a, b in combinations(D, 2)):
            continue
        n_sep += 1
        for x in S:
            bad = [a for a in D if len(sums[a + x]) > 1]
            assert len(bad) <= 1, ("sep(i)", S, D, x)
        for t in range(2, 800):
            assert sum(1 for a in D if t - a in S) <= 2, ("sep(ii)", S, D, t)

for _ in range(300):
    X = set(random.sample(range(1, 30), random.randint(1, 7)))
    for h in range(1, 6):
        lim = 60
        assert exact(X | {0}, h, lim) == {0} | atmost(X, h, lim)
        n_wrap += 1

# chain: n not in 4(S\D')  =>  2(n-4)+1 not in Sigma_{<=5}(({1} u 2A) \ 2D), with A = S-1, D = D'-1
for _ in range(300):
    S = {1, 2} | set(random.sample(range(3, 40), random.randint(3, 9)))
    Dp = set(random.sample(sorted(S - {1, 2}), 3))
    A = {s - 1 for s in S if s >= 2}
    D = {d - 1 for d in Dp}
    A4 = {1} | {2 * a for a in A}
    lim = 60
    four = exact(S - Dp, 4, lim)
    five = atmost(A4 - {2 * d for d in D}, 5, 2 * lim)
    for n in range(5, lim + 1):
        assert (n in four) == (2 * (n - 4) + 1 in five), ("chain", S, Dp, n)
        n_chain += 1

print("trans", n_trans, "lift", n_lift, "separated triples", n_sep, "wrapper", n_wrap, "chain", n_chain, "all pass")
