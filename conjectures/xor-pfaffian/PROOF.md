# Proof of the ratio formula in A359335

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Notation: e(n) is the highest power of 2 dividing n; [x odd] is 1 or 0; sgn is the sign. a(n)² = det J_n, where J_n has
entries sgn(j−i)·(i XOR j) for 1 ≤ i, j ≤ 2n. **Claim:** a(n)/a(n−1) = 2(4e(n)−1)/(2e(n)−1) for n > 1.

## The idea

Pairing the indices {2a, 2a+1} almost reproduces the same matrix at half the size. It does so exactly once a parameter u
is added. For 0 ≤ i, j < N and x = i XOR j, let

    K_u(N)_{ij} = sgn(j−i) · (u·x + (u−1)·[x odd]).

K_1 is the XOR matrix with indices from 0. For u ≥ 1 put

    g_u(0) = 2u−1,   g_u(j) = 2(2u−1)(4u·e(j)−1)/(2u·e(j)−1) for j ≥ 1,   P_u(n) = g_u(0)···g_u(n−1) > 0.

**Theorem A.** det K_u(2n) = P_u(n)² for all n ≥ 0 and u ≥ 1.
**Theorem B.** det J_n = (P_1(n+1)/2)² for all n ≥ 1.

Theorem B gives a(n) = P_1(n+1)/2, so a(n)/a(n−1) = g_1(n) = 2(4e(n)−1)/(2e(n)−1) for n ≥ 2. ∎
(At n = 1 the ratio is 3, not 6, because a(0) = 1 is not P_1(1)/2 = 1/2. This is why the entry says n > 1.)

## Tools

Let S = (sgn(j−i)), T = ((−1)^{i+j} sgn(j−i)), X = (sgn(j−i)·(i XOR j)), all m × m with indices from 0, and t = 2u−1.

**Lemma 1.** For even m, ST = 1 and det S = 1. *Proof.* Alternating sums over range(m) give ST = 1. By Lemma 2 with the
last two indices removed, det S_{m−2} = det S_m · 1², and det S_0 = 1.

**Lemma 2 (Jacobi for a pair).** Let A be skew and invertible with Ay = e_p. Deleting rows and columns p, q (p ≠ q)
leaves a matrix of determinant det A · y_q². *Proof.* The minor is det A times the 2 × 2 determinant of A⁻¹ on {p, q}.
A⁻¹ is skew and (A⁻¹)_{qp} = y_q.

**Lemma 3 (halving).** For even m, det K_u(2m) = (2t)^m · det K_{2u}(m).
*Proof.* Order the indices as evens 2a, then odds 2a+1. Since (2a) XOR (2b) = (2a+1) XOR (2b+1) = 2(a XOR b), and the mixed
ones are 2(a XOR b)+1, the matrix becomes

    B = [ 2uX            2uX + tS + t ]
        [ 2uX + tS − t   2uX          ].

With V = [1 1; 1 −1], VBV = [8uX + 2tS, −2t; 2t, −2tS]. Multiplying on the right by [1 0; T 1] and using ST = 1 gives

    [ 8uX + 2tS − 2tT   −2t  ]
    [ 0                 −2tS ].

As a XOR b has the parity of a+b, 8uX + 2tS − 2tT = 4K_{2u}(m). Take determinants: (det V)² = 4^m, det S = 1, m is even. ∎

**Lemma 4 (solving through the halving).** For even m, if 4K_{2u}(m)p = f − Tg and q = T(p − g/(2t)), then
B(p+q, p−q) = ((f+g)/2, (f−g)/2). *Proof.* Expand, using Sq = p − g/(2t) and 8uX + 2tS − 2tT = 4K_{2u}(m).

## Theorem A

**Dropping a pair.** For even n ≥ 2, det K_u(2n−2) = det K_u(2n)/(2(4u−1))².
Write l = n−1 for the last index in the half-size system, and l' = n−2. The last two columns of K_{2u}(n) differ by
(4u−1)(χ + 2e_l), where χ_i = (−1)^i, and the last column of T is −χ − e_l. So p = (e_l − e_{l'})/(4(4u−1)) satisfies
4K_{2u}(n)p = e_l − Te_l. Lemma 4 with f = g = e_l gives y with K_u(2n)y = e_{2n−2} and
y_{2n−1} = p_l − q_l = 1/(2(4u−1)). Apply Lemma 2.

**Product identities.** From e(2i) = 2e(i) and e(2i+1) = 1: g_u(2i)·g_u(2i+1) = 2t·g_{2u}(i) for all i ≥ 0. So
P_u(2i) = (2t)^i P_{2u}(i). Also g_u(2i+1) = 2(4u−1).

**Induction on n, for all u at once.** Even n = 2i > 0: Lemma 3 gives det K_u(4i) = (2t)^{2i} P_{2u}(i)² = P_u(2i)².
Odd n = 2i+1 ≥ 3: the even case at 2i+2 (which uses i+1 < n) and the drop step give
(P_u(2i+2)/g_u(2i+1))² = P_u(2i+1)². The cases n = 0, 1 are direct. ∎

## Theorem B (from indices 0.. to indices 1..)

**Odd n.** J_n is K_1(2n+2) with its first and last index removed. Let R = K_2(n+1), invertible by Theorem A, and
Rp = −χ/4. Since R is skew, 0 = pᵀRp = −(χ·p)/4, so χ·p = 0. Lemma 4 with g = −e_l and f = e_l gives y with
K_1(2n+2)y = e_{2n+1}. Here (Tp)_0 = χ·p − p_0 = −p_0, so q_0 = −p_0 − 1/2 and y_0 = p_0 + q_0 = −1/2.
Lemma 2 gives det J_n = det K_1(2n+2)/4 = (P_1(n+1)/2)².

**Even n = 2r ≥ 2.** J_{2r} is J_{2r+1} with its last two indices removed. Define z on 1..4r+2 by z_1 = 0;
z_{2b} = 2(−1)^b and z_{2b+1} = −2(−1)^b for 1 ≤ b < 2r; z_{4r} = −1, z_{4r+1} = 0, z_{4r+2} = 1. Alternating sums give
J_{2r+1}z = 6e_{4r+1}. By Lemma 2, det J_{2r} = det J_{2r+1}/36 = (P_1(2r+2)/12)², and P_1(2r+2) = 6·P_1(2r+1). ∎
