# Proof: A268811 is A000452 read along A006997

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.
Updated: 2026-12-23. Every step is in `GpFreeAlongAp.lean`; names in `code` are Lean names.

**Theorem** (`A268811_eq`). For all n ≥ 0, A268811(n+1) = A000452(A006997(n) + 1).

**Corollary** (`A268811_conjecture`). Every term of A268811 is in A000452, and for every k > 0 the value A000452(k)
first appears at index A265316(k) + 1.

Notation: positions are 0-based, c(n) = A006997(n), g(0) < g(1) < ... are the terms of A000452 (g(i) = A000452(i+1)),
G(x) = number of terms of A000452 below x. T = nonnegative integers with no ternary digit 2.

## 1. The greedy AP-free partition
Define c by c(0) = 0, c(3n+r) = floor((3c(n)+r)/2) for r in {0,1,2} (`c`, `c_rec`). So for j < 3
c(3m+j) = p if and only if 3c(m)+j is 2p or 2p+1. (*)

**Lemma 1** (`c_apfree`). If x + n = 2y and c(x) = c(y) = c(n), then x = y.
By (*) the last ternary digits of x, y, n lie in one two-element set {2p, 2p+1} mod 3. Two residues cannot form a
nonconstant 3-term AP mod 3, so the digits agree. Remove them and induct on y.

**Lemma 2, the key step** (`key`). For every n:
- Z(n): if q ≤ p and 2p − q ≤ c(n), there are t ≤ m with 2m = t + n, c(m) = p, c(t) = q, and t < m when p < c(n).
- M(n): if q ≤ p < c(n) and 2p − q ≤ c(n), there are t ≤ m with 2m = t + n − 1, c(m) = p, c(t) = q, and t < m when q < p.
- P(n): if q < p and 2p − q ≤ c(n) + 1, there are t < m with 2m = t + n + 1, c(m) = p, c(t) = q.

Joint strong induction on n. n = 0 is immediate. Let n = 3k + r. In Z with p = c(n), take m = n = t if q = p; if q < p the
hypothesis 2p − q ≤ c(n) fails. Otherwise, pick f, h in {0,1} and write
2p + f = 3p' + j, 2q + h = 3q' + l. If c(m') = p' and c(t') = q', then m = 3m' + j and t = 3t' + l have c(m) = p and
c(t) = q by (*), and 2m = t + n + e holds exactly when 2m' = t' + k + e' with 3e' = l + r + e − 2j. For every
(e, r, p mod 3, q mod 3), separately for q < p and q = p, some choice of (f, h) gives e' in {−1, 0, 1} and makes (p', q')
satisfy the hypotheses of the matching statement at k. That is a finite table; Lean checks each entry with `omega`
(`step_z0` ... `step_p2`), and `gen.py` generated it.

**Lemma 3** (`A006997_eq`). c = A006997. Lemma 1 says class c(n) is allowed at n. Z(n) with q = p says each class p < c(n) is
blocked. This reproves the Gerver-Propp-Simpson recursion, so nothing is cited.

## 2. The greedy GP-free set
Call v ≥ 1 good if every exponent in its factorization is in T.

**Lemma 4** (`good_gpfree`). Good u, w, v with w² = uv have u = w: exponentwise this is "T has no nonconstant 3-term AP".

**Lemma 5** (`good_decomp`). Every v ≥ 1 is u s² with u and us good. Exponentwise: each e is a + 2s with a and a+s in T
(induct on ternary digits; digit 2 becomes a-digit 0, s-digit 1). If v is not good then s ≥ 2.

**Lemma 6** (`A000452_eq`). The terms of A000452 are the good numbers in order (Rankin; Brown-Gordon), by Lemmas 4 and 5.

## 3. The counting inequality
**Lemma 7** (`dens`). For u ≥ 1 and s ≥ 2, 2G(us) ≤ G(us²) + G(u). That is, [u, us) holds at most as many good numbers
as [us, us²).

- Upper bound: good numbers are never 4 mod 8, so [u, us) has at most (7/8)(us − u) + 1.
- Lower bound: v is good if v is not 4 mod 8 and is not divisible by 32, 9, or d² for odd d ≥ 5. Since the sum of 1/d² over
  odd d ≥ 5 is at most 1/8, and 1 − 1/8 − 1/32 − 1/9 − 1/8 = 175/288, the interval [us, us²) has at least
  (175/288)(us² − us) − 3 − J, where J ≤ (√(us²) − 3)/2 counts the odd d ≥ 5 that matter.
- The lower bound beats the upper one when s ≥ 4, when s = 3 and u ≥ 3, and when s = 2 and u ≥ 22 (`large_arith`). The other
  23 pairs (s = 2, u ≤ 21; s = 3, u ≤ 2) are a finite check inside [1, 100) (`small_case`, by kernel evaluation).

## 4. The theorem
Strong induction on n. Suppose position i holds g(c(i)) for all i < n.

- **g(c(n)) is allowed.** If positions n−2k, n−k, n were in GP, Lemma 4 makes the three values equal, so the three classes are
  equal, which contradicts Lemma 1.
- **Every smaller v ≥ 1 is blocked** (`blocked`).
  - v good: v = g(p) with p < c(n). Z(n) with q = p gives positions t < m < n in AP with n, both holding v.
  - v not good: v = u s² as in Lemma 5. Let q = G(u) and p = G(us), so q < p and g(q) = u, g(p) = us. Since v < g(c(n)),
    G(v) ≤ c(n), and Lemma 7 gives 2p − q ≤ G(v) ≤ c(n). Z(n) gives t < m < n in AP with n holding u and us, and u, us, v is a GP.

The corollary follows because k ↦ A000452(k) is injective and A265316(k) is the least n with A006997(n) + 1 = k. ∎


> **Referee notes (codex, 2026-12-23):** (1) Lemma 7 exposition: read the bound as J <= max(0, (sqrt(u s^2) - 3)/2); the displayed form is negative at u=1, s=2. The Lean proof handles small cases separately and uses u s^2 >= 16, so it is unaffected. (2) Credit Gerver–Propp–Simpson 1988 (PAMS, doi 10.1090/S0002-9939-1988-0929018-1), whose strengthened Theorem 2 already gives same-class blocking and a shifted witness in adjacent classes; the general arbitrary-gap witness and the interval count are the new step here.
