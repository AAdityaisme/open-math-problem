# Records of a(n+1) = a(floor(n/a(n))) + c

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Fix c ≥ 1, a(0) = 1. Put u_k = 1 + ck, R_0 = 0, R_{k+1} = u_k R_k + 1.
(c = 1: R = A002627. c = 2: R = A286286.)

**Theorem.** The record indices of a are exactly R_0 < R_1 < R_2 < ..., and a(R_k) = u_k.

Every value of a is some u_k, by induction. R is strictly increasing, since u_k ≥ 1.

**Lemma.** For all n, k ≥ 0:
- (U) if n < R_{k+1}, then a(n) ≤ u_k;
- (L) if n ≥ u_k R_{k+1}, then a(n) ≥ u_{k+1}.

Proof by strong induction on n. For n = 0, (U) is a(0) = 1 and (L) is vacuous. Let n = m+1,
a(m) = u_M, q = floor(m/u_M), so a(n) = a(q) + c. By (U) at m, R_M ≤ m.

*(U).* k = 0 is vacuous because R_1 = 1. Let k = j+1, so m + 1 < R_{j+2} = u_{j+1} R_{j+1} + 1,
i.e. m < u_{j+1} R_{j+1}. By (U) at m, M ≤ j+1. We need m < u_M R_{j+1}.
- M = j+1: this is the inequality just stated.
- M ≤ j: by (L) at m (contrapositive), m < u_M R_{M+1} ≤ u_M R_{j+1}.

So q < R_{j+1}, and (U) at q gives a(q) ≤ u_j, hence a(n) ≤ u_{j+1}.

*(L).* k = 0: a(n) = a(q) + c ≥ 1 + c. Let k = j+1, so m ≥ u_{j+1} R_{j+2} - 1. We need u_j R_{j+1} u_M ≤ m.
- M ≤ j+2: u_j u_{j+2} = u_{j+1}^2 - c^2 ≤ u_{j+1}^2, so
  u_j u_M R_{j+1} ≤ u_{j+1}^2 R_{j+1} = u_{j+1} R_{j+2} - u_{j+1} ≤ m.
- M = N+1 with N ≥ j+2: u_j u_{N+1} ≤ u_{j+1} u_N (the difference is c^2 (N-j)), so
  u_j u_M R_{j+1} ≤ u_N u_{j+1} R_{j+1} ≤ u_N R_{j+2} ≤ u_N R_N ≤ R_{N+1} = R_M ≤ m.

So q ≥ u_j R_{j+1}, and (L) at q gives a(q) ≥ u_{j+1}, hence a(n) ≥ u_{j+2}. ∎

**Values.** a(R_0) = 1. Suppose a(R_k) = u_k and let m = u_k R_k = R_{k+1} - 1. Then a(m) ≤ u_k by (U), and
a(m) ≥ u_k by (L) with k-1 (m ≥ u_{k-1} R_k; for k = 0, m = 0). So a(R_{k+1}) = a(m/u_k) + c = a(R_k) + c = u_{k+1}.

**Theorem.** If m < R_{k+1} then a(m) ≤ u_k < a(R_{k+1}), so each R_k is a record. Conversely let n be a record,
a(n) = u_M. If R_M < n, then a(R_M) = u_M = a(n) contradicts the record. If n < R_M, then M ≥ 1 and (U) gives
a(n) ≤ u_{M-1}, a contradiction. So n = R_M. ∎
