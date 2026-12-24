# Lunnon's description of A140401: proof

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Notation: φ = (1+√5)/2, F_k Fibonacci numbers, f(a) = ⌊3φa⌋. Lemma names are those in `LunnonThreeSums.lean`.

**Theorem.** Let S be the set of sums of three distinct elements taken inside one of the classes
{n ≥ 1 : ⌊3φn⌋ − 3⌊φn⌋ = r}, r = 0, 1, 2. The positive integers outside S are exactly
F_k, F_k+F_{k−3}, F_k+F_{k−2}, F_{2k}+F_{2k−5}, F_{2k+1}−F_{2k−4}, F_{2k+1}+F_{2k−3}, all subscripts positive.

## 1. Two cones

Since 3⌊φa⌋ ≤ f(a) < 3⌊φa⌋+3, the class of a is f(a) mod 3 (`A140397_eq`).
For integers (a, q) put Q(a,q) = 9a² + 3aq − q² = (3φa − q)(3a/φ + q).

- Low: a > 0, Q > 0. Then q < 3φa.
- High: q > 0, Q < 0. Then q > 3φa.

Rep(P; N, M) says: there are three distinct pairs (a_i, q_i) in the cone P, the q_i congruent mod 3,
with Σa_i = N and Σq_i = 3M.

**From S to both cones** (`rep_of_mem_S`). If N = a+b+c in S, the values f(a), f(b), f(c) are congruent mod 3,
so their sum is 3k, and 0 < 3φN − 3k < 3 gives k = ⌊φN⌋. The pairs (a, f(a)) give Rep(Low; N, ⌊φN⌋), and
the pairs (a, f(a)+1) give Rep(High; N, ⌊φN⌋+1).

## 2. The norm decides Rep

Write n₋ = N² + NM − M² and n₊ = −n₋ = M² − MN − N².

**Proposition.**
(a) If N > 0, 3M > −N, n₋ > 0: Rep(Low; N, M) holds iff n₋ ∉ {1, 4, 5, 9, 11} (`low_iff`).
(b) If M > 0, 3N > −4M, n₊ > 0: Rep(High; N, M) holds iff n₊ ∉ {1, 4, 5} (`high_iff`).

*Descent.* The map (a, q) → (5a − q, −9a + 2q) and its inverse (2a + q, 9a + 5q) are multiplication by φ^{∓4}.
They preserve Q and each cone. Since q → 2q ≡ −q mod 3, they preserve "the q_i are congruent mod 3".
On sums they act by (N, M) → (5N − 3M, −3N + 2M), which preserves n₋. So Rep and the norm are both invariant,
and descent moves (N, M) into −N < 3M ≤ 4N (Low) or −4M < 3N ≤ M (High).

*In the domain.* Low: n₋ ≥ 5N²/9.
- N ≥ 8: (1, 0), (1, 3), (N−2, 3M−3) is a representation.
- N ≤ 7: finitely many (N, M). A bounded search finds a representation whenever n₋ is not exceptional
  (`low_base_rep`, checked by the kernel). If n₋ is exceptional then N ≤ 4 and no triple exists (`low_base_not`).

High: n₊ ≥ 5M²/9.
- M ≥ 8: (0, 3), (−1, 3), (N+1, 3M−6) is a representation.
- M ≤ 7: finite, the same way (`high_base_rep`, `high_base_not`; exceptional norms force M ≤ 3).

## 3. Exceptional norms are the list

By the same descent, an exceptional (N, M) is a φ^{4j}-multiple of one of 12 Low points
(1,0) (1,1) (2,0) (2,2) (2,1) (3,4) (3,0) (3,3) (3,1) (3,2) (4,−1) (4,5) or 6 High points
(−1,1) (0,1) (−2,2) (0,2) (−1,2) (1,3) (`low_orbit`, `high_orbit`). Reading off N:

| norm | N |
|---|---|
| ±1 | F_k |
| ±4 | 2F_{k+2} = F_{k+3} + F_k |
| ±5 | F_{k+2} + F_k |
| 9 (Low only) | F_{2k+1} + F_{2k−3} |
| 11 (Low only) | F_{2k} + F_{2k−5} and F_{2k+1} − F_{2k−4} |

This gives `listed_of_low`, `listed_of_high`. Conversely each listed N has an M ≥ 0 with exceptional norm, by
Cassini (`norm_of_listed`). The asymmetry between Low and High is why the last three families need a fixed parity.

## 4. Listed ⇒ not in S (`not_mem_of_listed`)

Take M ≥ 0 with exceptional norm. For N ≥ 14 the factorisation n₋ = (φN − M)(N/φ + M), with N/φ > 8 and
|n| ≤ 11, forces |φN − M| < 1. So M is ⌊φN⌋ (Low) or ⌊φN⌋+1 (High), and Section 2 contradicts Section 1.
For N ≤ 13, ⌊φN⌋ is computed and one of the two norms is exceptional.

## 5. Not listed ⇒ in S (`mem_of_not_listed`)

Every N ≤ 13 is listed, and so is 16. Let N ≥ 14, N ≠ 16, M = ⌊φN⌋, y = 3(φN − M) ∈ (0, 3).

- **y ≤ 1.** By Section 3, n₋ is not exceptional, so Rep(Low; N, M) holds. The positive numbers 3φa_i − q_i sum to
  y ≤ 1, so each is below 1 and q_i = f(a_i). The a_i are one class, and distinct: equal a's would have equal q's.
- **y ≥ 2.** Likewise Rep(High; N, M+1). The positive numbers q_i − 3φa_i sum to 3 − y ≤ 1, so f(a_i) = q_i − 1.
  Also a_i > 0, because q_i ≥ 1.
- **1 < y < 2.** f(2) = 9, f(5) = 24, f(7) = 33, all class 0, with 3φa − f(a) ≈ 0.708, 0.271, 0.979.
  If y < 1.9 use 2 + 5 + (N−7); if y ≥ 1.9 use 2 + 7 + (N−9). In each case the third remainder lies in (0, 1),
  so its f-value is 3M − 33 or 3M − 42, again class 0. Distinctness fails only for N ∈ {9, 12} or {11, 16}. ∎
