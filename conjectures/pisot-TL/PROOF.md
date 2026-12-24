# Proofs: ten floor / ceiling / strict Pisot recurrences

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Lean: `PisotTL.lean` (all steps below are checked there). Write a for the Pisot sequence, D_n = w_n w_{n+2} − w_{n+1}².

**Rounding windows.** Let c be the linear candidate with the right initial terms, c > 0, and R_n = c_{n+1}² − c_n c_{n+2}.
- floor (T): c is the sequence iff 0 ≤ R_n < c_n.
- ceiling (L): iff −c_n < R_n ≤ 0.
- strict T ("greatest m with m/a(n+1) < a(n+1)/a(n)"): iff 0 < R_n ≤ c_n.

So each entry reduces to one window inequality for all n.

**1. Order 2 (A010920, A048580).** For c'' = pc' + qc the minor is geometric. A010920: R_n = 3^n and c_n > 3^n.
A048580: R_n = −2·2^n and c_n > 2·2^n. Both by induction.

**2. Contracting case.** Shift to remove the constant: w = s·c + t satisfies a recurrence without the root 1. Then
R_n is −D_n plus a multiple of w_n − 2w_{n+1} + w_{n+2}, which is about (θ−1)² w_n, strictly inside the window.
D_n satisfies its own linear recurrence (second compound). A suitable m-step form D_{n+m} = Σ c_j D_{n+j}, with
w_{n+1}/w_n ≥ ρ and Σ|c_j| ρ^{j−m} < 1, gives |D_n| ≤ K w_n by strong induction from finitely many base cases.

| entry | w | recurrence of w | m-step form of D | K |
|---|---|---|---|---|
| A020736 L(5,8) | a − 1 | 2,−1,1 | D₄ = D₀ − D₁ − D₂ | 1/4 |
| A019489 T(3,7) | 2a + 1 | 2,0,1 | D₃ = D₀ − 2D₁ | 1/4 |
| A019494 T(4,10) | 3a + 1 | 2,0,2 | D₇ = 64D₀ − 48D₁ − 32D₂ | 1 |
| A020745 T(3,5) | a + 1 | 1,0,1 | D₃ = D₀ − D₁ | 1/5 |
| A018923 T(16,32) | 4a + 1 | 1,1,1,1,1 | D₁₁ = D₀−2D₁+D₂−D₃+2D₄−7D₅+9D₆−D₈−D₉ | 1/2 |

A020749 T(5,8) is A020745 with the first term dropped.

**3. A022039 T(8,65).** No root 1, so R_n/a_n → 0 and the sign matters: strict rounding needs R_n > 0.
R satisfies an order-21 recurrence. By induction 6R_n ≤ R_{n+1} ≤ 8R_n for n ≥ 12 (22 base cases), so R_n > 0; and
a_{n+1} ≥ 8a_n keeps R_n ≤ a_n.

**4. A020750 T(5,9), the Salem case.** w = a + 1 has characteristic polynomial x⁴ − x³ − x² − x + 1, with roots
θ ≈ 1.722, 1/θ and two on the unit circle. The error never decays, so section 2 cannot apply. Put s = (1+√13)/2 (s² = s+3).
Then w = A + e, with A_{n+2} = sA_{n+1} − A_n and e_{n+2} = (1−s)e_{n+1} − e_n, and

  e_{n+1}² − (1−s)e_n e_{n+1} + e_n² = (10s − 23)/13 ≈ 0.002135 for all n.

On this ellipse |1.9656 e_n − 4.7470 e_{n+1}| ≤ 0.38. For n ≥ 6, A_{n+1}/A_n ∈ [1.7219, 1.7222], so
R_n/A_n = (θ−1)² ± 0.38 + small, about 0.14 to 0.90, inside (0,1). Cases n < 6 are direct.
