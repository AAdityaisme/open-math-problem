# Proof: Kimberling's a(n) + b(n) = 5n (A305847, A305848)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Write φ = r = (1+√5)/2, x = (5−√5)/2 = 3 − φ, y = 2 + φ, and note 2 − r = φ⁻². Let a, b be increasing, complementary
on the positive integers, a(1) = 1, a(n) + b(n) = 5n. Put d(n) = nx − a(n). Since x + y = 5, also b(n) − ny = d(n), so
both chains are about d. Set a(0) = b(0) = d(0) = 0.

**Theorem.**
1. φ⁻² ≤ d(n) < φ for all n ≥ 1, with equality on the left only at n = 1.
2. For n ≥ 2, d(n) ≥ 7 − 4φ = 0.5278…, attained at n = 4.
3. sup d(n) = φ, so the upper constant is best possible.

## Step 0: a(n) ≤ 2n
True for n = 1. Suppose a(n) ≤ 2n, so b(n) ≥ 3n and b(n+2) ≥ 3n + 2. If k terms of b lie below a(n+1), then
a(n+1) = n + 1 + k. If a(n+1) > 2n + 2 then k ≥ n + 2, and since b is increasing,
b(n+2) + (k − n − 2) ≤ b(k) < n + 1 + k. So b(n+2) < 2n + 3 ≤ 3n + 2, a contradiction.

## Step 1: one rule
Let k = a(n) − n, the number of terms of b below a(n). Then b(k) < a(n) < b(k+1). Write a(n) = b(k) + i, i ≥ 1.
As b(k+1) − b(k) = 5 − (a(k+1) − a(k)) ≤ 4, we get i ∈ {1, 2, 3}, and **i = 3 forces a(k+1) = a(k) + 1**.
Substituting b(k) = 5k − a(k) and n = a(n) − k, and using √5² = 5,

  **d(n) = φ⁻² (d(k) + i).**  (∗)

Also n = b(k) + i − k = 4k − a(k) + i ≥ 2k + i, so k < n, and k + 1 < n when i = 3. For k = 0, n = i ∈ {1, 2, 3}.

## Step 2: bounds, by strong induction on n
- k = 0: d(1) = φ⁻², d(2) = 0.763…, d(3) = 1.145…; all claims hold.
- Lower, k ≥ 1: d(k) ≥ φ⁻² and i ≥ 1 give d(n) ≥ φ⁻²(1 + φ⁻²) = 7 − 4φ > φ⁻².
- Upper, i ≤ 2: d(n) < φ⁻²(φ + 2) = 1.38… < φ.
- Upper, i = 3: a(k+1) = a(k) + 1 gives d(k) = d(k+1) − x + 1 < φ − x + 1 = 2φ − 2 (induction at k + 1 < n), so
  d(n) < φ⁻²(2φ + 1) = φ⁻²·φ³ = φ. ∎

The only delicate point is i = 3: the crude bound φ⁻²(φ + 3) = 1.76… is too weak, and the gap condition repairs it exactly.

## Step 3: sharpness
d(4) = 4x − 5 = 7 − 4φ. For the supremum, suppose a(m) = a(m−1) + 1 and let k = m − 1. Then b(m) = b(k) + 4, so
b(k)+1, b(k)+2, b(k)+3 are all terms of a. If a(m') = b(k) + 3, then a(m'−1) = a(m') − 1 and, by (∗),
φ − d(m') = φ⁻²(φ − d(m)). Start at m = 2 (a(2) = a(1) + 1) and iterate: φ − d → 0. ∎

## Existence and uniqueness
The greedy program on the OEIS entry gives a solution: by induction the gaps of a are 1 or 2, so those of b are 3 or 4, so no
two consecutive integers are both in b, so the next gap of a is again 1 or 2. Two solutions agreeing up to n agree at n + 1: if
a'(n+1) < a(n+1), then a'(n+1) = b(j) with j ≥ n + 1, but b(n+1) ≥ 3(n+1) > a(n+1). Both are in the Lean file.
