# A248359: a(n+1) − a(n) ∈ {4, 5}

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

a(n) = least k ≥ 1 with cos(π/k) + 1/(kn) > 1. Put h(k) = 1/(k(1 − cos(π/k))) and A = 2/π² (0.2026 < A < 0.2027).
Then the condition is exactly n < h(k).

**Bounds.** For k ≥ 1, 1 − cos x < x²/2 gives h(k) > Ak. For k ≥ 4, 1 − cos x ≥ (x²/2)(1 − 5x²/48) with
x = π/k ≤ 0.7854 gives h(k) ≤ Ak + 0.23/k. Also h(k) ≤ 1 for k ≤ 4, so a(n) ≥ 5 for all n ≥ 1.

**Step ≥ 4.** Suppose a(n+1) ≤ a(n) + 3. Write a(n+1) = i + 4, i ≥ 1. Then i < a(n), so h(i) ≤ n and Ai < n. But
n + 1 < h(i+4) ≤ Ai + 4A + 0.23/5 < n + 0.8108 + 0.046 < n + 1. Contradiction.

**Step ≤ 5.** Suppose a(n+1) > k + 5 with k = a(n). Then h(k+5) ≤ n + 1, so Ak + 5A < n + 1, so Ak < n − 0.013.
Also n < h(k) ≤ Ak + 0.23/k, so 0.23/k > 0.013 and k < 18. If k ≥ 5n, then Ak ≥ 1.013n > n, a contradiction. If
k ≤ 5n − 1, then n ≥ (k+1)/5, and n < Ak + 0.23/k gives 0.2 < 0.0027k + 0.0575, so k > 52, a contradiction. ∎

Hence a(n+1) − a(n) is 4 or 5 for every n ≥ 1. Lean: `CosLeastK.lean`, `kimberling_A248359`.
