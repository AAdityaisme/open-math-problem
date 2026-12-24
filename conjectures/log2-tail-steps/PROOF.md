# A247983 / A083706: where the steps vanish

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

w(k) = log 2 − Σ_{h=1..k} 1/(h 2^h); a(n) = least k ≥ 1 with w(k) < 2^(−n).

**Tail bounds.** 1/((k+2)2^k) < w(k) < 1/((k+1)2^k) for k ≥ 0. Both differences tend to 0 and are strictly
decreasing in k: after substituting w(k+1) = w(k) − 1/((k+1)2^(k+1)), the drops are 2/((k+1)(k+2)(k+3)2^(k+1)) and
1/((k+1)(k+2)2^(k+1)). So both are positive.

**Integer criterion.** w(k) < 2^(−n) ⇔ 2^n ≤ (k+1)2^k. (⇐) upper bound. (⇒) If 2^n > (k+1)2^k then n > k and
2^(n−k) ≥ k+2, so the lower bound gives w(k) > 2^(−n).

So a(n) = least k ≥ 1 with 2^n ≤ (k+1)2^k.

**Repeats ⇒ A083706.** Let a(n+1) = a(n) = k. Then 2^(n+1) ≤ (k+1)2^k. Minimality at n gives k·2^(k−1) < 2^n (for
k ≥ 2), so 2^(n+1−k) > k, so 2^(n+1−k) ≥ k+1. Hence 2^(n+1) = (k+1)2^k, k+1 = 2^m, n = k + m − 1 = 2^m + m − 2.
With j = m − 1 ≥ 0 this is n = 2^(j+1) + j − 1. For k = 1, 2^(n+1) ≤ 4 gives n = 1 (j = 0).

**A083706 ⇒ repeats.** For n = 2^(j+1) + j − 1 put k = 2^(j+1) − 1. Then 2^n = (k+1)2^(k−1) and 2^(n+1) = (k+1)2^k, both
in (k2^(k−1), (k+1)2^k], so a(n) = a(n+1) = k. (j = 0: a(1) = a(2) = 1.) ∎

Lean: `Log2TailSteps.lean`, `kimberling_A247983`.
