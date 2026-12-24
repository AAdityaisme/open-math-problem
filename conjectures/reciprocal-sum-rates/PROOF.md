# A248148: a(n+1) − a(n) ∈ {0, 1}

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

c(h) = 1/C(2h,h), r = 1/3 + 2π/√243, w(k) = r − Σ_{h=1..k} c(h), a(n) = least k with w(k) < 3^(−n).

**r is the sum from h = 1.** With J(h) = ∫₀¹ (x(1−x))^h dx, integrating the derivative of (2x−1)(x(1−x))^(h+1) gives
(4h+6)J(h+1) = (h+1)J(h), so c(h) = (2h+1)J(h). Sum under the integral (x(1−x) ≤ 1/4):
Σ_{h≥0} c(h) = ∫₀¹ (1+u)/(1−u)² dx, u = x(1−x). With q = 1−u, an antiderivative is
(2/3)(2x−1)/q + (1/3)(2/√3)arctan((2x−1)/√3), which gives 4/3 + 2π/(9√3) = 1 + r.

**Ratio.** c(h+1)/c(h) = (h+1)/(4h+2) < 1/3 for h ≥ 2. So c(k) − 2w(k) is strictly decreasing for k ≥ 2 and tends to
0, so 2w(k) < c(k) for k ≥ 2. For k ≥ 1, w(k) = w(k+1) + c(k+1) > 3w(k+1).

**Steps.** w(0) = r > 1/3, so a(n) ≥ 1 for n ≥ 1. w(a(n+1)) < 3^(−n−1) < 3^(−n) gives a(n) ≤ a(n+1).
w(a(n)+1) < w(a(n))/3 < 3^(−n−1) gives a(n+1) ≤ a(n) + 1. ∎

Lean: `CentralBinomRate.lean`, `kimberling_A248148`, `sum_eq_r`.

# A248178: follows from Ohtsuka–Nakamura (2008/09), so not counted

Their Theorem 1: ⌊(Σ_{k≥m} 1/F(k))^(−1)⌋ = F(m−2) for even m ≥ 2, F(m−2) − 1 for odd m ≥ 1. Let T(k) be the tail after
k (m = k+1). T(k) < 2^(−(n+1)) needs ⌊1/T(k)⌋ ≥ N = 2^(n+1), i.e. F(k−1) ≥ N, minus 1 for even k. The −1 matters only
when F(k−1) = N; the only power of 2 that is ≥ 4 and Fibonacci is 8 = F(6), where k = 7 is odd. (Their
Lemmas 1 and 2 are strict, 1/T(k) > F(k−1) for odd k and 1/T(k) > F(k−1) − 1 for even k, so 1/T(k) = N causes no trouble.) So a(n) = least
k with F(k−1) ≥ 2^(n+1). For F(j) ≥ 5: F(j+2) = 2F(j) + F(j−1) > 2F(j) and F(j) < 2F(j−1). So one step of n moves k by at
least 1 and at most 2. ∎ (Numerically: the formula matches all 100 b-file terms.)
