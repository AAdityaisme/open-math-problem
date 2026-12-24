# Proof: Bala's congruences for A193281 and A246689

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Fix an exponent m ≥ 2 and put r = m − 1. Let a(n) = n!·[xⁿ] F(x), where

  F(x) = 1/(1 − x^m)^(1 + 1/x + … + 1/x^r).

m = 2 is A193281 and m = 3 is A246689.

**Theorem.** Every a(n) is an integer, a(0) = a(1) = 1, and for n ≥ 2:

- if m ≥ 3, then a(n) ≡ 1 (mod n(n−1));
- if m = 2, then a(n) ≡ 1 + n·n(n−1)/2 (mod n(n−1)). So a(n) ≡ 1 (mod n(n−1)) for n even; for n odd, a(n) ≡ 1 (mod n(n−1)/2) and **not** mod n(n−1).

## Step 1: product formula

Write E = 1 + 1/x + … + 1/x^r. The binomial series with t = x^m gives, for 0 < |x| < 1,

  F(x) = Σ_j C(E+j−1, j)·x^{mj} = Σ_j (x^j/j!)·∏_{k=0}^{j−1} x^r(E+k).

Since x^r·E = 1 + x + … + x^r, each factor is x^r(E+k) = 1 + x + … + x^{r−1} + (k+1)x^r. Hence

  F(x) = Σ_j (x^j/j!)·P_j(x), with P_j = ∏_{k=1}^{j} (1 + x + … + x^{r−1} + k·x^r) ∈ ℤ[x].

(For m = 2, 3 these are the sums printed in the OEIS entries.) The P_j have nonnegative coefficients, so for
|x| < 1 the double series converges absolutely: its sum of absolute values is Σ_j (|x|^j/j!)·P_j(|x|) = F(|x|).
Collecting powers of x,

  a(n) = Σ_{j=0}^{n} (n!/j!)·[x^{n−j}] P_j.  (∗)

In particular a(n) is an integer.

## Step 2: reduce mod n(n−1)

Let n ≥ 2. For j ≤ n−2, n!/j! = n(n−1)⋯(j+1) is a multiple of n(n−1), so only j = n and j = n−1 survive:

  a(n) ≡ P_n(0) + n·[x¹]P_{n−1} = 1 + n·[x¹]P_{n−1} (mod n(n−1)).

- **m ≥ 3** (r ≥ 2): every factor is 1 + x + O(x²), so [x¹]P_{n−1} = n−1 and the second term is n(n−1) ≡ 0.
- **m = 2** (r = 1): the factors are 1 + kx, so [x¹]P_{n−1} = 1 + 2 + … + (n−1) = n(n−1)/2, and the second term is
  n·n(n−1)/2. For n even this is (n/2)·n(n−1) ≡ 0. For n odd it is a multiple of n(n−1)/2, and an odd multiple, so it
  is not a multiple of n(n−1). ∎

So the odd/even split in A193281 comes from one coefficient: the factor 1 + kx has a k in degree 1, and for m ≥ 3 the k
sits in degree m − 1 ≥ 2, where it no longer matters.
