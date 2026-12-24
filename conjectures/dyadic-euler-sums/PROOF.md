# Proof: dyadic block sums equal e.g.f. coefficients (MO 448144)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Fix integers m, k. Let A = exp(x + m∬A^k), with zero integration constants. A exists, is unique, and A(0) = 1.
Let b be the recursion of the question with b(0) = 1, and s(n) = Σ_{j<2^n} b(j).
**Claim:** s(n) = (n+1)! [x^(n+1)] A for every n ≥ 0.

## 1. Combinatorial half: only the binary weight matters

Let W_n(t) = Σ_{j<2^n} b(j) t^{wt(j)}. For j < 2^n the index 2^n + j has ℓ = n, f = j and weight wt(j)+1. Its top bit
contributes 0 to the sum in the recursion, so

  b(2^n+j) = m(n+1−2wt(j)) b(j) + k Σ_{i<n, bit i of j is 0} b(j+2^i).

Multiply by t^{wt(j)+1} and sum over j < 2^n. In the double sum, substitute j' = j + 2^i, which has weight wt(j)+1.
Each j' < 2^n arises once for each of its 1-bits, that is wt(j') times. The double sum is therefore
k Σ_{j'} wt(j') b(j') t^{wt(j')}. Hence

  W_{n+1}(t) = Σ_{j<2^n} b(j) t^{wt j} [1 + k·wt(j) + m(n+1−2wt(j)) t],  W_0 = 1.   (1)

Writing W_n = Σ_i P(n,i) t^i, this is P(n+1,i) = (1+ki)P(n,i) + m(n+1−2(i−1))P(n,i−1).
That is exactly Kurkov's triangle T₁ of MO 475505, with P(n,i) = T₁(n+1,i+1).

## 2. Analytic half: differentiation acts by the same rule

Put Y = A^k, u = A'/A = 1 + m∫Y and t = Y/u². Then A' = Au, u' = mY = m u² t and Y' = kYu, so t' = u(kt − 2mt²).
Therefore

  (A u^{n+1} t^w)' = A u^{n+2} t^w [1 + kw + m(n+1−2w) t].   (2)

By (1), (2) and induction (base A' = Au), the (n+1)-th derivative of A is A u^{n+1} W_n(t).

## 3. Conclusion

At x = 0: A = u = Y = 1, so t = 1. The (n+1)-th derivative at 0 is then W_n(1) = s(n). ∎

Uniqueness of A follows because s determines every coefficient. Existence is the usual fixed-point iteration: if two
inputs agree mod x^N, their images agree mod x^(N+1).
