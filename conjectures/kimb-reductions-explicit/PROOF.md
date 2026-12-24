# Paper proof: 13 of Kimberling's reductions by x² → x + c (2026-12-22)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

One argument covers all 13 entries. Lean version: `KimbReductionsExplicit.lean` in this folder.

## Setup

**Reduction is a ring map.** A192232 (Comments) defines the reduction of p by x² → x + c as the
polynomial of degree < 2 left after repeatedly replacing x² by x + c. Each replacement changes p by a
multiple of q = x² − x − c, and q is monic, so the result is the remainder p mod q. Write it as
u₀ + u₁x. Then (u₀, u₁) is the image of p under the ring map

  ℤ[x] → R_c = ℤ[r]/(r² − r − c),  x ↦ r,

read in the ℤ-basis {1, r}. Multiplication by r sends (u₀, u₁) to (c·u₁, u₀ + u₁), so it has matrix
L_c = [[0, c], [1, 1]], with characteristic polynomial t² − t − c.

**State matrices.** For each entry, the value a(n) is a fixed linear functional of a state vector sₙ ∈ ℤᵏ
with sₙ₊₁ = M sₙ:

| Entry | c | p(n,x) | a(n) | state sₙ | M |
|---|---|---|---|---|---|
| A192232 | 1 | Fibonacci F(n) | const of F(n) | (F(n+1)(r), F(n)(r)) ∈ R² | [[L, I],[I, 0]] |
| A192235 | 1 | Chebyshev U(n) | const of U(n) | (U(n+1)(r), U(n)(r)) | [[2L, −I],[I, 0]] |
| A192352 | 1 | ½((x+1)ⁿ+(x−1)ⁿ) | const of p(n−1) | ((r+1)ⁿ, (r−1)ⁿ) | diag(L+I, L−I) |
| A192353 | 1 | ½((x+2)ⁿ+(x−2)ⁿ) | const of p(n−1) | ((r+2)ⁿ, (r−2)ⁿ) | diag(L+2I, L−2I) |
| A192354 | 1 | same | x-coeff of p(n−1) | same | same |
| A192355 | 2 | same | const of p(n−1) | same, c = 2 | diag(L+2I, L−2I) |
| A192465 | 2 | 1+xⁿ+x²ⁿ | const | (1, rⁿ, r²ⁿ) | diag(1, L, L²) |
| A192468 | 3 | 1+xⁿ+x²ⁿ | const | same, c = 3 | same |
| A192469 | 3 | 1+xⁿ+x²ⁿ | x-coeff | same | same |
| A192471 | 1 | 1+xⁿ+x²ⁿ⁺¹ | const | same, c = 1 | same |
| A192472 | 1 | 1+xⁿ+x²ⁿ⁺² | const | same | same |
| A192474 | 1 | 1+xⁿ⁺¹+x²ⁿ | const | same | same |
| A192475 | 1 | 1+xⁿ⁺¹+x²ⁿ | x-coeff | same | same |

(For the half-sums, p(n,r) = ½((r+k)ⁿ + (r−k)ⁿ). This is ℤ-linear in the state, because 2p(n,x) has even
coefficients.)

## The argument

Let D(x) be the entry's claimed denominator and D*(t) = t^deg D · D(1/t) its reversal. `charpoly.py`
computes the characteristic polynomial χ(t) of M. In every case χ = ±D*, except in three cases where
χ = (t − 1)·D*. Those three are A192465, A192469 and A192475.

* **χ = ±D\*** (10 entries). By Cayley–Hamilton, D*(M) = 0. So Σⱼ dⱼ a(m − j) = 0 for every m ≥ deg D + 1
  for which all the indices are ≥ 1. Here D(x) = Σⱼ dⱼ xʲ. For A192355, χ has the factor t (eigenvalue
  0 of L₂ − 2I, since r = 2 is a root of r² − r − 2). The reversal then has degree 3. The relation holds
  for m ≥ 4, since M·(ker M) = 0.
* **χ = (t−1)·D\*** (A192465, A192469, A192475). In A192469 and A192475, a(n) is an x-coefficient. The constant
  1 in p contributes nothing to it, so the functional kills the 1-block of M, and D*(M) annihilates the other
  blocks. In A192465 (c = 2), eigenvalue 1 occurs in the 1-block and in L₂² (eigenvalues 4 and 1). M is
  diagonalizable (its blocks are, since the eigenvalues 2 and −1 of L₂ are distinct), so the minimal
  polynomial has the simple factor t − 1, and D* = (t−1)(t+1)(t−2)(t−4) annihilates M.

So in all 13 cases A(x) = Σ_{n≥1} a(n)xⁿ satisfies: D(x)A(x) is a polynomial of degree ≤ 5. Its
coefficients of x⁰..x⁵ are computed from a(1..5) and agree with the claimed numerator N(x). Every claimed
N has degree ≤ 5, and every coefficient of x^m with m ≥ 6 vanishes by the recurrence. Hence D·A = N, and
since D(0) = ±1, A = N/D, which is the claimed g.f. ∎

The Lean file proves exactly this. For each m it unfolds a(m−j) back to the state at a common index and
checks Σ dⱼ a(m−j) = 0 as a polynomial identity in that state's entries (`ring`). It checks the coefficients
m ≤ 5 by evaluation.

## Remarks

* A192355: G. C. Greubel (entry comment, Oct 2018) derived the closed form
  a(n) = (4ⁿ⁻¹ + 2(−3)ⁿ⁻¹ + 2)/6 for n ≥ 2. The empirical g.f. follows from it by summing three geometric
  series. That is a derivation already on record, so we count this entry as settled before us.
* A192475: Carl Najafi (May 2014) states a(n) = F(2n) + F(n+1) without proof. It follows at once from
  x^m ↦ F(m)x + F(m−1) (A192232 intro). The g.f. was still marked Empirical.
* None of the other 11 has a proof or a closed form on its page.
