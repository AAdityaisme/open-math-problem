# Kimberling reductions of three polynomial families: proof of four Barker g.f. conjectures

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Lean: `KimbReductionsIndirect.lean` (copy of `/Users/aadi/code/conjectures-lean/Conj/KimbReductionsIndirect.lean`).

## Setting
"Reduction of p by x^2 -> x+c" (A192232) replaces x^2 by x+c until the degree is below 2. Each step subtracts a
multiple of x^2-x-c, so the result is the remainder of p modulo the monic x^2-x-c. Hence p ↦ red(p) is the ring
map Z[x] → Z[r]/(r^2-r-c), and the pair (constant term, coefficient of x) of red(p) is the image of p.
For c = 1, Z[r]/(r^2-r-1) embeds in R×R by r ↦ (φ, ψ); a pair u = u0 + u1 r is determined by u(φ), u(ψ) and
u0 = (φ·u(ψ) − ψ·u(φ))/(φ−ψ), u1 = (u(φ) − u(ψ))/(φ−ψ).

## The three families and their recurrences
1. **A157751** (for A192313, A192337): F(0)=1, F(n+1) = (x+1)F(n,x) + F(n,−x). With G(n) = F(n,−x):
   F(n+1) = (x+1)F(n) + G(n), G(n+1) = (1−x)G(n) + F(n). Eliminating G:
   F(n+2) = (x+1)F(n+1) + (1−x)(F(n+1) − (x+1)F(n)) + F(n) = 2F(n+1) + x^2 F(n).  (Lean `F_add_two`)
2. **A162516** (for A192345): P(n) = ((x+d)^n + (x−d)^n)/2, d^2 = x+4. Both x±d are roots of
   t^2 − 2xt + (x^2 − d^2) = t^2 − 2xt + (x^2 − x − 4), so P(n+2) = 2x P(n+1) − (x^2−x−4) P(n), P(0)=1, P(1)=x.
   (Lean defines P by this recurrence and proves `P_binet`: 2·P(n)(x) = (x+d)^n + (x−d)^n in every commutative
   ring with d^2 = x+4; in Z[x][d]/(d^2−x−4), where 2 is a non-zero-divisor, this pins P down.)
3. **A162517** (for A192374): Q(n) = ((x+d)^n − (x−d)^n)/(2d): same recurrence, Q(0)=0, Q(1)=1 (`Q_binet`).

## Theorem
With a(n) for n ≥ 1 as in each entry (offsets checked against the Mathematica `Part[t, n]` indexing):
* A192313 a(n) = red₁(F(n−1))₀: Σ a(n)xⁿ = x(x+1)(x²−3x+1)/(x⁴+6x³+x²−4x+1)
* A192337 a(n) = red₁(F(n−1))₁: Σ a(n)xⁿ = −x²(x²+x−1)/(x⁴+6x³+x²−4x+1)
* A192345 a(n) = red₁(P(n−1))₁: Σ a(n)xⁿ = x²(3x²+1)/(9x⁴+6x³−10x²−2x+1)
* A192374 a(n) = red₁(Q(n))₁:   Σ a(n)xⁿ = 2x²/(9x⁴+6x³−10x²−2x+1)

## Proof
Apply the ring map to the recurrences (r² = r+1).
* F: s(n+2) = 2 s(n+1) + r² s(n). Evaluating at r = φ and r = ψ gives two scalar sequences with characteristic
  polynomials t²−2t−φ² and t²−2t−ψ². Their product is (t²−2t)² − (φ²+ψ²)(t²−2t) + (φψ)² =
  t⁴ − 4t³ + t² + 6t + 1 (φ²+ψ² = 3, φψ = −1). Both coordinates are fixed linear combinations of the two, so
  each satisfies a(n+4) = 4a(n+3) − a(n+2) − 6a(n+1) − a(n); the reversed polynomial is 1−4x+x²+6x³+x⁴.
* P, Q: s(n+2) = 2r s(n+1) − (r²−r−4) s(n) = 2r s(n+1) + 3 s(n). Product of t²−2φt−3 and t²−2ψt−3 is
  (t²−3)² − 2(φ+ψ)t(t²−3) + 4φψt² = t⁴ − 2t³ − 10t² + 6t + 9; reversed 1−2x−10x²+6x³+9x⁴.
So D(x)·A(x) has zero coefficient of xᵏ for every k ≥ 5 (the recurrence at n = k−4 ≥ 1, valid also across the
offset shift since it is the same sequence re-indexed), and its coefficients of x⁰..x⁴ are computed from
a(1..4): A192313 (1,2,5,13) → x−2x²−2x³+x⁴ = x(x+1)(x²−3x+1); A192337 (0,1,3,10) → x²−x³−x⁴;
A192345 (0,1,2,17) → x²+3x⁴; A192374 (0,2,4,28) → 2x². These are the claimed numerators. ∎

Lean does the same thing in one tactic per entry: the pair sequence `w` is computed by `mulc`, `Rep.coeff` identifies
it with the reduction, and `gf` checks D·A = N coefficientwise (cases 0..5 by evaluation, n+6 by unfolding `w`
twice and `ring`).
