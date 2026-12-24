# OEIS A192752: Mathar's 2014 generating function

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Status: proved (Lean-checked, 2026-12-09).** Not announced anywhere. Honest weight: this is a routine linear-recurrence fact (the kind Ekhad–Yang–Zeilberger call a "provable conjecture"), but nobody had written the proof down and the entry still calls it a conjecture.

## Statement

A192752 (Clark Kimberling, Jul 09 2011): "Constant term of the reduction by x^2->x+1 of the polynomial p(n,x)", with p(0,x)=1 and p(n,x)=x*p(n-1,x)+4n+3. The Formula section says, verbatim (https://oeis.org/A192752, fetched 2026-12-09):

> Conjecture: G.f.: ( 1+5*x-2*x^2 ) / ( (x-1)*(x^2+x-1) ). a(n) = A000071(n+3)+5*A000071(n+2) -2*A000071(n+1) and first differences in A022136. - _R. J. Mathar_, May 04 2014

## Lean statements (`A192752.lean`)

The sequence is defined from the entry: `p n : ℤ[X]` by the recursion, `a n = (p n %ₘ (X^2 - X - 1)).coeff 0`. "Reduction by x^2→x+1" (repeatedly replace x^2 by x+1, per A192232) ends at the unique remainder of degree < 2 modulo the monic x^2−x−1, which is what `%ₘ` computes. `decide` confirms `a` reproduces all 35 listed terms.

```lean
theorem gf_rat : PowerSeries.mk (fun n => (a n : ℚ)) =
    (1 + 5*X - 2*X^2) * ((X - 1) * (X^2 + X - 1))⁻¹
theorem gf : (1 - 2*X + X^3) * PowerSeries.mk a = 1 + 5*X - 2*X^2   -- over ℤ
theorem fib_form (n) : a n = A000071 (n+3) + 5*A000071 (n+2) - 2*A000071 (n+1)
theorem first_diff (n) : a (n+2) - a (n+1) = A022136 n
```

A000071(n) = Fibonacci(n) − 1; A022136 = Fibonacci-type sequence 5, 11, 16, …. "First differences in A022136" holds from a(2)−a(1)=5 on; a(1)−a(0)=6 is not in A022136, which is how Mathar's "in" should be read.

## Openness checks (2026-12-09)

- OEIS entry and history: still labeled "Conjecture", unchanged since revision #8 (Mathar, 2014-05-04).
- Web search "A192752 Kimberling Mathar conjecture generating function … proof": no proof; hits were Tong Niu's 2026 arXiv notes on other Mathar conjectures (A176677, A214615, A001711), none on A192752.
- Ekhad–Yang–Zeilberger, "Automated Proofs of Many Conjectured Recurrences in the OEIS made by R.J. Mathar" (arXiv 1707.04654): its output file `oMathar1maple12.txt` covers 37 sequences with algebraic g.f.s; A192752 is not among them.
