# Independent referee report

**ACCEPT all 13 Lean statements. FIX the categorical claim of 12 new results.**
I checked the live OEIS /internal pages because the oeis/ directory was absent here.
Every numerator and denominator agrees factor by factor with Barker, including signs.
All offsets are 1. Each gf sets coefficient zero to 0 and uses a(n) at degree n ≥ 1.
Each denominator has constant term ±1, so the inverse in ℚ[[x]] is legitimate.

Write C and L for constant and linear coefficients modulo x²−x−c.
The replacement preserves this residue and terminates below degree two, uniquely determining it.
Write P(d,k) = ((x+d)^k + (x−d)^k)/2 and T(i,j) = 1+x^i+x^j.

| OEIS | Verdict | Polynomial and coefficient checked against the entry |
|---|---|---|
| [A192232](https://oeis.org/A192232) | ACCEPT | C, c=1, Fibonacci F₀=0, F₁=1, Fₙ₊₂=xFₙ₊₁+Fₙ. Prior confirmation below. |
| [A192235](https://oeis.org/A192235) | ACCEPT | C, c=1, Mathlib Chebyshev Uₙ, matching the second-kind program starting at 1. |
| [A192352](https://oeis.org/A192352) | ACCEPT | C, c=1, P(1,n−1). Examples explicitly begin at p(0,x). |
| [A192353](https://oeis.org/A192353) | ACCEPT | C, c=1, P(2,n−1). Mathematica takes part n of a table beginning at 0. |
| [A192354](https://oeis.org/A192354) | ACCEPT | L, c=1, P(2,n−1). Same table, coefficient 1 as directed by A192353. |
| [A192355](https://oeis.org/A192355) | ACCEPT | C, c=2, P(2,n−1). Same table convention. Greubel already derives the closed form. |
| [A192465](https://oeis.org/A192465) | ACCEPT | C, c=2, T(n,2n). |
| [A192468](https://oeis.org/A192468) | ACCEPT | C, c=3, T(n,2n). |
| [A192469](https://oeis.org/A192469) | ACCEPT | L, c=3, T(n,2n). |
| [A192471](https://oeis.org/A192471) | ACCEPT | C, c=1, T(n,2n+1). |
| [A192472](https://oeis.org/A192472) | ACCEPT | C, c=1, T(n,2n+2). |
| [A192474](https://oeis.org/A192474) | ACCEPT | C, c=1, T(n+1,2n), retaining both equal powers at n=1. |
| [A192475](https://oeis.org/A192475) | ACCEPT | L, c=1, T(n+1,2n). Prior equivalent identity below. |

For A192352–55 the names index the polynomials. The examples and programs resolve the shift.
All four two_mul_p lemmas prove the exact polynomial identity before reduction.
No a(n) is defined from a b-file or scalar recurrence. The pair computations are proved equivalent.
Source scan found no sorry, admit, native_decide, axiom declarations, unsafe, implemented_by, extern or opaque.
The b-file checks use decide +kernel independently of gf. No build or axiom-output verification here.

## Priority

Greathouse explicitly confirmed Barker's A192232 formula in January 2013 without showing a proof.
Greubel's 2019 A192235 recurrence program supplies no derivation from the polynomial.
Najafi's 2014 A192475 identity follows immediately by applying A192232's monomial rule twice.
In fact that rule gives both components for all four c=1 trinomials by addition.
Greubel's A192355 derivation uses polynomial index n−1 in sequence coordinates.
I found no additional explicit OEIS derivation of Barker's rational functions.
GitHub code spot checks for A192232, A192353 and A192475 returned no hits in
lefttosolve2/open-math-agents or HorneSci/oeis-proofs. Case-insensitive git grep for all 13 IDs
in trureturing HEAD ffdae8735 (*.lean and *.md) found none.
Report 13 formalizations and one known earlier derivation. These checks cannot establish 12 first proofs.
