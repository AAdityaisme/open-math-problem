# A306480: the convergent formula is false

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Notation: `S(r,k) = sum_{j=r}^{k-1} 1/j`; `P(k,r) = (r/k) S(r,k)` for r >= 1, `P(k,0) = 1/k`;
`A054404(k)` = the r < k maximizing P(k,r) (largest r on a tie; the only tie is k = 2);
`F(k) = floor(k/e - 1/(2e) + 1/2) = floor((2k-1)/(2e) + 1/2)`.
k is a term iff `A054404(k) != F(k)`.

## 1. Counterexample (this part is in Lean)

Take **k0 = 69225339976850, r0 = 25466579385587**. Then 2k0-1 = 138450679953699 and 2r0-1 = 50933158771173.

- **F(k0) = r0.** This says (2r0-1) e <= 2k0-1 < (2r0+1) e, which holds by partial sums of e = sum 1/i!.
- **S(r0,k0) < 1.** With g(x) = ln x + 1/(24x^2) - 1/(100x^4), the atanh series gives
  1/j <= g(j+1/2) - g(j-1/2) for j >= 2. Telescoping, S <= g(k0-1/2) - g(r0-1/2), and
  ln(R) <= R/e with R = (2k0-1)/(2r0-1). The result is below 1 (S - 1 = -1.1366e-31).
- **So r0 is not optimal:** for r >= 2, P(k,r) - P(k,r-1) = (S(r,k) - 1)/k, hence P(k0,r0) < P(k0,r0-1).
  Therefore A054404(k0) != F(k0), and k0 is a term.
- **2k0-1 is not the denominator of a convergent of 1/e.** A convergent c = p/d satisfies |1/e - c| <= 1/d^2.
  With d = 2k0-1 this forces p = 2r0-1, but gcd(2r0-1, 2k0-1) = 3, so p/d is not in lowest terms.

So k0 is a term that is not (d+1)/2 for any convergent denominator d. No choice of indices repairs the formula.

## 2. Why it fails

(2r0-1)/(2k0-1) = 3p/(3d), where p/d is the convergent [a_0;...;a_32] of 1/e, d = 46150226651233.
The condition for a term depends on the odd pair (2r-1, 2k-1), which need not be coprime. Once a partial
quotient is large enough, 3 times a good convergent pair is still good enough. The listed terms are the pairs with
multiplier 1. In `exc_check.log`, multiplier 3 works at zero-based index 6n+2 for every n from 5 to 12.

## 3. The terms are exactly floor(e r) for r in A277603 (paper only, not in Lean)

r is an exceptional Bobo number (A277603) iff sum_{j=r}^{m} 1/j first exceeds 1 at m = floor(er), and frac(er) < (e-1)/2.

Claim: for r >= 2, k is a term with F(k) = r iff r is in A277603 and k = floor(er).

Let v = 2r-1. Convexity and the atanh series give
`ln((2k-1)/v) - 2/(9v^2) < S(r,k) < ln((2k-1)/v)`   (*).
S(.,k) is decreasing, so A054404(k) is the largest r with S(r,k) > 1. By the right side of (*) it is <= F(k).
So k is a term iff S(F(k),k) < 1. (For k <= 4, both sides agree by inspection and k is not a term.)

- (<=) Let k = floor(er). Then S(r,k) < 1, and frac(er) < (e-1)/2 is the same as v e < 2k-1, so r <= F(k).
  Also er >= k gives (2r+1)e > 2k-1, so r = F(k). Hence S(F(k),k) < 1.
- (=>) Let r = F(k), S(r,k) < 1. Then v e < 2k-1, i.e. er - k < (e-1)/2 < 1.
  The left side of (*) gives 2k-1 < v e exp(2/(9v^2)) < ve + 0.76/v, so er - k > (e-1)/2 - 0.38/v > 0.
  So floor(er) = k and frac(er) < (e-1)/2. Finally 2k+1 > ve + 2 gives
  S(r,k+1) > 1 + 2/(ev+2) - 2/(9v^2) > 1. So r is in A277603.

A277603 already lists 25466579385587 = r0, so the counterexample can be read off from that entry.
