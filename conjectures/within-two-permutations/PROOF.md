# Proof: permutations with each term within 2 of an earlier one

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Fix a window `k ≥ 1` (Myerson's comment is `k = 2`). Use the values `0, ..., n` instead of
`1, ..., n+1`; shifting changes nothing. Let `N(n)` be the number of orders of `0, ..., n` in which each
term after the first is within `k` of some earlier term.

**Claim.** `Σ N(n) xⁿ/n! = exp(2(x + x²/2 + ... + xᵏ/k))`. For `k = 2` this is `exp(2x + x²)`, so
`N(0) = 1`, `N(1) = 2`, `N(n) = 2(N(n-1) + (n-1)N(n-2))`, which is A000898.

## 1. Holes are always reachable

Let `S` be the set of values placed so far, `lo = min S`, `hi = max S`. Then every unplaced value strictly
between `lo` and `hi` is within `k` of a member of `S`. True for one value. If the next value `x` is below
`lo`, then `lo - x ≤ k` (the values of `S` near `x` are all at least `lo`), so everything between `x` and `lo`
is within `k` of `x`. The same holds above `hi`, and placing a hole changes neither end.

So the possible next values are exactly: the values `lo-k, ..., lo-1` that are `≥ 0`; every hole; the
values `hi+1, ..., hi+k` that are `≤ n`.

## 2. Counting completions

Define `e(0) = 1` and `r·e(r) = Σ e(x)` over `max(0, r-k) ≤ x < r`. Suppose `t` values are still
unplaced. The number of ways to finish is

    F(S) = t! · e(lo) · e(n - hi).

Induction on `t`. For `t = 0`, `lo = 0` and `hi = n`, so both sides are 1. For `t ≥ 1` let `h` be the number of
holes, so `t = lo + h + (n - hi)`. By step 1 and the induction hypothesis,

    F(S) = (t-1)! · [ Σ_x e(x)·e(n-hi)  +  h·e(lo)·e(n-hi)  +  e(lo)·Σ_y e(y) ]
         = (t-1)! · [ lo + h + (n-hi) ] · e(lo)·e(n-hi)  =  t!·e(lo)·e(n-hi),

where `x` runs over the new minimum and `y = n - (new maximum)`; each sum collapses by the definition of `e`.

## 3. Generating function

Summing over the first value `x` gives `N(n) = n!·Σ_x e(x)·e(n-x)`, so `Σ N(n)xⁿ/n! = E(x)²` with
`E = Σ e(r)xʳ`. The definition of `e` says `E' = (1 + x + ... + x^{k-1})·E` and `E(0) = 1`, so
`E = exp(x + x²/2 + ... + xᵏ/k)`. Comparing coefficients in `(E²)' = 2(1 + ... + x^{k-1})E²`:

    N(n+1) = 2·Σ_{j<k, j≤n} n(n-1)···(n-j+1)·N(n-j).

For `k = 2`: `N(n+1) = 2(N(n) + n·N(n-1))`. ∎

Reading: `r!·e(r)` counts orders that start at an endpoint, and equals the number of permutations of `r` with all
cycles of length at most `k` (involutions for `k = 2`). For `k = 3`, `N` is A324591.
