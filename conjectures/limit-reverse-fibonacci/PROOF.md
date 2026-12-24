# Limit-reversing the Fibonacci word: proofs

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23. Everything here is checked in `LimitReverseFibonacci.lean`; Lean names are in brackets.

**Setup.** `φ = (1+√5)/2`, `w = φ − 1 = 1/φ`, so `w² = 1 − w`. `F_1 = F_2 = 1`. `A(n) = ⌊nφ⌋`, `f(n) = nφ − A(n)`.
The word is `s(n) = A(n+2) − A(n+1)` (A014675, offset 0). The start block is `(s(m₀−k), …, s(m₀))`, with `k ≤ m₀`.
`m(0) = m₀`, and `m(n+1)` is the least `i > m(n)` at which the block of length `k+n+1` ending at `m(n)` ends again.
`L` is the limit-reverse: `L(j) = s(m(n) − j)` for `j ≤ k+n`.

**Two facts used throughout.**

1. `F_r φ = F_{r+1} − (−w)^r`. [`fib_mul_phi`]
2. *Gap lemma.* Let `0 < t < F_{q+2}` and `p` be an integer. Write `(t, p) = a(F_{q+1}, F_{q+2}) + b(F_q, F_{q+1})`.
   The size of `t` forces `a ≥ 1, b ≤ 0` or `a ≤ 0, b ≥ 1`, and the two terms of `tφ − p` then have the same sign.
   So for odd `q`, `tφ − p ≥ w^q` or `≤ −w^{q+1}`; for even `q`, `≥ w^{q+1}` or `≤ −w^q`. [`gap_odd`, `gap_even`]

A block ending at `m` recurs `t` later iff one integer `p` gives `A(n+t) = A(n) + p` for all `n` in the window
`m+1−K ≤ n ≤ m+2`. Equivalently `0 ≤ f(n) + (tφ − p) < 1` on the window. [`match_iff`, `A_shift`]

## Theorem A: every gap is a Fibonacci number (any start block)

Suppose the first return time `t` is not Fibonacci, so `F_{q+1} < t < F_{q+2}` with `q ≥ 1`. The shifts `F_{q+1}` and `F_q`
both fail. They move `f` by `−(−w)^{q+1}` and `−(−w)^q`, which have opposite signs. So some window point is within
`w^{q+1}` of one end of `[0,1)`, and another is within `w^q` of the other end. The shift by `t` keeps both points inside, so
`tφ − p` lies strictly between the two bounds that the gap lemma says it cannot lie between. Contradiction. ∎ [`return_fib`]

A next occurrence always exists: the window has finitely many `f(n)`, all in `(0,1)`, and a shift by `F_r` with `w^r` small
keeps them there. So the index sequence and the limit-reverse exist and are unique. [`existsUnique_indexSeq`, `existsUnique_limitReverse`]

## Theorem B: `L(n) = ⌊φ(n+1) + c⌋ − ⌊φn + c⌋` (any start block)

Let `P(j) = L(0) + … + L(j−1)` and `a(j) = P(j) − jφ`. For large `n`, `a(j) = f(m(n)+2−j) − f(m(n)+2)`, so
`a(i) < a(j) + 1` for all `i, j`. Put `c = sup a`. Then `P(j) ≤ jφ + c ≤ P(j) + 1`. The formula holds unless
`jφ + c = P(j) + 1` for some `j = j₀`, which would make `a(j₀)` the minimum of `a`. This is the case where only the ceiling form
of the formula would work. It has to be excluded.

**Excluding it.** Assume `a(j₀) = min a`. Let `u_n = f(m(n) + 2 − j₀)`.

- For odd `r`, once the block is longer than `j₀ + F_r`, `u_n < w^r`. [`u_lt`]
- For even `q` and `j₀ + F_{q+1} ≤ k+n+1 < j₀ + F_{q+3}`, the first return is `F_{q+2}` if `u_n ≥ w^{q+2}` and `F_{q+3}`
  otherwise. Either way `u_{n+1} = u_n − w^{q+2}` modulo `w^{q+1}`. [`u_step`]
- That range has `F_{q+2}` steps. Summing, the values `U_i` of `u` at the starts of successive ranges satisfy
  `U_{i+1} = U_i + w^{r}·w^{r+1}` modulo `w^{r}`, with `r = q₀ + 2i + 1` and `0 < U_i < w^r`. [`u_phase`]

Rescale: `y_i = √5·U_i φ^r + φ² w^{r+1}`. Then `0 < y_i < 6` and `y_{i+1} = φ²(y_i − √5 ε_i)` with `ε_i ∈ {0, 1}`.
Each `y_i` is in `ℤ[φ]`. Conjugation turns the factor `φ²` into `w² < 1`, so the conjugates stay below some constant `M`.
A nonzero element of `ℤ[φ]` has norm at least 1 in absolute value, so `y_i ≥ 1/M` for all `i`.

- If `ε_i = 1`, then `y_{i+1} < 8w^{r+1}`, which is below `1/M` for large `i`. So `ε_i = 0` from some point on.
- Then `y_{i+1} = φ² y_i > 2y_i` forever, which breaks `y_i < 6`. Contradiction. ∎ [`no_orbit`, `no_touch`, `limitReverse_sturmian`]

## Theorem C (Mathar): start block `(s(2), s(3))` gives `L(n) = s(n+2)`

Claim: `m(F_q − 5) + 5 = F_{2q−4}` for `q ≥ 5`. [`index_at_fib`]

For `q = 5` this is `3 + 5 = 8`. While `F_{s+1} ≤ n+5 < F_{s+2}`, the shifts of `m(n)+5` that keep the block are exactly those that keep
the offset `e = (m(n)+5)φ − p` in an explicit window of length `w^{s−1}`: `[−w^s, w^{s+1})` for even `s`, `[−w^{s+1}, w^s)` for odd `s`
[`win_iff`, `ok_iff_win`]. Each step changes `e` by `−(−w)^s` modulo `w^{s−1}` [`win_step`]. With `s = q−1` there are `F_{q−1}` steps, and
they take `e = −w^{2q−4}` to `e = −w^{2q−2}`. Since `φ` is irrational, that offset identifies `m + 5 = F_{2q−2}`.

So `L(n)` is read backwards from position `F_{2N} − 5`. For `0 < i ≤ 2N`, the gap lemma gives `A(F_{2N} − i) = F_{2N+1} − 1 − A(i)`.
Hence `L(n) = A(n+4) − A(n+3) = s(n+2)`. ∎ [`limitReverse_two_three`]
