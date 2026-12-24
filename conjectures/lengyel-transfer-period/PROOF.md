# Proof: the horizontal period of L(b; x1, 0; x2, y2)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23. Every step below is checked in `LengyelTransferPeriod.lean`; lemma names are in brackets.

**Setting.** `b, x1, x2 ≥ 1`, `0 < c < 2b` (`c` is the paper's `y2`), `gcd(x1,x2) = gcd(b,c) = 1`.
Moves: `(0,-b)`, `(-x1,0)`, `(-x2,+c)`. Put `N = x1 + x2`, `M = max(x1,x2)`, and `D(z) = 0` if `z mod 2b < b`, else `1`.

**Theorem.** Outside the paper's exceptions, the eventual horizontal periods of the nim-values are exactly the
positive multiples of `T = 2bN / gcd(2b,c)`. So the least one is `T`.

## 1. Reduction to three symbols [`Sys`, `nim`, `per`, `enc_nim`, `nim_unique`]

Let `f(x,z)`, `z ∈ ℤ`, be the nim-value with 2 and 3 both written `2`. With `p = f(x-x1, z)` and
`q = f(x-x2, z+c)` (a missing option counts as `2`):

- `p = q = 2`: `f(x,z) = D(z)`;
- exactly one of them is `2`: `f(x,z) = 1 -` the other;
- `p = q ≠ 2`: `f(x,z) = 1 - p`;
- `p, q` are `0` and `1`: `f(x,z) = 2`.

By induction `f(x, z+b)` swaps 0 and 1 and keeps 2, so `f` has vertical period `2b`. The function that is `f` where
`f ≠ 2` and `2 + D(y)` where `f = 2` satisfies the mex rule of the game, and nim-values are unique. So `f` and
the nim-values have the same eventual horizontal periods [`enc_period`].

## 2. The diagonal step `(x,z) → (x+N, z-c)`

- **Persistence** [`persist`]. If `f(x,z) ≠ 2` and at least one of `f(x+x1, z)`, `f(x+x2, z-c)` is not `2`, then
  `f(x+N, z-c) = f(x,z)`.
- **2s come from 2s** [`mono`]. If `f(x+N, z-c) = 2` then `f(x,z) = 2`.
- **Strip** [`strip`]. Hence `f(x,z) = 2` forces `x mod N ≥ M`.

## 3. Eventual diagonal periodicity [`stable`, `chain_end`, `diag_ne`, `diag11`]

This is known from the paper (it gives their Second Main Theorem). It is re-proved here so the Lean file is self-contained.

By "2s come from 2s" and finiteness (`N` residues, `2b` rows), from some column on every 2 is followed by 2s along its whole diagonal.
Periodicity can then fail only at a *bad pair*: `f(x+x1, z) = f(x+x2, z-c) = 2`.

**Case `x1 ≠ x2`.** Let `w = |x1 - x2|`. The next link of a chain of bad pairs moves its 2 by `w` columns. By the strip
rule the residue mod `N` really grows by `w` each time, so the chain ends. At the last link, the cell
`(x+N, z-c)` and its diagonal translates have both options `2`, so they equal `D(z-c-nc)`. The next 2 on the diagonal has this cell as an
option, so its other option has the opposite value. That other option persists, because the chain has ended, so its value does
not depend on `n`. Then `D(z-c-nc)` is constant in `n`. This is false when `gcd(b,c) = 1` [`D_moves`].

**Case `x1 = x2 = 1`** (`c ≠ b`). Reflecting `z → b-1-z` turns `c` into `2b-c` [`refl`], so take `c < b` and `e = b - c`.
Induction on `n` gives a closed form for the even columns [`closed`]: for `0 ≤ Y < b`,

`f(2n, Y - nc) = min(n, ⌊Y/e⌋, ⌊(b-1-Y)/e⌋) mod 2`.

For `n ≥ b` the first term drops out, which is diagonal periodicity on even columns. Odd columns are a function of even ones.

## 4. The 2s survive [`alive1`–`alive5`]

**Claim.** Outside the exceptions, there are 2s in arbitrarily late columns. Suppose not: no 2 from column `X` on.

*Fact A.* Then late cells satisfy `f(x+x1, z) = 1 - f(x,z)` and `f(x+x2, z-c) = 1 - f(x,z)`. So `f` is unchanged by `(+w, +c)` if
`x1 > x2`, and by `(+w, -c)` if `x1 < x2` [`line1`, `line2`].

*Fact B.* A cell of the first block with an option-parent outside the strip persists for ever [`persist_all`]. So columns
`j < w` carry `D(z)`, and columns `m + j`, where `m = min(x1,x2)` and `j < w`, carry `1 - D(z+c)` or `1 - D(z)` [`pers_low`, `pers_mid1`, `pers_mid2`].

**4a. `x2 < x1 < 2x2`.** Comparing the two kinds of column through Fact A gives `D(z + kc) = 1 - D(z)`, so
`kc ≡ b (mod 2b)`, for every `k` with `j + kw = x1 + j'`, `0 ≤ j, j' < w`.
- If `w ≥ 2`, then `w ∤ x1` by coprimality, and `k = ⌊x1/w⌋` and `k + 1` both occur. Subtracting gives `2b | c`, false.
- If `w = 1`, then `x1 c ≡ b (mod 2b)`. For `b = 1` this makes `x1` odd: an exception. For `b ≥ 2, x2 = 2` it gives `b | 3`: the
  exception `(3;3,0;2,·)`. For `b ≥ 2, x2 ≥ 3`, column `x2 + 2` carries `1 - D(z)` wherever `D(z) = D(z+c)`, which forces
  `D(z-c) = D(z)` there. This fails at `z = 0` if `c < b` and at `z = b-1` if `c > b`.

**4b. `x1 < x2 < 2x1`.** Same argument with `(1-k)c ≡ b`. The exceptions met are `b = 1`, `x1` odd, and `(2;2,0;3,·)`.

**4c. `x1 ≥ 2x2`.** A 2 of the first block has no bad partner, and such an isolated 2 is always followed by a 2 [`iso`, `iso_all`]. So the
first block has no 2s at all. There `f(r + q x2, z) = D(z + q(c+b))` for `r + q x2 < x1` [`cols1`], so no 2s means
`q(c+b) + c ≡ 0 (mod 2b)` for each `q` with `x1 - x2 ≤ r + q x2 < x1`, `0 ≤ r < x2`. If `x2 ≥ 2` two consecutive `q` occur, so `c ≡ b`, so `b = c = 1`,
and then `q(c+b) + c` is odd: false. If `x2 = 1`, then `q = x1 - 1` and `x1 c + (x1 - 1) b ≡ 0`: Corollary (b) of the paper's exceptions.

**4d. `x2 ≥ 2x1`.** Same, with `f(r + q x1, z) = D(z + qb)` [`cols2`] and `c ≡ qb`. Two consecutive `q` give `b ≡ 0 (mod 2b)`, false.
If `x1 = 1`, then `b | c`, so `b = c = 1` and `x2` is even: Corollary (a).

**4e. `x1 = x2 = 1`, `c < b`.** With no 2s, `f(x+1, z) = 1 - f(x, z) = f(x+1, z-c)`, so late columns have vertical period `c`.
Their exact vertical period is `2b` unless `b` is odd and `c = b-1` [`vert_exact`, from the closed form], which is an exception. As `0 < c < 2b`, contradiction.

## 5. Every period is a multiple of N [`N_dvd`]

Let `p` be an eventual period, `d = gcd(p,N)`, and suppose `d < N`. Then `d ≤ N/2 ≤ M`. Take a late 2 in column `x`. All columns
`x + kp` contain a 2, and some `k` gives `(x + kp) mod N = x mod d < d ≤ M`. This contradicts the strip rule. So `N | p`.

## 6. The exact period [`diag_iter`, `period_iff`]

Write `p = Nk`. By section 3, late columns satisfy `f(x + Nk, z) = f(x, z + kc)`. So `p` is a period iff late columns are invariant
under `z → z + kc`. If `x1 ≠ x2`, column `Nn` is `D` shifted by `nc` (Fact B, `j = 0`), and `D` has exact period `2b`. If
`x1 = x2 = 1`, use `vert_exact`. Either way the condition is `2b | kc`, i.e. `2b/gcd(2b,c)` divides `k`. So the periods are the multiples of `T`. ∎
