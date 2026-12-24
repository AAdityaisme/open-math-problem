# Proof: the least period of all-but nim with excluded moves {a, b, a+b, 2a+b}

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-24. The Lean file `AllButNimPeriod.lean` follows this text step by step; lemma names are in brackets.

## Statement

One heap. A move removes any positive number of counters except `a`, `b`, `a+b`, `2a+b`. `G(n)` is the nim-value of a heap of `n`.
Let `(2m+1)a < b < (2m+2)a` with `m ≥ 1`, and `f' = ⌊(b+2a−1)/(2a)⌋·4a² + 3a(b mod a)`.

**Theorem.** With `P = f'/gcd(a,b)` there is `s > 0` such that `G(n+P) = G(n) + s` for all `n ≥ 0`. No smaller positive number is a period,
even if a preperiod is allowed.

## 1. Reduction to gcd 1 [`mexRule_scale`, `period_scale`, `params`]

Let `d = gcd(a,b)`, `a = da'`, `b = db'`, and let `G'` belong to `(a',b')`. Then `G(n) = d·G'(⌊n/d⌋) + (n mod d)`: the right side satisfies the
mex rule, which has only one solution. (This is Theorem A.5 of the survey.) So `dq` is a period of `G` when `q` is a period of `G'`.

Conversely let `p = dq + u`, `0 ≤ u < d`, be an eventual period of `G`. If `u > 0`, comparing heaps `dm` and `dm + (d−u)` gives
`G'(m+q+1) = G'(m+q) + 1` for all large `m`. That is impossible, because two heaps at distance `a'+b'` share a value arbitrarily far out.
So `u = 0`, and `q` is an eventual period of `G'`.

From here `gcd(a,b) = 1`. Write `k = m+1 ≥ 2`, `b = (2k−1)a + r`, `0 < r < a`, `gcd(a,r) = 1`, and

- `c = a + b = 2ka + r`, so the excluded moves are `a, c−a, c, c+a`;
- `Q = 4ka + 3r`. The claimed period is `P = aQ`.

## 2. The blocks

For a residue `i` mod `a` and `j ≥ 0` put `α = (i−2jr) mod a`, `β = (i−jr) mod a`, `α' = (i−(2j+1)r) mod a`, `e(x) = 1` if `x < r`, else `0`, and

- `X_j(i) = jQ + 2α − β`, the start of block `j` in lane `i`;
- `z = 2k + 2e(α) − e(β)`, its number of vacant cells;
- `w = 2k + 2e(α')`, its number of incoming cells.

Since `(x−r) mod a = (x mod a) − r + a·e(x mod a)`, direct substitution gives three facts:

1. `X_{j+1}(i) = X_j(i) + a(z+w)` and `X_0(i) = i mod a`. So the blocks cut each lane into consecutive runs, and every heap is exactly one
   cell `n = X_j(n) + at` with `0 ≤ t < z+w`. [`X_succ`, `exists_pos`, `pos_unique`]
2. `X_j(i−c) + c = X_j(i) + az`: the incoming cells of block `j` in lane `i` are the translate by `c` of the first `w` cells of block `j` in
   lane `i−c`. [`X_incoming`]
3. `w = 2(k + e(α))`, with `α` taken in lane `i−c`. This is `z` of that block rounded up to an even number. [`ww_eq`]

## 3. The tiles [`own_cases`, `anc_own_c`]

Call `h` an **anchor** if it is a vacant cell with `t` even. Its tile is `h`, `h+a` (if that is still vacant), `h+c`, `h+c+a`.
By fact 3 the pairs `h+c, h+c+a` fill the incoming cells exactly. So the tiles partition the heaps.

## 4. Tile ranks are the nim-values [`mexRule_G`]

Let `G(n)` be the number of anchors below the anchor of `n`. Check the mex rule.

- **Same tile.** Two cells of one tile differ by `a`, `c−a`, `c` or `c+a`: an excluded move. [`diff_excluded`]
- **Smaller tile.** Let `h' < h ≤ n`, where `h` is the anchor of `n`. If `n−h'` is allowed, move to `h'`. Otherwise [`earlier_reachable`]:
  - `n = h'+c` or `n = h'+c+a` would put `n` in the tile of `h'`.
  - `n = h'+a`: then `n = h` is an anchor, but its cell number is odd, a contradiction.
  - `n = h'+c−a`: if `h'+a` is in the tile of `h'`, move there, since the difference `c−2a` is allowed (`c > 4a`). If not, `h'` is the last
    vacant cell of its block, so `h'−2a` is an anchor and owns `h'−2a+c+a = n`. Then `h = h'−2a < h'`, a contradiction.

## 5. P is a period [`own_period`, `G_period`, `saltus_pos`]

Replacing `j` by `j+a` leaves `α, β, α'` unchanged and adds `aQ = P` to `X_j`. So translation by `P` maps tiles to tiles, and it maps the
anchors onto the anchors `≥ P`. Hence `G(n+P) = G(n) + s`, where `s` is the number of anchors below `P`. It is positive because `0` is an anchor.

## 6. P is least [`PP_dvd`]

Say `n` is **marked** if `G(n) = G(n−c)` or `G(n) = G(n−c−a)`. For `n ≥ c+a` this holds exactly on incoming cells [`inc_iff`]. An arithmetic period
`p`, possibly after a preperiod, preserves marks. So it also preserves these two sets:

- `T`: `n` unmarked and `n−a` marked, that is, the block starts;
- `T₁`: `n ∈ T`, `n+2ka` unmarked, `n+(2k+1)a` marked, that is, the block starts with `z = 2k+1`.

Count them over one window of length `P`. The window holds blocks `0 ≤ j < a` in each of `a` lanes, so `|T| = a²`. Next, `z = 2k+1` holds
exactly when `α < r` and `β < r`. Since `gcd(a,r) = 1`, the map `(i,j) ↦ (α,β)` permutes the `a × a` square, so `|T₁| = r²`. [`count_starts`, `card_special`]

A set with periods `p` and `P` that has `K` elements per window of length `P` satisfies `P | pK` (count over length `pP` both ways). So `P`
divides `p·a²` and `p·r²`. As `gcd(a², r²) = 1`, `P` divides `p`. ∎

## The case m = 0 [`printed_m_zero_false`]

The survey's text allows `m = 0`, that is `a < b < 2a`. The formula is wrong there. For `(a,b) = (2,3)` it gives `22`, but `G(0) = 0`, `G(22) = 6`,
`G(2) = 0`, `G(24) = 8`, so `22` is not a pure period (this instance is in Lean). By computer, all 45 pairs with `a ≤ 10` fail, even after a
preperiod. The 2019 paper reports its numerical check only for `b ≥ 2a+1`, so `m ≥ 1` is the intended range.

## Credit: what is not new here

- **The tiling (sections 2 to 4) is LuminaBench's.** Their `four-exclusion-nim` paper proves Conjecture A.8 for the same excluded set with the same
  blocks (`z` vacant cells, then `w` incoming cells) and the same mex argument. I read it before writing this proof.
- **The counting idea in section 6** comes from their `three-exclusion-period` paper: two marker counts, `a²` and a coprime square.
- **New here:** the closed form for `X_j(i)`; the exact period `aQ`, where their paper only gives a common period `a·∏ L_i` that is not claimed
  to be least; the counts `a²` and `r²` for this set, which give minimality; the reduction from general gcd; and the `m = 0` counterexample.
