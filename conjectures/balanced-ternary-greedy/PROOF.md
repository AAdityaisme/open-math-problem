# A343312: the greedy sequence written out, and both conjectures

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

2026-12-23. The Lean file `BalancedTernaryGreedy.lean` follows this proof; lemma names are in brackets.

## Setup

Write `T` for the digit −1 and `T_m = (3^m − 1)/2`, so `3^m = 2T_m + 1` and `T_{m+1} = 3T_m + 1`.
The numbers with `K+1` balanced ternary digits are exactly `T_K + 1, …, 3T_K + 1`.
For a word `w` of `m` digits let `P(w)`, `N(w)` be its sets of `+` and `−` positions, read as binary masks.
A number `y` may follow `x` when `N(x) ⊆ P(y)`.

Every `x ≥ 1` with top position `K` has exactly one of these shapes, with `m = |u| = |v|` and `K = r + 1 + m`:

| shape | digits | value |
|---|---|---|
| `one K` | `1 0^K` | `2T_K + 1` |
| `A r u` | `1 0^r T u` | `2T_K − 2T_m + val u` |
| `B r v` | `1 0^r 1 v` | `2T_K + 2T_m + 2 + val v` |

## Two orders on words of length m

- **V-order:** larger mask `P(v)` first; for equal `P`, smaller value first. `iV(v) ∈ [0, 2T_m]` is the position.
- **U-order:** larger mask `N(u)` first; for equal `N`, first the word with no `+`, then the others by decreasing
  value. `iU(u) ∈ [0, 2T_m]` is the position.

With `st(w)` = number of words whose `P`-mask is larger than `P(w)`, and `sz(w)` = number of words with the same
`P`: `st(v) ≤ iV(v) < st(v) + sz(v)` and `st(−u) ≤ iU(u) < st(−u) + sz(−u)`.

Two maps connect them:

- `toV(u)`: if `u` has a `+`, the word after `−u` in the V-order (same `P`-class). Otherwise turn each `−` into `+`
  and every other digit into `−`, the first word of the class `P = N(u)`. Then `P(toV u) = N(u)` and
  **`iV(toV u) = iU(u)`** [`iV_toV`].
- `toU(v)`, for `v ≠ 0…0`: if `v` has a `−`, it is `−v`. Otherwise it is the word with no `+` whose `N`-mask is
  `P(v) − 1`. Then `N(v) ⊆ P(toU v)` and **`iU(toU v) = iV(v) + 1`** [`iU_toU`].

## The sequence

Start at `0`, then `1`, and apply

- `one K → A 0 (T^K)`, that is `1 0^K → 1 T^(K+1)`
- `A r u → B r (toV u)`
- `B r v → A r (toU v)` if `v ≠ 0…0`
- `B r 0^m → A (r+1) (T^(m−1))` if `m ≥ 1`, and `B r (empty) → one (r+1)`.

Give each number an index: `idx(0) = 0` and

    idx(one K) = 3T_K + 1
    idx(A r u) = 3T_K − 6T_m − 1 + 2·iU(u)
    idx(B r v) = 3T_K − 6T_m + 2·iV(v)

**Each step raises `idx` by exactly 1** [`idx_next`]. This is the two bold identities, plus the block changes:
`B r 0^m` has `iV = 2T_m`, so index `3T_K − 2T_m = 3T_K − 6T_{m−1} − 2`, one less than that of `A (r+1) (T^(m−1))`.
So the number reached after `n` steps has index `n`. Every number is reached [`next_surj`, `seq_of_idx`], so the
sequence `a` is a bijection. Each step satisfies `N(x) ⊆ P(y)` [`good_next`].

**Within the `K+1`-digit numbers, `idx` takes values in `[T_K + 1, 3T_K + 1]`** [`block`], from `0 ≤ iU, iV ≤ 2T_m`
and `m ≤ K − 1`. This is the same interval as the values.

## The sequence is the greedy one

**Claim** [`next_min`]. If `t` may follow `s` and `t < next(s)`, then `idx(t) ≤ idx(s)`, so `t` is already used.

If `t` has fewer digits than `s`, `block` gives it. This also covers `s = 0` and `s = one K`, since `1 T^(K+1)` is the
least number with `K+2` digits. Otherwise `s` and `t` have the same top position `K`. Longer tails have smaller
indices: a shape `A` or `B` with tail length `m' > m` has index at most `3T_K − 2T_{m'} < 3T_K − 6T_m − 1`.

1. **`s = A r u`.** The `T` at position `m` forces `t` to have `+` there. As `t < 1 0^r 1 toV(u)`, either the second
   nonzero digit of `t` is a `T` above position `m` (longer tail, done) or `t = B r z` with `N(u) ⊆ P(z)` and
   `val z < val toV(u)`. Since `P(toV u) = N(u) ⊆ P(z)`, either `P(z)` is a larger mask, so `iV(z) < st(−u) ≤ iU(u)`, or
   it is the same class and `z` is smaller, so `iV(z) < iV(toV u) = iU(u)`. Hence `idx(t) < idx(s)`.
2. **`s = B r v`, `v ≠ 0…0`.** As `t < 1 0^r T toU(v)`, either `t` has a longer tail (done) or `t = A r z` with
   `N(v) ⊆ P(z)` and `val z < val u`, where `u = toU(v)`. In both cases of `toU`, `P(u) ⊆ P(z)`. At the highest digit
   where `z` and `u` differ, `z` has the smaller digit. There `u` is not `−`, and not `+` because `P(u) ⊆ P(z)`, so
   `u` has `0` and `z` has `−`. So `N(z)` is a larger mask than `N(u)`, and `iU(z) < iU(u) = iV(v) + 1`. Hence
   `idx(t) < idx(s)`.
3. **`s = B r 0^m`.** The next term is the least `K+1`-digit number whose tail is shorter than `m` (or `1 0^K` when
   `m = 0`), so `t = A r' u'` with `|u'| = m' ≥ m`. Then `idx(t) ≤ 3T_K − 2T_{m'} − 1 < 3T_K − 2T_m = idx(s)`. ∎

If a valid sequence `b` first differs from `a` at `n`, then `n ≥ 1`, `b(n)` may follow `a(n−1)`, and `b(n) < a(n)` would
make `b(n)` an earlier term. So `a(n) < b(n)`, and `a` is A343312 [`a_isA343312`, `isA343312_unique`].

## Conjecture 1: the number of digits is preserved

`n = idx(a(n))` and `a(n)` lie in the same interval `[T_K + 1, 3T_K + 1]`, so both have `K+1` digits. ∎

## Conjecture 2: the fixed points are 0 and (3^k + 1)/2

Solve value = index for each shape.

- **`one K`:** `2T_K + 1 = 3T_K + 1` gives `K = 0`, the number `1 = (3^0 + 1)/2`.
- **`B r v`:** `val v ≤ T_m` and `iV ≥ 0` give `T_K ≤ 9T_m + 2 < T_{m+2}`, so `r = 0`. But `val v ≥ −T_m` and
  `iV ≤ 2T_m` give `T_K ≥ 3T_m + 2 > T_{m+1}`, so `r ≥ 1`. No fixed points.
- **`A r u`:** the equation is `val u + T_m = (T_K − T_{m+1}) + 2·iU(u)`. By induction on digits
  `val u + T_m ≤ 2·st(−u) ≤ 2·iU(u)` [`rank_le`]: a digit `d` adds `d + 1` on the left and `0` (if `d = −1`) or
  `2·sz ≥ 2` on the right. So `K = m + 1` and equality holds throughout. A `+` in `u` makes `iU(u) > st(−u)`, and a
  `0` makes the induction strict, so `u = T^m`. The number is `1 T^K = T_K + 1 = (3^K + 1)/2` with `K ≥ 1`, and it does
  satisfy the equation. ∎
