# Proof: single-piece boards and gap laws of Inverse Treblecross

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Source: Liang and Li, arXiv:2604.16759v2, Section 5. Lean: [InverseKcrossRest.lean](InverseKcrossRest.lean).

Two players alternately put an X in an empty cell of a strip; three X in a row are forbidden; the player who
cannot move loses. `[5X3]` means 5 empty cells, X, 3 empty cells. G is the Sprague–Grundy value and ⊕ is nim-sum.
`u`, `v` are arbitrary segments. A bit such as `⌊n/5⌋` in a nim-sum means its parity.

## 1. Dead cells and replies

**Dead cells.** If an empty cell has at least two X's touching it in total (run on its left plus run on its right),
nobody can ever play it, so the board splits there. Hence

- `[p X1X q] = [pX] ⊕ [Xq]`, `[p 1XX q] = [p] ⊕ [XX q]`, `[XX1 q] = [q]`.

**Four replies.** Say the opponent has cut a gap into `c` and `d`: `[P c X d R]`. A second X near the new one gives

| reply | second X goes | resulting value |
|---|---|---|
| R1 | touching, on the right | `[P (c−1)] ⊕ [(d−2) R]` |
| R2 | touching, on the left | `[P (c−2)] ⊕ [(d−1) R]` |
| R3 | one cell away, on the right | `[P c X] ⊕ [X (d−2) R]` |
| R4 | one cell away, on the left | `[P (c−2) X] ⊕ [X d R]` |

**Empty strips** (known; also `inverse_kcross_odd` with m = 1): `G([n]) = ⌊n/5⌋` for n ≡ 0, 2, 3 (mod 5), and
`⌊n/5⌋ + 1` for n ≡ 1, 4, as a parity.

## 2. The gap laws

For all segments `u`, `v`, with residues of n mod 5:

| law | n mod 5 | statement |
|---|---|---|
| M2 | 2 | `[n X v] = [2 X v] ⊕ ⌊n/5⌋` |
| M3 | 3 | `[n X v] = [2 X v] ⊕ (⌊n/5⌋+1)` |
| M5 | 0, n ≥ 5 | `[n X v] = [2 X v] ⊕ (⌊n/5⌋+1)` |
| B | 2 | `[X n X v] = [2 X v] ⊕ ⌊n/5⌋` |
| S | 4 | `[u X n X v] = [u X 2] ⊕ [2 X v] ⊕ ⌊n/5⌋` |
| N | 1 | `G([X n]) = ⌊n/5⌋+1` |
| Q | 0 | `G([X n X]) = ⌊n/5⌋` |

All seven are proved together by induction on the number of empty cells. To prove `A = B ⊕ C ⊕ t` it is enough that
no single move in `A`, `B`, `C` or `t` makes the two sides equal. The moves are:

1. **Inside `u` or `v`, in one of the boards.** Say `v` becomes `v'`. By induction the law holds with `v'` in place of
   `v`. A move always changes the value of the board it is made in, so the changed side cannot equal the unchanged one.
2. **In a `2` on the right side.** `[2Xv]` has two moves in its gap: to `[1XXv] = [XXv]` and `[X1Xv] = [Xv]`. The long
   gap has matching moves, at distance 0 and 1 from the same X. By the dead-cell rules and the laws for `n−2`
   they have values `[XXv] ⊕ t` and `[Xv] ⊕ t`, so this case and its mirror cancel exactly.
3. **Any other move in the long gap**, cutting it into `c + d = n − 1`. It either has a known value of the wrong parity
   (by S), or one of R1–R4 brings the board to exactly the target value, so the cut board does not have that value:

| c mod 5 | M2 | M3 | M5 | B | S | N | Q |
|---|---|---|---|---|---|---|---|
| 0 | R3 | R4 (c = 0: law B) | known (S) | R2 (c = 0: law M5) | R2 | R2 (ends: direct) | R2 (ends: direct) |
| 1 | R1 | R2 | R2 | R1 | R4 | R1 | R1 |
| 2 | known (S) | R1 | R4 | known (S) | R3 | known (B, M3) | known (B) |
| 3 | R2 | known (S) | R3 | R2 | R1 | R2 | R2 |
| 4 | R4 | R2 | R1 | R4 | known (S) | R1 | R1 (d = 0: direct, since R1 is illegal there) |

4. **Removing `t = 1`.** One cut gives the value `B ⊕ C`: `c = 2` (M2, B), `c = 3`, or `c = 0` when n = 3 (M3),
   `c = 5` (M5), `c = 4` (S), by law S or B. For N: n = 1 gives `[X1] → [XX]`, and n ≥ 11 uses c = 2. For Q: c = 2. ∎

Example, M2 with c ≡ 1, so d ≡ 0. R1 gives `[c−1] ⊕ [(d−2)Xv]`, which is `⌊c/5⌋ ⊕ [2Xv] ⊕ (⌊(d−2)/5⌋+1)` by the
empty-strip values and M3. Since `⌊(d−2)/5⌋ = d/5 − 1` and `⌊n/5⌋ = ⌊c/5⌋ + d/5`, this is `[2Xv] ⊕ ⌊n/5⌋`, the target.

**Consequences.** S with n = 5i+4 is the paper's splitting rule for every i. M3 with n = 8 is `[8Xu] = [2Xu]`. B with
n = 7 is `[X7Xu] = [2Xu] ⊕ 1`.

## 3. Two rows of values

Call n *bad* if n ≡ 1, 4 (mod 5), that is n ≡ 1, 4, 6, 9 (mod 10): exactly where the paper's χ₂ vanishes.

- **(V2)** for bad b: `G([2 X b]) = 2 ⊕ ⌊b/5⌋`, so 2 for b ≡ 1, 4 and 3 for b ≡ 6, 9 (mod 10).
- **(V0)** for b ≡ 4 (mod 5): `G([X b]) = 2 ⊕ (⌊b/5⌋+1)`, so 3 for b ≡ 4 and 2 for b ≡ 9 (mod 10).

Joint induction on b. *Smaller values are reached:* for `[X b]`, the moves at distance 0 and 1 from the X (the second gives `[X1X(b−2)]`) give 0 and 1. For `[2 X b]`, the two moves in the `2`-gap give the smaller values, using V0(b), so V0(b) is proved before V2(b). When the target is 3, the cut
`[2X4X(b−5)] = [2X(b−5)]`, or `[X2X(b−3)] = [2X(b−3)]`, gives 2. *The target is never reached:* with `c + d = b − 1`,

| c mod 5 | `[2 X c X d]` | `[X c X d]` |
|---|---|---|
| 0 | c = 0: value ≤ 1. Else R1; if d = 0, play between the `2` and its X | c = 0: value ≤ 1. Else R1 |
| 1 | c = 1: `[2X] ⊕ [Xd]`, wrong value. Else R2 | c = 1: value ≤ 1. Else R2 |
| 2 | R1 | known by B, wrong parity |
| 3 | R2 (d = 0: touching on the left) | d > 0: play the first cell, giving `[(c−2) X d]`. d = 0, c ≥ 8: reply `[X (c−4) X 3 X]`, using `G([2X3X]) = 3`. c = 3, d = 0: `G([X3X]) = 2` |
| 4 | known by S, wrong parity | known by S, wrong parity |

## 4. Conjecture `conj:cover`

**Theorem.** For all a, b ≥ 0, `G([a X b]) ≤ 1` exactly when `[aXb]` is regular, or is `[1X1]`, `[1X4]`, `[4X1]` or
`[4X4]`. Those four have value 1 and are not regular.

- *a, b both not bad.* These are the boards with `χ₂(a)χ₂(b) = ±1`. By M2, M3, M5 on each gap the value is
  `[2X2] = 0` plus a bit. If a gap is 0, use `[X] = 0` and M2, M3, M5. So G ≤ 1.
- *a not bad, a ≥ 2, b bad.* `G = [2Xb] ⊕ bit ≥ 2` by V2.
- *a = 0, b bad.* b ≡ 1 (mod 5) gives G ≤ 1 by N: these are the regular boards `[X1̄]`, `[X6̄]`. b ≡ 4 (mod 5) gives
  G ≥ 2 by V0.
- *a, b both bad, a ≥ 6.* Playing just right of the X gives `[a−1] ⊕ [b−2] = ⌊a/5⌋+⌊b/5⌋`. Playing at distance 5 on
  the left gives `[(a−5) X 4 X b] = [(a−5)X2] ⊕ [2Xb] = ⌊a/5⌋+⌊b/5⌋+1` by S and V2. Both 0 and 1 are options, so G ≥ 2.
- *a, b in {1, 4}.* Direct computation: all have value 1. ∎

## 5. The rule `G([10 u]) = G([5 u]) ⊕ 1` is false

Take `u = .X...X........X`, that is `[1X3X8X]`. Then `G([5u]) = G([6X3X8X]) = 0` and `G([10u]) = G([11X3X8X]) = 0`; the
rule needs them to differ. In Lean a table of 61 boards certifies both values: for each listed board, every option
either has a listed value different from the target or has a listed reply equal to it. No gap law is used.
The shortest counterexample has 14 cells, `u = ....X........X`, with values 6 and 5 instead of 6 and 7.

The rule is true when u starts with c empty cells and then an X, with c ≡ 0, 2, 3 (mod 5): that is M2, M3, M5.

## 6. What is proved of `conj:preperiod`

For a not bad and b ≥ 1, `G([aX(b+5)]) = G([aXb]) ⊕ 1`, by the laws and V0, V2. **Open here:** a ≡ 1, 4, 6, 9 (mod 10).


_Referee (Gemini 4 Neon, 2026-12-23): FIX, five writeup fixes, all applied above; Lean, statements, counterexample and openness passed. See REFEREE.md._
