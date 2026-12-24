# Proof: atomic weights in Truncated Support

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23. Every step below is in `TruncatedSupportAtomic.lean`; lemma names are in brackets.

**Setup.** 1 ≤ a, 1 ≤ τ < b−a. Left removes 1..a tokens, Right removes τ+1..b. G(n) is the heap of n.
Put c = b−a−τ ≥ 1, A = a+τ+1, B = b+1 = A+c, β̂ = ⌊(b−a)/c⌋, R = β̂A. ↑ is up, ☆ is any nimber `*N` with N ≥ 2.

**Theorem.** For n ≥ R put w = ⌊(n−R)/a⌋. Then aw(G(n)) = −w, except when a = 1 and c | (b−a), where it is −w−1.

## 1. The counterexample

TS₁(6; 1, 3), so Left takes 1 and Right takes 2 or 3. G(4) = 0 and G(5) = `*`. G(6) has Left option G(5) = `*` and Right
options G(4) = 0 and G(3) = {G(2) | 0}. Since G(3) < 0, the option G(3) dominates 0 for Right, and it reverses through G(2) = {1 | 0} ≥ G(6) to 0. Equivalently, one checks G(6) + ↑ = 0 directly. So G(6) = {`*` | 0} = ↓, with atomic weight −1.
The formula has β̂ = 2, R = 6 and predicts 0.

## 2. Blocks [`Blk`, `out`]

For q = 0, …, β̂−1 put X = qA and Y = qc, so Y ≤ τ. The outcomes are (this is the paper's own table, reproved):

| heap n | outcome |
|---|---|
| X+Y | P (value 0) |
| X+Y < n ≤ X+τ | L |
| X+τ < n < X+A | N |
| X+A ≤ n < X+Y+B, or every n ≥ X+A in the last block | R |

The L-segment is empty exactly when Y = τ. That can only happen in the last block, and there it means c | (b−a).

## 3. The base heap R−1 [`posL`, `posE`, `emptyA`, `emptyB`, `emptyC`]

Claim: G(R−1) + `*j` ≥ 0 for all j ≥ 2, unless a = 1 and the last L-segment is empty.

- **L-heaps absorb every nimber:** G(n) + `*j` ≥ 0 for every j. If Right plays the nimber, Left removes it. If Right plays
  to an L-heap of the previous block, Left removes the nimber. If Right plays to an N-heap, Left plays to the top L-heap of
  that block and induction applies.
- **Last L-segment not empty (any a):** when Right plays on the nimber, Left plays R−1 → X+τ, an L-heap. When Right plays
  on the heap, Left removes the nimber, plays to an L-heap, or plays to the last N-heap of an earlier block (induction).
- **Last L-segment empty, a ≥ 2:** now G(X+τ) = 0. First G(X+τ+1) + `*` ≥ 0. Then G(X+τ+2) + `*j` ≥ 0 for j ≥ 1: Left
  answers `*0` with X+τ, `*1` with X+τ+1, and `*i` (i ≥ 2) with `*1`. The heap R−1 = X+τ+a reduces to these.
- **Last L-segment empty, a = 1:** R−1 = X+τ+1 and G(R−1) = `*` exactly. So the claim fails, and G(R−1) + ↑ + ☆ ≥ 0
  is what remains true.

## 4. Lower bound: G(n) + (w+1)·↑ + ☆ ≥ 0 [`lower`]

Left moves second; put k = w+1. The statement is proved for every block, by induction on n.

- **Right plays ↑ → `*`.** Left removes a tokens. If that would pass below the R-segment she stops at its base heap
  (section 3).
- **Right plays ☆ → `*i`.** This is worse for him than the previous move, because ↑ + `*i` + `*` + ☆ ≥ 0.
- **Right plays to heap m.** If G(m) ≥ 0, Left removes ☆. If m is an N-heap, Left plays to X'+τ, where G ≥ 0. If m is an
  R-heap, it is in the same block or the previous one, and counting tokens shows Left still has enough copies of ↑.

In the exceptional case the same induction runs with one more ↑.

## 5. Upper bound: G(n) + (w−1)·↑ + ☆ ≤ 0 [`upper2`, `upper`, `upper_down`]

Right moves second.

- **Two tempi ahead.** If k ≤ w−2 then G(n) + k·↑ + `*i` ≤ 0 for every i. Right answers each move with ↑ → `*`, and when
  no ↑ is left he removes the nimber and wins G(n), an R-position.
- **k = w−1 ≥ 0.** The same answers work, using the first item.
- **w = 0**, that is G(n) + ↓ + ☆ ≤ 0. If Left plays to an N-heap m in [X+τ+1, X+τ+a], Right plays to X, where G(X) ≤ 0.
  Otherwise he removes ☆ or plays ↓ → 0.

In the exceptional case one tempo more is available, because G(R−1) = `*`: Right answers G(R−1) + ☆ with ☆ → `*`.

## 6. From the two bounds to the definition [`far`, `combine`, `farEq_of_bounds`]

The paper defines aw(G) = w by: G and w·↑ have the same outcome after adding any X and a nimber of birthday larger than the
games it is added to. It quotes Lessons in Play, Theorem 9.30, for the test ↓☆ < G − w·↑ < ↑☆. The direction needed is
proved in Lean:

- [`far`] Two nimbers of birthday above that of X act alike on X.
- [`combine`] If Y + ☆ ≥ 0 and Z + ☆ ≥ 0 then Y + Z + ↓ + ☆ ≥ 0.
- Take Z = H − G + ↑ and Y = G + X. This moves "Left survives" from G + X to H + X. The other directions are symmetric.

Integer weights are unique [`atomicWeight_unique`], so weight −w−1 rules out −w. ∎


_Referee (Gemini 4 Neon, 2026-12-23): FIX, two prose fixes, both applied above (the Right-domination argument in the counterexample, and the notation G(*) → G(R−1)). Rated substantive. See REFEREE.md._
