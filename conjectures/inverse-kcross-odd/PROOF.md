# Inverse k-cross on an empty strip, k odd

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Let k = 2m+1, m ≥ 1, and P = 3m+2. Players alternately put an X in an empty cell of a strip of `a` cells, never
creating k consecutive X's; a player who cannot move loses. Let G(a) be the Sprague–Grundy value of the empty strip.

**Theorem.** Write a = qP + r with 0 ≤ r < P, and let d(a) = 2q if r ≤ 2m, d(a) = 2q+1 if r ≥ 2m+1.
Then G(a) = (a − d(a)) mod 2. More precisely, a player moving first or second can force exactly d(a) cells to be
empty when the game ends.

**Corollary (the conjecture).** G(a) ≤ 1. Since d(a+P) = d(a)+2 and P ≡ m (mod 2), G(2+3m+a) = G(a) ⊕ (m mod 2).
For 0 ≤ a ≤ 5m+2, d is 0, 1, 2 on [0,2m], [2m+1,3m+1], [3m+2,5m+2]. The map a → 5m+2−a swaps the first and third
ranges and fixes the second, so d(a)+d(5m+2−a) = 2, and G(2+5m−a) = G(a) ⊕ (m mod 2).

## Zones

A *zone* is a block of m consecutive cells. Zones start at s, s+P, s+2P, …, so consecutive zones have 2m+2 cells
between them. Cells are numbered from 0.

* a ≤ 2m: no zones.
* r ≤ 2m, q ≥ 1: q zones, s = max(r,m)+1. Then m+1 ≤ s ≤ 2m+1, and the number of cells after the last zone,
  r+2m+2−s, is also between m+1 and 2m+1.
* r ≥ 2m+1: q+1 zones, s = 0. The number of cells after the last zone is r−m, between m+1 and 2m+1.

## Step 1: once all zones are full, the number of empty cells is forced

Suppose the game is over and every zone is full. Every empty cell e is dead: some window of 2m+1 cells contains e and
is otherwise full. No window of 2m+1 cells is full. So:

* **Between two zones (2m+2 cells): exactly 2 empty cells.** Let the left zone start at u. The window [u, u+2m] and
  the window [u+2m+1, u+4m+1] each contain an empty cell; zone cells are full, so these lie between the zones and
  are different. If e < f < g were three empty cells between the zones, the window of f avoids e and g, so
  g − e ≥ 2m+2, but the cells between the zones span only 2m+1.
* **Between a zone and a wall (m+1 to 2m+1 cells): exactly 1 empty cell.** The 2m+1 cells formed by the zone and the
  m+1 cells beside it contain an empty cell. If there were two, the one nearer the zone has a window that avoids the
  other, and the one nearer the wall has a window that stays inside the strip and avoids the first; that needs at
  least 2m+2 cells on the wall side of the zone.
* **No zones (a ≤ 2m):** no window fits, so no cell is empty.

Adding up: 1 + 2(q−1) + 1 = 2q in the second case, 2q + 1 in the third, 0 in the first. This is d(a) each time.

## Step 2: a player can always fill every zone

For a zone Z let O be the m+1 cells on each side of it (fewer at a wall). The sets Z ∪ O of different zones are
disjoint, because 2m+2 = 2(m+1). Call a position *balanced* if every zone is full or satisfies

  #X in O ≤ #X in Z.

The empty strip is balanced. The strategy: if the opponent just played in Z ∪ O of a zone that is not full, play in
that zone; otherwise play in any zone that is not full; if all are full, play anywhere.

*The position is balanced after the reply.* An opponent's move raises #X in O by at most 1, for at most one zone, and
the reply raises #X in Z by 1 there. A reply inside a zone lies in no other zone's O.

*The reply is legal.* After the opponent's move, #X in O ≤ #X in Z + 1. Let x be an empty cell of Z, so
#X in Z ≤ m−1 and #X in O ≤ m. If x could not be played, some window W of 2m+1 cells contains x and is otherwise full.
If W stuck out of Z ∪ O on one side, it would contain all m+1 cells of O on that side, all X's, but
#X in O ≤ m. So W lies in Z ∪ O and holds 2m X's, but Z ∪ O holds at most (m−1) + m = 2m−1. Contradiction.

In particular the game cannot end while some zone is not full.

## Step 3: the Grundy value

Claim: a balanced position S (all X's inside the strip, no k consecutive) has value g(S) = (a − d(a) − |S|) mod 2.
Induct on the number of empty cells.

* *No option has value g(S).* Let Q be an option. If Q is terminal, its value is 0; all zones are full by Step 2, so
  |Q| = a − d(a) by Step 1, and g(S) = 1. If Q is not terminal, Step 2 gives an option R of Q that is balanced, with
  |R| = |S|+2, so R has value g(S) by induction and Q does not.
* *If g(S) = 1, some option has value 0.* S is not terminal, since otherwise |S| = a − d(a) and g(S) = 0. The strategy
  also gives a move from S itself to a balanced position, with |S|+1 X's, so with value 0 by induction.

Hence the value of S is g(S). For the empty strip this is the theorem. ∎

The case m = 1 gives a new proof of the main theorem of Liang and Li (period 10 for k = 3).
