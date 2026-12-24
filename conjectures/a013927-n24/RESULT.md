**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Status: SOLVED: a(24) = 376, and the bonus a(26) = 442.** For each, we found an explicit solution that matches Winkler's lower bound, and an independent checker verified it. With Strehler's values, A013927 is now known for every n ≤ 27. Nothing has been posted or published yet; no Lean check was done in this run.

# A013927 at n = 24

**Problem.** There are n piles of two cards, {1,1},{2,2},…,{n,n}, from left to right. A move swaps one card of a pile with one card of an adjacent pile. a(n) is the least number of moves that reverses the piles to {n,n},…,{1,1}. M. Strehler, *Reversing piles of two cards by adjacent transpositions: values of OEIS A013927 up to n=27*, arXiv:2612.11309v1 (7 Dec 2026), proves a(n) ≥ ⌈n(2n−1)/3⌉ (Theorem 3, Winkler's bound). He gives optimal solutions for 9 ≤ n ≤ 23 and n = 25, 27, and writes: "For n=24 and n=26 the bound is 376 and 442; we have not found solutions of that length… The smallest open case is n=24."

**Result.** `a013927-n24-moves.txt` lists 376 moves that reverse 24 piles. With the lower bound a(24) ≥ ⌈24·47/3⌉ = 376, this gives **a(24) = 376**.

## Checker output (run 2026-12-10, `python3 check.py 24 a013927-n24-moves.txt`)

```
n = 24
final position: {24,24} {23,23} {22,22} {21,21} {20,20} {19,19} {18,18} {17,17} {16,16} {15,15} {14,14} {13,13} {12,12} {11,11} {10,10} {9,9} {8,8} {7,7} {6,6} {5,5} {4,4} {3,3} {2,2} {1,1}
moves: 376
reversed: True
Winkler bound ceil(n(2n-1)/3): 376
```

`check.py` (39 lines, no dependencies) starts from {1,1}…{24,24}. It applies each line `i a b` as "swap card a of pile i with card b of pile i+1" and checks that both cards are present. It then prints the final piles and the move count. A second replay with `collections.Counter` multisets, written separately, also gives 376 moves and every pile reversed. sha256 of the move file: `55b00d8586c3084661cf5d4b93d2c8e86bed1cb374b7359d240a9ea24c50631a`.

## Files

| file | what |
|---|---|
| `a013927-n24-moves.txt` | the witness, 376 lines `i a b`, OEIS labelling |
| `check.py` | standalone checker |
| `checker-output-n24.txt` | the output above |
| `witness-boundaries.txt` | the same solution as 376 boundary indices, in Strehler's labelling (cards named by destination, start [24,24]…[1,1]) |
| `witness-waves.txt` | the same solution in Strehler's wave notation (139 waves; the SAT part comes out in parallel-step order, so it is mostly single-move waves) |
| `repro/` | scripts that rebuild the witness (`reproduce.sh`; needs kissat) |
| `a013927-n26-moves.txt`, `checker-output-n26.txt`, `witness-boundaries-n26.txt` | bonus n = 26 witness (442 moves) |
| `NOTES.md` | full working log, including negative results |

## How it was found

1. **Reformulation.** n = 24 ≡ 0 (mod 3), so the bound leaves no slack (Strehler, Corollary 5). A 376-move solution exists iff every move is a "tight" standard move. In such a move, the largest of the 4 cards at a boundary sits on the left, the smallest on the right, and the two swap. In addition, each pile is opened once (leaves its start pair) and closed once (gets its goal pair), and a closed pile is never touched again. This reformulation was checked on known cases: every Strehler solution with n ≢ 1 (mod 3) replays as all-tight. Exhaustive search confirms there is no tight path for n = 6, matching a(6) = 23 > 22.
2. **Peel prefix.** Strehler's solutions open with a "peel": fetch both copies of card k to pile k with W-waves, then mirror with R-waves. The prefix used here (14 waves, 247 moves, Strehler's notation) is
   `W(1←24) W(1←24) W(2←23) W(2←24) W(3←22) W(3←24) W(4←21) W(4←23) W(5←20) W(5←24) W(6←19) R(12→24) R(11→24) R(13→23)`.
3. **SAT on the remaining core** (129 moves). The encoding is a parallel-step plan in Foata normal form (moves at non-adjacent boundaries share a time step), with order-encoded piles, standard-move preconditions and the open/close-once rules. It uses T = 60 steps and has 71,653 variables and 629,846 clauses. kissat 4.0.4 returned SATISFIABLE in 1238 s.

## What is and is not claimed

- Claimed: the 376-move sequence reverses 24 piles (machine-checked twice, above). Together with the published lower bound (Winkler; short proof in Strehler §2), a(24) = 376.
- The lower bound was not re-proved here. I read Strehler's proof (Lemma 2, Theorem 3) and it is short and self-contained.
- Priority, checked 2026-12-10 21:57 PST: arXiv lists only 2612.11309v1. The OEIS entry still has data 0,2,5,10,15,23,31,40 (last edited 2023-05-12). Strehler's page lists n ≤ 23, 25, 27 only. Searches of Left to Solve and formal-conjectures (A013927, 2612.11309, "sorting pairs", "piles of two cards") and the web found nothing for n = 24. Others may have unpublished results.

## Bonus: a(26) = 442

The same pipeline worked for n = 26 (bound ⌈26·51/3⌉ = 442; 26 ≡ 2 mod 3, so zero slack again). The peel prefix is (K=7 half, K'=2 half), 16 waves and 302 moves:
`W(1←26) W(1←26) W(2←25) W(2←26) W(3←24) W(3←26) W(4←23) W(4←25) W(5←22) W(5←26) W(6←21) W(6←26) W(7←20) R(14→26) R(13→26) R(15→25)`.
On the remaining 140-move core, kissat (T = 65, 90,858 variables, 803,389 clauses) returned SATISFIABLE in 1185 s.
Other n = 26 cores: (7F,2T) UNSAT in 147 s, (6F,3T) UNSAT in 794 s, and (6T,2T), (6T,3T), (7T,1T) were stopped unfinished once the witness was found.

`python3 check.py 26 a013927-n26-moves.txt`:

```
n = 26
final position: {26,26} {25,25} {24,24} {23,23} {22,22} {21,21} {20,20} {19,19} {18,18} {17,17} {16,16} {15,15} {14,14} {13,13} {12,12} {11,11} {10,10} {9,9} {8,8} {7,7} {6,6} {5,5} {4,4} {3,3} {2,2} {1,1}
moves: 442
reversed: True
Winkler bound ceil(n(2n-1)/3): 442
```

The Counter-based replay also gives 442 moves and all piles reversed. sha256: `ef6007b72b1cd28d2e6f2ef21f39a5a93666a6e1525a32a7320b2ee0b895caf1`. Files: `a013927-n26-moves.txt`, `checker-output-n26.txt`, `witness-boundaries-n26.txt`.
