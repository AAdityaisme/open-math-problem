# Proof: diam(H̃_4^n) = A_n = a_n

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Setting (arXiv 2510.22361v2): discs 1..n, pegs N₁, N₂ (any disc), E (even discs), O (odd discs), classical Hanoi moves.
a_n = 2b_{n-1} + 1 with b, c, d the paper's recurrence system. A_n is the distance from the all-N₁ state to the all-N₂ state.

**Structure.** diam ≥ A_n is trivial. A_n ≥ a_n is the lower half of the paper's Conjecture 2(a), proved by F. Norris
(github.com/12fn/mehiri-parity-hanoi). What is new here is **diam ≤ a_n**. Together: a_n ≤ A_n ≤ diam ≤ a_n.

## Notation
Write the position of a disc as L (N₁), R (N₂) or H (its own parity peg). Discs of different parity never collide on H.
"Class" means parity class. Index discs from 0. For a block of k small discs put A = 2^⌊k/2⌋ − 1, B = 2^⌊(k+1)/2⌋ − 1.

**Three-peg moves.** If every disc of one class below k is on H, the other class (stacked on one peg) can be moved to any
other of its pegs as an ordinary three-peg tower: at most A moves for the class of disc k, at most B for the other class.

**Arithmetic of b.** From the recurrence system, for all k:
- (i) b_{k+3} = b_k + 3A + 2B + 4;
- (ii) b_k + A + 1 ≤ b_{k+1};
- (iii) 2b_k + 2 ≤ b_{k+2}.
Each of (ii), (iii) is an induction in steps of 3 from (i).

## Lemma 1 (sorting)
From any state of n discs and any y ∈ {L, R, H}, at most b_n moves reach the state S_n(y): the class of the largest disc
stacked at y, the other class at H.

*Proof.* n = 0, 1, 2 are direct. Step n = k+3. Let the three largest discs k, k+1, k+2 sit at r, q, t. Start with one of
- S_k(z), cost b_k, discs k, k+1, k+2 untouched; what is left of b_{k+3} is 3A + 2B + 4 by (i);
- S_{k+1}(z), cost b_{k+1}, discs k+1, k+2 untouched; at least 2A + B + 3 is left by (ii) twice;
- S_{k+2}(z), cost b_{k+2}, disc k+2 untouched; at least 2A + 2 is left by (ii).

After that only class transfers (A or B moves) and single moves of the three large discs are used. The state is then a
5-tuple in {L,R,H}^5, so for each of the 81 values of (r, q, t, y) this is a finite shortest-path question. A plan within
the budget exists in all 81 cases (45 start with S_{k+2}, 12 with S_{k+1}, 24 with S_k). Costs are compared using only
A ≤ B ≤ 2A + 1. The 81 plans are the function `plan` in the Lean file, checked by `plan_ok`. ∎

## Theorem (any two states of n discs are at most a_n apart)
Induction on n; n ≤ 2 is direct. Let n = k+3, and let s, t be states with the largest disc at x and x'.

1. **x = x'.** Use the bound for n−1 discs; a_{n−1} ≤ a_n.
2. **{x, x'} = {L, R}.** By Lemma 1 go from both to S_{n-1}(H), where N₁ and N₂ are free of smaller discs; move the largest
   disc once. Total ≤ 2b_{n−1} + 1 = a_n.
3. **x = p ∈ {L, R}, x' = H** (or reversed). Write p' for the other neutral peg. The largest disc needs p free of smaller
   discs and H free of its own class. Two meeting states allow the move:
   - **V**: disc k+1 at H, everything smaller on p'.
   - **X**: disc k+1, disc k and the smaller discs of disc k's class on p'; the smaller discs of disc k+1's class at H.

   Cost from a state to V or X, by the position of disc k+1 (disc k+1 has the opposite parity to the largest disc k+2):

   | disc k+1 at | to V | to X |
   |---|---|---|
   | H | 2b_k + 2 | b_k + A + 2B + 3 |
   | p | 2b_k + 2 | b_{k+1} + 2A + 2 |
   | p' | – | b_{k+1} |

   V uses the induction hypothesis for k+1 discs (a_{k+1} = 2b_k + 1) and one move. X uses Lemma 1 and an explicit plan.
   - Neither state has disc k+1 at p': meet at V, total ≤ 2(2b_k + 2) + 1 ≤ 2b_{k+2} + 1 by (iii).
   - Some state has it at p': meet at X. The worst totals are b_{k+1} + (b_k + A + 2B + 3) + 1 and
     2b_{k+1} + 2A + 3; both are ≤ 2b_{k+2} + 1 by (ii) and B ≥ A. ∎

## Conclusion
a_n ≤ A_n (Norris) and A_n ≤ diam ≤ a_n (above), so all three are equal for every n ≥ 1.
