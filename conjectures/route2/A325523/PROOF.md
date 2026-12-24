# Paper proof: A325523

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Let S = A325429 and C = A325430 (positive integers not in S).

1. Every n ≡ 2 (mod 3) is in S: 3y ≡ 0 and ⌊3y/2⌋ ∈ {3j, 3j+1} (y = 2j, 2j+1), so n has no preimage.
2. Hence for y ≡ 2 (mod 3), both 3y and ⌊3y/2⌋ are in C (they exceed y, and y ∈ S excludes them):
   - y = 3k+2 gives 3y = 9k+6;
   - y = 6j+2 gives ⌊3y/2⌋ = 9j+3;
   - y = 6j+5 gives ⌊3y/2⌋ = 9j+7.
   So every n ≡ 3, 6, 7 (mod 9) is in C, and by (1) no n ≡ 2, 5, 8 (mod 9) is.
3. Take x ∈ C and let d be the gap to the next element of C. By residue of x mod 9 (x ≡ 2, 5, 8 is impossible):
   - x ≡ 0: x+3 ≡ 3 is in C, so d ≤ 3.
   - x ≡ 1: x+1 ≡ 2 is not; x+2 ≡ 3 is, so d = 2.
   - x ≡ 3: x+3 ≡ 6 is in C, so d ≤ 3.
   - x ≡ 4: x+1 ≡ 5 is not; x+2 ≡ 6 is, so d = 2.
   - x ≡ 6: x+1 ≡ 7 is in C, so d = 1.
   - x ≡ 7: x+1 ≡ 8 and x+4 ≡ 2 are not; x+5 ≡ 3 is, so d ∈ {2, 3, 5}.
   In every case d ∈ {1, 2, 3, 5}. ∎

(C is infinite because 3y ∈ C for every y ∈ S, so the difference sequence is defined for every n.)
The Lean file runs the same case split modulo 36 instead of 9, with one witness per class; `omega` checks each class.
