# Fixed points of A368427 (Christmas tree pattern permutation)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Theorem.** For n ≥ 1, A368427(n) = n if and only if n is a term of A088163. The fixed points are the numbers
2^k − 1 (k ≥ 1) and 2(4^m − 1)/3 (m ≥ 1), in binary 11…1 and 1010…10.

## Setup
The pattern of order 1 is the row `0 1`. Each row c₁ … c_s of order k is replaced by the rows

    c₂0 … c_s0          (left out when s = 1)
    c₁0 c₁1 … c_s1

to give order k+1. Order k lists each of the 2^k words of length k once. (Starting from order 0, the single empty
word, gives the same patterns: Knuth, TAOCP 7.2.1.6, exercise 68.)

The orders before k contain 2 + 4 + … + 2^(k−1) = 2^k − 2 words. So for n = 2^k + t with 0 ≤ t < 2^k and k ≥ 1,
A368427(n) = 2^k + val(w), where w is the word at position t (from 0) of order k. Hence

> A368427(n) = n exactly when the word w at position t of order k has val(w) = t.

n = 1 is fixed by definition and is in A088163.

## Step 1: position by last digit
For a word w let i be the number of entries before it in its row, j the number after it, and
D = (position of w in its order) − val(w).

Let w's row start at position T and have s = i + j + 1 entries. A row of s entries produces 2s entries, so its new
rows start at position 2T. Reading off the rule above:

| word | new i | new j | new position | new D |
|---|---|---|---|---|
| w0, i ≥ 1 | i − 1 | j | 2T + i − 1 | 2D − (i + 1) |
| w0, i = 0 | 0 | j + 1 | 2T + j | 2D + j |
| w1 | i + 1 | j | 2T + s + i | 2D + j |

The empty word has (i, j, D) = (0, 0, 0).

## Step 2: D = 0 only for 1^k and 0(10)^m
Two conditions persist when any digit is appended:

- **P:** j ≥ 1 and D ≥ i + 1. New D is at least 2(i+1) − (i+1) = i + 1, or 2 + j, or 2(i+1) + j, which is
  enough in the three cases.
- **N:** D ≤ −(j + 1). New D is at most −2(j+1) − (i+1), or −2(j+1) + j = −(j+2), or −(j+2), which is enough in
  the three cases.

Both force D ≠ 0. Now follow the words from the empty word:

| word | (i, j, D) | append 0 | append 1 |
|---|---|---|---|
| 1^k | (k, 0, 0) | k = 0: the word 0. k ≥ 1: (k−1, 0, −(k+1)), in N | 1^(k+1) |
| 0(10)^m | (0, 1, 0) | (0, 2, 1), in P | 0(10)^m 1 |
| 0(10)^m 1 | (1, 1, 1) | 0(10)^(m+1) | (2, 1, 3), in P |

So every word is 1^k, 0(10)^m, 0(10)^m 1 (where D = 1), or in P or N. Therefore D = 0 exactly for 1^k and 0(10)^m.

## Step 3: A088163 is the same set
Write n ≥ 1 in binary as 1w. The left and right rotations of 1w have the same length, so they are equal as numbers
exactly when they are equal as words, that is, when rotating 1w by two places fixes it. For odd length the word is
constant, so it is 1…1. For even length it repeats its first two digits, so it is 1…1 or 1010…10. In terms of w:
w = 1^k or w = 0(10)^m. (A088163's own comment states this form.)

Steps 1 to 3 give the theorem. ∎

## The Lean version
`st` is the triple of Step 1, `good_pattern` says it gives the true position, `st_inv` is Step 2 and
`mem_A088163_iff` is Step 3 (proved there by induction, two digits at a time). The final theorem is `fixedPoints_eq`.
