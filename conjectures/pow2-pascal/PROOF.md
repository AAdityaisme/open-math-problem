# Proof: 2^k first occurs on row A206332(k) of A307433

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.
Updated: 2026-12-23

T(n,j), 0 ≤ j ≤ n, is the triangle: edges are 1; an inner entry is the sum s of the two entries above it if s is a power of 2, else 1.
Every entry is a power of 2 (1 = 2^0).

## 1. Two local rules
- **Equal parents double.** 2^v + 2^v = 2^(v+1).
- **1 next to 2^(r+1) resets to 1.** 1 + 2^(r+1) is odd and at least 3, so it is not a power of 2.

## 2. Block lemma
Let N ≥ 1 and suppose row N−1 is all ones. Then for 0 ≤ r < N, row N+r is

    (row r), then 2^(r+1) repeated N−1−r times, then (row r).

That is: T(N+r, j) = T(r, j) for j ≤ r; T(N+r, j) = 2^(r+1) for r < j < N; T(N+r, N+j) = T(r, j) for j ≤ r.

*Proof.* Induction on r.
- **r = 0.** Row N has edges 1, and each inner entry is 1 + 1 = 2.
- **r → r+1** (r+1 < N).
  - Middle entries, r+1 < j < N: both parents are 2^(r+1), so the entry is 2^(r+2).
  - Left copy: column 0 is an edge. For 1 ≤ j ≤ r the parents are the same as those of T(r+1, j), so the values agree.
    For j = r+1 the parents are T(r,r) = 1 and 2^(r+1) (a middle entry, since r+1 < N), so the entry resets to 1 = T(r+1, r+1).
  - Right copy: column N has parents 2^(r+1) (position N−1) and T(r,0) = 1, so it resets to 1 = T(r+1, 0).
    For 1 ≤ j ≤ r the parents agree with those of T(r+1, j). For j = r+1 it is the right edge, 1. ∎

## 3. Row 2^L − 1 is all ones, for every L ≥ 0
Row 0 is all ones. If row N−1 is all ones with N = 2^L, take r = N−1 in the block lemma: the middle has length 0,
so row 2N−1 is two copies of row N−1, all ones. ∎

So the block lemma applies with N = 2^L for every L, and every row n ≥ 1 is n = N + r with N = 2^⌊log₂ n⌋, 0 ≤ r < N.

## 4. A206332 in closed form
A092754 is defined by a(1) = 1, a(2n) = 2a(n)+1, a(2n+1) = 2a(n)+2. By induction a(n) = n + 2^⌊log₂ n⌋ − 1.
For 2^L ≤ n < 2^(L+1) these values fill exactly [2·2^L − 1, 3·2^L − 2]. The complement in the positive integers is therefore
the union over L ≥ 0 of [3·2^L − 1, 4·2^L − 2], each block of length 2^L. Listing it in order,

    A206332(k) = 2^(L+1) + k − 1, where L = ⌊log₂ k⌋, k ≥ 1.

## 5. The conjecture
Fix k ≥ 1, L = ⌊log₂ k⌋, so 2^L ≤ k < 2^(L+1).

**It occurs there.** Take N = 2^(L+1) and r = k−1. Then r < N−1, so the middle of row N+k−1 = A206332(k) is nonempty and equals 2^k.

**Not earlier.** Show by strong induction on n: if row n contains 2^k then n ≥ A206332(k).
Row 0 holds only 1. For n ≥ 1 write n = N + r as above.
- If 2^k is in a copy of row r, then r ≥ A206332(k) by induction, and n > r.
- If it is in the middle, then r + 1 = k and the middle is nonempty, so k ≤ N−1. Hence N ≥ 2^(L+1), and
  n = N + k − 1 ≥ A206332(k). ∎

## Remark
Schott's comment on the entry (row 2^m − 1 is a string of 2^m ones, then 2^(2^m−1) appears once at row 2^(m+1) − 2) is Section 3 plus
the case r = N−2 of Section 2. The entry gives it with a picture for m = 3 and no proof; nothing here relies on it.
