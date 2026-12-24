# A361172: first occurrences sit at A060432

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Theorem.** In A361172, the value n first occurs at index A060432(n) = L(1) + … + L(n), where L = A002024
(k appears k times). So the increasing list of first-occurrence indices is exactly A060432.

## The shape
Cut the sequence before each 1:

    1 | 1 2 | 1 3 | 1 2 4 | 1 3 5 | 1 2 6 | 1 3 4 7 | 1 2 5 8 | 1 3 6 9 | 1 2 4 10 | 1 3 5 7 11 | …

Let T(j) = j(j−1)/2 and split the positive integers into groups G_j = {T(j)+1, …, T(j)+j}, so |G_j| = j:
{1}, {2,3}, {4,5,6}, {7,8,9,10}, …

**Claim.** Row r has one entry in column j for each j with T(j) < r. That entry e(r,j) is the member of G_j
congruent to r mod j. (G_j is j consecutive integers, so it is unique. It is at most r, because T(j) < r.)

The number of j ≥ 1 with T(j) < r is L(r) = floor(sqrt(2r) + 1/2), since
j ≤ sqrt(2r) + 1/2 ⇔ (j − 1/2)² ≤ 2r ⇔ j(j−1) < 2r. So row r ends at index A060432(r).

## Proof of the claim (induction along the sequence)
**End of a row.** Let G_l be the group containing r. It is the last column of row r, and its entry is r itself.
Every entry of an earlier row r' is ≤ r' < r, and the other entries of row r lie in earlier groups. So r is a first
occurrence, and the next term is 1, which starts row r+1. (Row 1 is the given a(1) = 1.)

**Inside a row.** Let x = e(r,i) with T(i+1) < r, so row r has a column i+1.
- *Previous occurrence.* x occurs only in column i, in rows ≡ r mod i. As x ≤ T(i+1) < r and x ≡ r mod i, we have
  r−i ≥ x > T(i), so row r−i does contain x, and that is the most recent earlier occurrence.
- *Window.* It runs from (row r−i, column i) to (row r, column i). Let t = e(r,i+1).
- *t is missing.* t occurs only in column i+1, in rows ≡ r mod (i+1). The window meets column i+1 only in rows
  r−i, …, r−1, and none of these is ≡ r mod (i+1).
- *Every u < t is present.* If u is in G_j with j ≤ i, one of the j rows r−j+1, …, r is ≡ u mod j. That row is
  ≥ u > T(j), so it contains u, and it lies in the window. If u is in G_{i+1}, take row r−(t−u). Here 1 ≤ t−u ≤ i,
  the row is ≡ u mod (i+1), and it is ≥ u because t ≤ r. So it contains u inside the window.

Hence the next term is t = e(r,i+1). ∎

**Conclusion.** Row r ends with the first occurrence of r, at index L(1) + … + L(r) = A060432(r). Every other entry
v of row r satisfies v < r, so it has already appeared at the end of row v. ∎

The claim also gives a closed form for the whole sequence:
a(A060432(r−1) + j) = T(j) + 1 + ((r − T(j) − 1) mod j) for 1 ≤ j ≤ L(r).
