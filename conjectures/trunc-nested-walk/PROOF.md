# A073720 (Cloitre): proof

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

b(1) = 1, b(k+1) = b(k) − k·trunc(k/b(k) + 1); a(n) = successive absolute values taken by b.

**Start.** By direct computation b(1..4) = 1, −1, 1, −11.

**Block lemma.** Let m ≥ 1 and suppose b(s) = −m for some 1 ≤ s ≤ 2m. Then b(k) = −m for s ≤ k ≤ 2m, and b(2m+1) = +m.
- For 1 ≤ k < 2m the argument of trunc is 1 − k/m, which lies in (−1, 1), so trunc gives 0 and b does not move.
- At k = 2m the argument is −1, so b(2m+1) = −m + 2m = m.

**Jump.** If m > 1 and b(2m+1) = m, the argument at k = 2m+1 is 3 + 1/m, in (3, 4), so trunc gives 3 and
b(2m+2) = m − 3(2m+1) = −(5m+3).

**Induction.** Put c₀ = 11, c_{i+1} = 5c_i + 3, so 4c_i + 3 = 47·5^i. Since 2c_i + 2 ≤ 2c_{i+1}, the block lemma applies again after
each jump. Block 0 occupies 4 ≤ k ≤ 23 and block i+1 occupies 2c_i + 2 ≤ k ≤ 2c_{i+1} + 1. On block i, b = −c_i except at its last index 2c_i + 1, where b = +c_i.

**a(n).** The values |b| are 1 for k ≤ 3 and c_i on block i, strictly increasing in i. Hence a(1) = 1 and
a(n) = c_{n−2} = (47·5^{n−2} − 3)/4 for n > 1. The block ranges are exactly 2a(n−1)+1 < k < 2a(n)+1 (value −a(n)) and k = 2a(n)+1
(value +a(n)); for n = 2 this uses 2a(1)+1 = 3. ∎

**Barker's g.f.** (x−1)(5x−1) = 1 − 6x + 5x², and a(n) − 6a(n−1) + 5a(n−2) = 0 for n ≥ 4 by the recurrence for c. The coefficients of
x, x², x³ are 1, 11−6 = 5, 58−66+5 = −3, which is −x(3x² − 5x − 1). ∎
