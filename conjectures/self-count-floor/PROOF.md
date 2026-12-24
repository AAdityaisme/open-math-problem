# A268696 and A329981: proof

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Both are x(1) = init, x(n+1) = ⌊m/d⌋, m = number of occurrences of x(n) in x(1..n), with (init, d) = (1, 2) and (0, 3).
The state after n terms is the current term plus the occurrence count of every value. If the current term is A with count m, the next is ⌊m/d⌋.
Index zeros by N = number of earlier zeros. The proof gives the exact counts at the N-th zero and shows one sweep carries them to N+1.

## A268696 (d = 2)

**Counts just before the zero with N earlier zeros (N ≥ 2; the Lean induction starts at N = 6).**
C(0) = N, C(1) = 2N, C(v) = 2(N−v) for 2 ≤ v < N/2, C(v) = 2(N−v) − 1 for N/2 ≤ v ≤ N−2, C(N−1) = 2, C(N) = 1, else 0.

**Sweep.**
- N = 2m: 0, m, m, m, then (m+j, m−j) twice for j = 1..m−2, then N−1, 1, N, 1, N+1, and 0 again. Length 2N+1.
- N = 2m+1: 0, then (m+1+j, m−j) twice for j = 0..m−2, then N−1, 1, N, 1, N+1, and 0 again. Length 2N.

Each step is the count rule. For example, N = 2m, before pair j: value h = m+j has count 2(m−j)−1, so its two visits give ⌊2(m−j)/2⌋ =
⌊(2(m−j)+1)/2⌋ = m−j; value l = m−j has count 2(m+j), so its two visits give m+j and then m+j+1. Adding the visits to C_N gives C_{N+1}.

**Zero positions.** P(0) = 2, P(1) = 3, P(N) = N² + 5 − ⌊N/2⌋ for N ≥ 2. (N = 6 is position 38, by finite computation; then add the lengths.)

**Bounds.** In sweep N ≥ 6 every term is at most N−1, except N at position P(N+1)−3 and N+1 at position P(N+1)−1.
- (N−1)² ≤ P(N), and N² ≤ P(N+1)−3, so those terms satisfy a(n)² ≤ n.
- At n = P(N+1)−1 = (N+1)² + 4 − ⌊(N+1)/2⌋ the term is N+1. Its square is ≤ n iff ⌊(N+1)/2⌋ ≤ 4, i.e. N ≤ 8. For N ≥ 9,
  N² < n < (N+1)², so a(n) = ⌈√n⌉ = ⌊√n⌋ + 1.

So the floor bound fails exactly at P(M)−1 for M ≥ 10: 99 for M = 10, and for M = k+11 it is k² + 22k + 120 − ⌈k/2⌉ = (k² + ⌊k/2⌋) + 21k + 120
= A035608(k) + 21k + 120. The ceiling bound always holds. Positions n ≤ 38 are a finite check. The zeros are P(0..9) = 2, 3, 8, 13, 19, 28, 38, 51, 65, 82
and then S+1. The gaps of S are 2M + [M even], M ≥ 10, so its second differences are 1, 3, 1, 3, … ∎

## A329981 (d = 3)

**Counts just before the zero with N earlier zeros.**
C(0) = N, C(v) = 3⌊(N−v)/2⌋ for 1 ≤ v and 3v+2 ≤ N, C(v) = 3(N−2v) − 4 above that while 2v+1 < N, C(v) = 1 if 2v+1 = N, else 0.

**Sweep.** Let h₀ = ⌊(N+1)/3⌋. The sweep visits pairs (h, l), each three times (h,l,h,l,h,l), with 2h + l = N−1, for h = h₀, h₀+1, …, ⌊(N−2)/2⌋,
so l falls by 2 to 1 or 2. Then comes one last value h = ⌊N/2⌋, whose count is 1 or 2, so the next term is 0. When N ≡ 1 (mod 3), h₀ = l
and the first group is h₀ four times instead of six terms. Reasons: h has count 3l − 1 before its visits, so the visits give l, l, l;
l has count 3h, so the visits give h, h, h+1. Adding visits to C_N gives C_{N+1}.

**Gap between consecutive zeros.** g(N) = 6(⌊(N−2)/2⌋ + 1 − ⌊(N+1)/3⌋) + (0 if N ≡ 1 mod 3, else 2), for N ≥ 2. (N ≥ 6 by the sweep, 2..5 by computation.)
Then g(N+6) = g(N) + 6, so g(N+1) − g(N) has period 6: from the third second difference on it is 0, 4, −4, 6, −2, 2 repeated. ∎


> **Referee FIX (codex, 2026-12-22), prose only:** the written sweep argument holds for N >= 6; start it at position 15 with counts (6,6,2). The Lean proof covers every N. Details in REFEREE.md. The Lean statements are unaffected.
