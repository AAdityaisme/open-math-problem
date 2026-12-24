# The base-7 Kaprekar fixed points are counted by A008722

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Theorem.** For every n ≥ 0, the number of (n+11)-digit fixed points of the base-7 Kaprekar map A165071 is the
coefficient of x^n in 1/((1−x²)²(1−x⁹)).

## 1. From digits to difference counts
Take x > 0 with N base-7 digits, k_i of them equal to i. Put T(a) = k_a + … + k_6 and B(a) = k_0 + … + k_a.
Pair the j-th largest digit with the j-th smallest and let d_1 ≥ d_2 ≥ … be the differences. Let M_v be the number of
pairs with difference ≥ v, p = M_1, and m_v = M_v − M_{v+1} (M_7 = 0). For v ≥ 1,

(1)  M_v = max over a = v..6 of min(T(a), B(a−v)),

because the j-th pair has difference ≥ v exactly when, for some a, at least j digits are ≥ a and at least j are ≤ a−v.

If p = 0 all digits are equal and x maps to 0. Otherwise let u = d_1 and w = d_p (largest and smallest positive
difference). Subtracting with borrows gives, from the top,

    d_1, …, d_{p−1}, d_p − 1,  6, …, 6 (N − 2p times),  6 − d_p, …, 6 − d_2, 7 − d_1.

So x is a fixed point iff these are its digits, which forces, for v = 0..6 (with m_0 = 0),

(2)  k_v = m_v + m_{6−v} + (N−2p)[v=6] + [u=7−v] − [u=6−v] + [w=v+1] − [w=v].

The digit string depends only on the counts k. So fixed points correspond one to one to vectors k with p > 0 that
satisfy (1) and (2) (the top digit is u when p > 1, checked in section 4 for the solutions).
Also u = (largest digit) − (smallest digit).

## 2. Every case except u = 6, w = 1 is impossible
**u = 6, w ≥ 2.** (2) gives k_0 = m_6 − 1, but m_6 = M_6 = min(k_6, k_0) ≤ k_0.

**u ≤ 5, w = 1.** Then m_6 = 0 and k_0 = 1, so the largest digit is u ≤ 5 and k_6 = 0. By (2) for v = 6, N = 2p and
u ≠ 1. Then k_5 = m_1 + m_5 + [u=2] ≥ 1, so u = 5. Now (2) reads k_1 = m_1+m_5−2, k_2 = m_2+m_4+1, k_3 = 2m_3,
k_4 = m_2+m_4, k_5 = m_1+m_5. From (1), step by step:
- M_5 = min(k_5, k_0) = 1, so m_5 = 1, k_1 = m_1−1, k_5 = m_1+1.
- M_4 = m_1, so m_4 = m_1−1. M_3 = m_1+1, so m_3 = 1 and k_3 = 2.
- M_2 = m_1+m_2+m_4+1 = 2m_1+m_2, so m_2 = M_2 − M_3 = m_1+m_2−1 and m_1 = 1.

So k = (1, 0, m_2+1, 2, m_2, 2, 0), N = 2m_2+6 and p = m_2+3. But (1) gives M_1 ≤ m_2+2. Contradiction.

**u = 5, w ≥ 2.** Here m_1 = m_6 = 0 and k_0 = 0, so the digits run from 1 to 6. With s = m_5 = min(k_1, k_6) ≥ 1, (2)
gives k_1 = s − 1 + [w=2], so w = 2 and k_1 = s. The rest is k_2 = k_4 = m_2+m_4, k_3 = 2m_3, k_5 = s, k_6 = N−2p, hence
p = s + k_2 + m_3; and k_2 ≥ m_2 ≥ 1. As m_1 = 0, M_2 = p too.
- *m_3 > 0.* The term a = 4 of M_1 is min(k_2+s+k_6, s+k_2+2m_3) ≤ p, so k_6 ≤ m_3. Every term of M_2 is then at most
  s, s+k_2, s+m_3 or m_3, all less than p. Contradiction.
- *m_3 = 0.* M_3 = M_4 = p − m_2 < s+k_2. The term a = 5 of M_3 is min(s+k_6, s+k_2), so M_3 ≥ s+k_6. But
  M_4 ≤ max(s, k_6) < s+k_6. Contradiction.

**u = 4, w ≥ 2.** Here m_1 = m_5 = m_6 = 0, k_0 = 0, k_1 = [w=2], k_5 = 0. If w = 2 the digits run from 1 to 5, but
k_5 = 0. So w ≥ 3, m_2 = 0, and the digits run from 2 to 6. With s = m_4 = min(k_2, k_6) ≥ 1, k_2 = s − 1 + [w=3], so
w = 3, k_2 = s, k_3 = 2m_3, k_4 = s, p = s+m_3 and m_3 ≥ 1. Since M_3 = p > s, and the only term of M_3 above s is
at most k_6, we get k_6 ≥ s+m_3. Then the term a = 4 of M_1 is min(s+k_6, s+2m_3) > s+m_3 = p. Contradiction.

**u = 3, w ≥ 2.** Here m_1 = m_4 = m_5 = m_6 = 0, k_0 = 0, k_1 = [w=2], k_5 = 0. If w = 3 the smallest digit is 2
(k_2 = 1), so the largest is 5, but k_5 = 0. If w = 2 the digits run from 1 to 4, so k_6 = N−2p = 0, and
m_3 = min(k_1, k_4) = 1, giving k = (0, 1, m_2−1, 1, m_2+1, 0, 0) and p = m_2+1. But M_2 ≤ max(1, m_2) = m_2 < p, while
m_1 = 0 needs M_2 = p. Contradiction.

**u = w = 2.** k_1 = 1 and k_5 = 1, so the range is at least 4. Contradiction.

## 3. The case u = 6, w = 1
(2) reads k_0 = m_6, k_1 = k_5 = m_1+m_5, k_2 = k_4 = m_2+m_4, k_3 = 2m_3, k_6 = m_6 + (N−2p). Here m_1, m_6 ≥ 1.
- k_0 ≤ k_6, so M_5 = min(k_6, k_0+k_1) and m_5 = min(k_6−k_0, k_1). As m_1 ≥ 1, m_5 < k_1, so m_5 = k_6−k_0 = N−2p.
- M_4 = k_0+k_1, so m_4 = k_0+k_1−k_6 = k_1−m_5 = m_1.
- M_3 = min(k_1+k_6, k_0+k_1+k_2), so m_3 = min(m_5, k_2).
- N = 2k_0+2k_1+2k_2+k_3+m_5 and 2p = N−m_5, so p = k_0+k_1+k_2+m_3. Also (1) gives
  M_1 = min(k_0+k_1+k_2+m_5, k_0+k_1+k_2+k_3), so m_3 = min(m_5, 2m_3).

If m_5 > k_2, then m_3 = k_2 ≥ m_4 = m_1 ≥ 1, and min(m_5, 2k_2) > k_2 = m_3, a contradiction. So m_5 ≤ k_2, m_3 = m_5,
M_2 = k_0+k_1+k_2, and m_1 = M_1 − M_2 = m_3. Therefore m_1 = m_3 = m_4 = m_5. Call this c+1, and put m_6 = a+1,
m_2 = b, with a, b, c ≥ 0:

(3)  k = (a+1, 2c+2, b+c+1, 2c+2, b+c+1, 2c+2, a+c+2),  N = 2a + 2b + 9c + 11.

## 4. All of these occur
For k as in (3), formula (1) gives M_1..M_6 = a+b+4c+5, a+b+3c+4, a+3c+4, a+2c+3, a+c+2, a+1. So u = 6, w = 1 and
N−2p = c+1, and (2) returns k. The digit string built from k therefore has counts k and is fixed, and its top digit is 6,
so it really has N digits. Different (a, b, c) give different k_0, k_1, k_2, hence different numbers.

This half is known: (3) is Kay and Downes-Ward's formula (28) with r = 3 and q = 1.

## 5. Counting
(n+11)-digit fixed points ↔ triples a, b, c ≥ 0 with 2a + 2b + 9c = n, and the number of those is the coefficient of
x^n in 1/((1−x²)(1−x²)(1−x⁹)). ∎

## Relation to earlier work
The method is not new. Lapenta, Ludington and Prichett (Crelle 310, 1979) set up difference counters and equations of the
type (2), solve the case d_1 = 1 (their numbering, smallest difference 1), and remark that for small bases all
self-producing integers can be determined this way. Myers (SeqFan, May 2013) notes that in any base the fixed points fall
into finitely many types given by linear equations and inequalities. What is added here is carrying this out for base 7.
