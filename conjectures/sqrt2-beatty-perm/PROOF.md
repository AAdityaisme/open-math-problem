# Proof of Hasler's conjecture on A355506

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.
Updated: 2026-12-23

**Notation.** a = A355506: a(n) is the least positive integer not used before such that a(m) = a(n)+1 implies
|m − n| ≥ a(n). When a(n) is chosen, two earlier values can block a candidate k:
k+1 at distance < k, or k−1 at distance < k−1.
Write w = A136119 and u = A184119 (offset 1).

**Theorem.** a(1) = 1, a(2) = 2, and for every i ≥ 2: a(w_i) = 2i and a(u_i) = 2i − 1.

Since w and u are increasing and together hit every positive integer once, this says exactly that, apart from the
initial 1 and 2, the evens occur in order at the indices A136119 and the odds in order at the indices A184119.

## 1. The facts used about w and u
1. w_i is the least positive integer not in {w_1..w_{i−1}, u_1..u_{i−1}}, and u_i = w_i + 2i − 1.
2. w is increasing; u_{i+1} ≥ u_i + 3; w and u partition the positive integers.
3. w_{i+1} ≤ w_i + 2.
4. w_1 = 1, u_1 = 2, w_2 = 3.

*(1)* is Kimberling's comment on A136119 (2011). Proof from the deletion definition: let L_n be the list after step n,
with L_0 the positive integers. Step n deletes the term at position n + L_{n−1}(n), which is beyond position n, so the
first n terms are final and L_{n−1}(n) = w_n. By induction, L_n(k) = k + n for k ≥ n + w_n: all deletions so far were
at earlier positions, because n + w_n increases. So step n deletes the value (n + w_n) + (n − 1) = w_n + 2n − 1. The
deleted values are therefore exactly the numbers w_n + 2n − 1. That is the complement u, in increasing order. The list
L_{n−1} is the positive integers without u_1..u_{n−1}, so its n-th term w_n is the least integer missing from
{w_1..w_{n−1}, u_1..u_{n−1}}.

*(2)* The least-missing rule makes w increasing. Then u_{i+1} − u_i = (w_{i+1} − w_i) + 2 ≥ 3. A value w_i = u_j is
impossible for j < i by the rule, and for j ≥ i because u_j > w_j ≥ w_i. Everything is covered because w_i ≥ i.

*(3)* If w_{i+1} ≥ w_i + 3, then w_i + 1 and w_i + 2 are both terms of u, contradicting the gap of at least 3.

## 2. The induction
Assume the theorem at all indices below n. Direct check: a(1) = 1, and a(2) = 2. Let n ≥ 3.

**Case n = w_i, i ≥ 2. Claim a(n) = 2i.**
The values used so far are 1, 2, the evens 2j with 2 ≤ j < i, and the odds 2j − 1 with u_j < n (these have j < i,
since u_j > w_j).

- *2i is allowed.* It is unused, and so are both neighbours: 2i − 1 sits at u_i > n, and 2i + 1 at u_{i+1} > n.
- *Everything smaller fails.* Smaller evens, and 1, are used. Take an odd 2j − 1 with 2 ≤ j ≤ i.
  - j < i and u_j < n: used.
  - j < i and u_j > n: the value 2j sits at w_j, at distance n − w_j < u_j − w_j = 2j − 1. Blocked.
    (u_j = n is impossible, since n is a term of w.)
  - j = i: the value 2i − 2 sits at w_{i−1}, or at index 2 when i = 2. By fact 3 the distance is at most 2 when
    i ≥ 3, and it is 1 when i = 2. Both are less than 2i − 2. Blocked.

**Case n = u_i, i ≥ 2. Claim a(n) = 2i − 1.**

- *2i − 1 is allowed.* It is unused. The value 2i sits at w_i, at distance exactly u_i − w_i = 2i − 1, which is
  enough. The value 2i − 2 sits at w_{i−1} < w_i (or at index 2 with n = u_2 = 6), at distance at least 2i − 2.
- *Everything smaller is used.* 1 and 2 are used; 2j with 2 ≤ j < i sits at w_j < n; 2j − 1 with 2 ≤ j < i sits at
  u_j < n. ∎

**Mechanism.** The number 2i − 1 has to wait exactly 2i − 1 steps after 2i is placed, and u_i − w_i = 2i − 1 is the
rule that defines this pair of sequences. No floor function or √2 is needed; √2 enters only through the known closed
forms of A136119 and A184119.
