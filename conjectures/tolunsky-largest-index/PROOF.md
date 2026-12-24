# A367039: the distinct values are A085262

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

a(1) = 0, a(2) = 1, and for n ≥ 3, a(n) is the largest index j < n with j ≠ i ± a(i) for all i < n.
Call j *hit* if j = i ± a(i) for some earlier i. Let V be the set of nonzero values of a.

**Theorem.** V, listed in increasing order, is A085262. Moreover A085262(1) = 1 and, for k ≥ 1,

    A085262(k+1) = k + ⌈k⌉,   where ⌈k⌉ = min{v ∈ V : v ≥ k}.        (*)

## 1. The rule simplifies
**Claim.** For n ≥ 2: a(n+1) = n if n is not of the form i + a(i), and a(n+1) = a(n) otherwise.
Also a(m) < m, a is nondecreasing, and a(a(m)+1) = a(m) for m ≥ 2.

Induct on n.
- *n is not some i + a(i).* It is not i − a(i) with i ≤ n either: for i ≥ 2 that is less than n, and for i = 1 it
  is 1. So n is free, and it is the largest candidate.
- *n = i + a(i) for some i.* Then n ≥ 3 (1 + a(1) = 1 and 2 + a(2) = 3), and n is hit, so a(n+1) is the largest free index below n. That is a(n), unless step n
  itself hits a(n), i.e. n ± a(n) = a(n), i.e. n = 2a(n). But 2v, with v = a(n), is never i + a(i) for i ≤ n:
  if i ≤ v then a(i) < i ≤ v, so i + a(i) < 2v; if i > v then a(i) ≥ a(v+1) = v, so i + a(i) > 2v. Contradiction.

The three extra properties pass to n+1 in both cases.

**Consequences.** For v ≥ 1, v ∈ V iff a(v+1) = v. For v ≥ 2, v ∈ V iff v is not of the form i + a(i).
Also 1 ∈ V, and v ∈ V implies 2v ∈ V (same two cases as above). So V contains every power of 2, V is infinite, and
⌈k⌉ exists.

## 2. The formula (*)
The numbers k + ⌈k⌉ (k ≥ 1) are strictly increasing. They are exactly V \ {1}:
- *k + ⌈k⌉ ∈ V.* Let u = ⌈k⌉ and suppose k + u = i + a(i). If i ≤ u, then a(i) < u, so a(i) < k by minimality of u,
  and i + a(i) < k + u. If i > u, then a(i) ≥ a(u+1) = u ≥ k, and i + a(i) > k + u. Contradiction.
- *Every m ≥ 2 in V has this form.* Let i be the largest index with i + a(i) < m (i = 1 qualifies), and k = m − i.
  Then a(i) < k. As m ∈ V, m ≠ i + 1 + a(i+1), so a(i+1) ≥ k. The value changed, so a(i+1) = i by step 1. Hence i ∈ V
  and i ≥ k. No v ∈ V has k ≤ v < i, since then a(i) ≥ a(v+1) = v ≥ k. So ⌈k⌉ = i and m = k + ⌈k⌉.

This is a Lambek–Moser style pair of complementary sequences: n + a(n) and k + ⌈k⌉.

## 3. Hanna's recursion
Hanna defines c = A085246 and B = A085262 together: c(1) = 1, B(1) = 1, B(2) = 2, c(B(n+1)) = c(n) + 1, c = 0 off the
range of B, and B(n+2) = B(n+1) + c(n) + 1. This determines both sequences (strong induction, using B(j) ≥ j).

Take B(1) = 1, B(k+1) = k + ⌈k⌉ and c(n) = ⌈n+1⌉ − ⌈n⌉. They satisfy the definition:
- B(n+2) − B(n+1) = 1 + ⌈n+1⌉ − ⌈n⌉ = c(n) + 1.
- If n ∉ V, then ⌈n+1⌉ = ⌈n⌉, so c(n) = 0. If n ∈ V, c(n) is the gap from n to the next member of V, so c(n) ≥ 1.
  Hence the nonzero terms of c sit exactly at V, the range of B.
- By step 2 the member of V after B(n+1) is B(n+2), so c(B(n+1)) = B(n+2) − B(n+1) = c(n) + 1. And c(1) = 2 − 1 = 1.
- B(2^(n−1) + 1) = 2^(n−1) + 2^(n−1) = 2^n, since 2^(n−1) ∈ V. In particular B(2) = 2.

So B = A085262, and B lists V in increasing order. ∎
