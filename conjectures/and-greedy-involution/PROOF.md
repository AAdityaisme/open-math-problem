# A238757 and A238758 are self-inverse permutations

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.
Updated: 2026-12-23

Let R be a relation on the positive integers. Assume:
- (S) R is symmetric.
- (I) Every n has infinitely many m with R(n,m).

**Theorem.** There is exactly one lexicographically earliest sequence a of distinct positive integers with R(n,a(n)) for all n.
It satisfies a(a(n)) = n, so it is a permutation.

**Greedy form.** By (I), the rule "a(n) = least m not in {a(1),…,a(n-1)} with R(n,m)" never gets stuck. Its output a is injective.
If b is another valid sequence and n is the first index where they differ, then b(n) was a candidate at step n, so a(n) < b(n).
Hence a is the lexicographically earliest sequence, and it is the only one.

**Involution.** Suppose some pair (i, a(i)) has a(a(i)) ≠ i. Among all such bad pairs take one with N = max(i, a(i)) minimal, and put
j = a(i). So (M): every pair (k, a(k)) with both entries below N has a(a(k)) = k. If i = j then a(j) = i, so i ≠ j.

*Case 1: i < j = N, so a(i) = N.*
1. i is free at step N. If a(k) = i with k < N, then (M) gives a(i) = k < N, contradicting a(i) = N.
2. R(N,i) holds by symmetry, so a(N) ≤ i. The pair is bad, so m := a(N) < i.
3. At step m, N is still free, because N is used at step i > m. R(m,N) holds by symmetry, so a(m) ≤ N. Since m ≠ i, a(m) ≠ N. So a(m) < N.
4. By (M), a(a(m)) = m = a(N). Injectivity gives a(m) = N, a contradiction.

*Case 2: j < i = N, so a(N) = j.*
1. N is free at step j. If a(k) = N with k < j, then Case 1 shows (k,N) is not bad, so a(N) = k ≠ j, a contradiction.
2. R(j,N) holds by symmetry, so a(j) ≤ N. The pair is bad, so a(j) < N.
3. By (M), a(a(j)) = j = a(N). Injectivity gives a(j) = N, a contradiction.

So a(a(n)) = n for all n. An involution is a bijection. ∎

**The two entries.** Both relations are symmetric because AND is commutative. For (I), fix n and take any t with 2^t > n.
- A238757: n AND 2^t = 0, so m = 2^t works.
- A238758: let 2^k be a binary digit of n. Then n AND (2^t + 2^k) = 2^k, so m = 2^t + 2^k works. ∎

Binary digits are used only to show the greedy rule never gets stuck.
