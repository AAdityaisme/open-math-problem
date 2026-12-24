# A309252: proof of Robert Israel's conjecture

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

a(1) = 1, a(2) = 2, and for n ≥ 2, a(n+1) is the least k with neither k nor |k − a(n)| in S_n = {a(1), …, a(n)}.

**Theorem.** For n ≥ 1, a(n+1) = a(n) + 3 if and only if n ≠ 1 and n is not of the form 7·2^k − 3 (k ≥ 0).

**Invariant.** For each n ≥ 2 there is M = 7·2^k with M/2 − 2 ≤ n ≤ M − 3 such that, writing t = a(n):

1. t = 3n + 3 − M, so t ≡ 2M (mod 3) and t ≤ 2M − 6;
2. S_n = {x ≤ t : x ≡ 2M (mod 3)} ∪ {x ≤ M − 6 : x ≡ M (mod 3)}.

M is never divisible by 3, so S_n has no multiples of 3 (in particular 0 ∉ S_n), and it contains 1 and 2.

**Base.** n = 2, M = 7: t = 2, S_2 = {2} ∪ {1}.

**Which k < t + 3 are allowed?** Assume k ∉ S_n.

- k > t: then k − t is 1 or 2, which is in S_n. Not allowed.
- k ≤ t, k ≡ 0 (mod 3): t − k ≡ t ≡ 2M and t − k ≤ t, so t − k ∈ S_n. Not allowed.
- k ≤ t, k ≡ 2M: k ∈ S_n already.
- k ≤ t, k ≡ M: since k ∉ S_n, k ≥ M − 3. Also t − k ≡ 2M − M = M, so t − k ∉ S_n only if t − k ≥ M − 3.
  Both hold only if t ≥ 2M − 6, i.e. t = 2M − 6 and k = M − 3.

**Inside a block, n < M − 3.** Then t < 2M − 6, so no k < t + 3 is allowed. k = t + 3 is allowed: it is ≡ 2M and
exceeds t, and the difference 3 is a multiple of 3. So a(n+1) = t + 3 and the invariant holds with the same M.

**End of a block, n = M − 3.** Then t = 2M − 6, and k = M − 3 is allowed (k = t − k = M − 3 ∉ S_n) and is the only
allowed number below t + 3. So a(n+1) = M − 3 = t/2, which is not t + 3. With M' = 2M: 3(n+1) + 3 − M' = M − 3;
2M' ≡ M and M' ≡ 2M (mod 3), so the two classes swap roles: class M is now filled up to M − 3 = a(n+1) and class 2M
up to 2M − 6 = M' − 6. The invariant holds with M'. ∎

**The exceptions.** A block ends exactly at n = M − 3 = 7·2^k − 3, and n = 1 is an exception because a(2) = a(1) + 1.

**Consequences.** For 7·2^k/2 − 2 ≤ n ≤ 7·2^k − 3 with n ≥ 2, a(n) = 3n + 3 − 7·2^k; and a(n) is never a multiple of 3.
