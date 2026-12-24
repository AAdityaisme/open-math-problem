# Proof: reflection symmetry of A356326

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Write F for the Fibonacci numbers, and w(i) = F(−i), so w(i) = F(i) for odd i and w(i) = −F(i) for even i.
A *representation* of an integer v is a finite set S of indices i ≥ 1, no two consecutive, with v = Σ_{i∈S} w(i).
Every integer has exactly one (Bunder, Fib. Quart. 30.2 (1992), 111–115; reproved below). Call it rep(v).
Then a(n) = Σ w(i) over i ∈ rep(n) ∩ rep(−n).

**Claim.** a(F(k)+m) = a(F(k+1)−m) for all k ≥ 0 and 0 ≤ m ≤ F(k+1)−F(k).

## 1. Which integers use only indices ≤ k

Let I_k = [1−F(k+1), F(k)] for k even and I_k = [1−F(k), F(k+1)] for k odd.

**Lemma 1.** Representations with all indices ≤ k give exactly the integers in I_k, each once.

Induct on k. I_0 = {0} and I_1 = {0, 1} are clear. If k+2 is in S, then k+1 is not, so the rest of S has indices ≤ k and
v ∈ I_k + w(k+2). If k+2 is not in S, then v ∈ I_{k+1}. These two integer intervals are disjoint and their union is I_{k+2}:

- k even: I_{k+1} = [1−F(k+1), F(k+2)] and I_k − F(k+2) = [1−F(k+3), −F(k+1)].
- k odd: I_{k+1} = [1−F(k+2), F(k+1)] and I_k + F(k+2) = [1+F(k+1), F(k+3)]. ∎

Every integer lies in some I_k, so rep(v) exists and is unique. Also, v has top index K exactly when v ∈ I_K \ I_{K−1}:

- K odd: F(K−1) < v ≤ F(K+1).
- K even: 1−F(K+1) ≤ v ≤ −F(K−1).

## 2. The swap

Put N = F(K+2) − n. Since F(K+2) = F(K)+F(K+1), the map n ↦ N reverses the interval [F(K), F(K+1)].

**Lemma 2.** Let K ≥ 1.

- K odd, F(K) ≤ n ≤ F(K+1): rep(−N) is rep(n) with its top index K replaced by K+1.
- K even, F(K) < n < F(K+1): rep(N) is rep(−n) with its top index K replaced by K+1.

*Proof.* K odd: n > F(K−1), so rep(n) = R ∪ {K} with R ⊆ [1, K−2]. Then R ∪ {K+1} has no consecutive indices, and its
value is n − F(K) − F(K+1) = −N. K even: −n lies in [1−F(K+1), −F(K−1)], so rep(−n) = R ∪ {K} with R ⊆ [1, K−2], and
R ∪ {K+1} has value −n + F(K) + F(K+1) = N. Uniqueness finishes both. ∎

## 3. The claim

Take k = K ≥ 1, n = F(K)+m and N = F(K+1)−m, so n + N = F(K+2).

**K odd.** Lemma 2 applies to n and to N. So rep(n) = R ∪ {K} and rep(−N) = R ∪ {K+1}, while rep(N) = R' ∪ {K} and
rep(−n) = R' ∪ {K+1}. Hence rep(n) ∩ rep(−n) = R ∩ R' = rep(N) ∩ rep(−N), and a(n) = a(N).

**K even, 0 < m < F(K+1)−F(K).** The same, with the roles of v and −v exchanged.

**Endpoints.** For m = 0 or m = F(K+1)−F(K), and for k = 0 (where m ∈ {0, 1}), both arguments are Fibonacci numbers,
and a(F(j)) = 0 for every j:

- j = 0: rep(0) is empty.
- j odd: rep(F(j)) = {j}, and −F(j) has top index j+1, so it does not use j.
- j even: rep(−F(j)) = {j}, and F(j) ∈ I_{j−1}, so it uses only indices < j. ∎

The common *index sets* agree, which is slightly stronger than equality of the values.
