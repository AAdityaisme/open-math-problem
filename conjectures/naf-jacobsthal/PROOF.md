# |a(n) − n| is always a Jacobsthal number (A377980)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Notation.** neg(n) = A184616(n). J₀, J₁, … = 0, 1, 1, 3, 5, 11, … (A001045). M_k = ⌊(2^k − 1)/3⌋, so
3M_k is 2^k − 1 or 2^k − 2, and J_{k+1} = 2M_k + 1. M_k is the largest integer whose NAF uses only bits
below k − 1. "n has digit k" means that bit k of neg(n) is 1, i.e. the NAF of n has −1 at place k.

**The sequence in one line.** Read left to right. At a block start s: if neg(s) = 0, then a(s) = s.
Otherwise let k be the top bit of neg(s) and J = J_{k+1}; a swaps the blocks [s, s+J) and [s+J, s+2J).

## Lemma 1 (digits are intervals)
n has digit j iff n lies within M_j of 3·2^j modulo 2^(j+2).

*Proof.* Induct on j. For j = 0 this says n ≡ 3 (mod 4). For the step, digit j+1 of n is digit j of
n' = (n+1)/2 if n ≡ 3 (mod 4), and of n' = ⌊n/2⌋ otherwise. M_{j+1} is 2M_j or 2M_j + 1, according to
whether 3M_j is 2^j − 1 or 2^j − 2. Checking the interval endpoints and their parity gives the claim. ∎

## Lemma 2 (the shift J_{k+1} clears every digit j ≤ k)
If j ≤ k and n has digit j, then n + J_{k+1} does not.

*Proof.* If both had it, then J_{k+1} = 2^(j+2)·t + δ with |δ| ≤ 2M_j, so 3|δ| ≤ 2^(j+1) − 2. Also
3J_{k+1} = 2^(k+1) ± 1, so 3δ ≡ 2^(k+1) ± 1 (mod 2^(j+2)). For j < k this is ±1, which forces 3δ = ±1,
impossible. For j = k it is 2^(j+1) ± 1, which forces |3δ| ≥ 2^(j+1) − 1, impossible. ∎

## Lemma 3 (high digits are locally constant)
Let 2^(k+2) | T and j > k. All x with |x − T| ≤ M_{k+2} agree on digit j.

*Proof.* Say T + v has digit j, with T + v = 2^(j+2)q + 3·2^j + x and |x| ≤ M_j. For j = k+1, x − v would be
an odd multiple of 2^j, but |x − v| ≤ M_j + M_{j+1} = 2^j − 1. For j ≥ k+2, x − v is a multiple u·2^(k+2),
and |x − v| ≤ M_j + M_{k+2} gives 3|u| ≤ 2^(j−k−2). Equality fails because 3 does not divide a power of 2.
So 3|u| + 1 ≤ 2^(j−k−2), which gives |u|·2^(k+2) + M_{k+2} ≤ M_j. Hence every T + v' with |v'| ≤ M_{k+2} has
digit j. ∎

## Theorem
Call s *good* if a restricts to an involution of [0, s) with all displacements Jacobsthal, and neg(s) = 0 or
neg(s − 1) = 0. Then 0 is good, and every good s has a larger good s'.

*Proof.* All values below s are used exactly by the indices below s.

**neg(s) = 0.** The least unused value is s and it is compatible, so a(s) = s, and s + 1 is good.

**neg(s) ≠ 0.** Then neg(s−1) = 0. Let k be the top digit of s. By Lemma 1, s is in a digit-k interval and s − 1
is not, so s = T − 2^k − M_k with 2^(k+2) | T. Put J = J_{k+1} = 2M_k + 1. The interval is exactly
L = [s, s+J); let U = [s+J, s+2J).

- *neg(T) = 0.* Digits j ≤ k: T ≡ 0 is not within M_j of 3·2^j modulo 2^(j+2). Digits j > k: s has none, and
  T − s = 2^k + M_k = M_{k+2}, so T has none by Lemma 3.
- *Two elements of L clash.* They share digit k.
- *n ∈ L and n + J are compatible.* Digits j ≤ k: Lemma 2. Digits j > k: n has none, by Lemma 3 and s.

So the greedy rule on L gives a(s+i) = s+J+i: smaller unused values are all in L and clash. On U the unused
values start with L in order, and each is compatible, so a(s+J+i) = s+i. Finally s + 2J is T + 1 or T
(as 3M_k is 2^k − 1 or 2^k − 2), and neg(T) = 0, so s + 2J is good. ∎

Good numbers are unbounded, so a is an involution and |a(n) − n| ∈ {0} ∪ {J_{k+1}} for every n. ∎

The entry's formula "a(n) ≤ 2^k iff n ≤ 2^k" is not needed and is not proved here.
