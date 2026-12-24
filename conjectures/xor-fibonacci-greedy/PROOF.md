# Greedy XOR walks are Gray codes over a greedy basis

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.
Updated: 2026-12-23

⊕ is bitwise XOR. Let S be any set of nonnegative integers. The greedy walk has a(0) = 0, and a(n+1) = a(n) ⊕ s, where
s is the least element of S such that a(n) ⊕ s is not among a(0), …, a(n).

**Theorem.** The walk is a permutation of the nonnegative integers if and only if every nonnegative integer is an XOR of elements of S.

A340447 is S = Fibonacci numbers, A340406 is S = primes, and A340446 is S = positive cubes.

## Block lemma
Let W(s) be the set of XORs of elements of S that are less than s. It is finite and closed under ⊕.

**Lemma.** If no term before a(m) lies in the coset a(m) ⊕ W(s), then the |W(s)| terms starting at a(m) are exactly that coset.

*Proof.* Induct on s. W(0) = {0} is trivial. If s is not in S, or s is already in W(s), then W(s+1) = W(s) and there is nothing to do.

Otherwise W(s+1) is the disjoint union of W(s) and s ⊕ W(s).
1. By induction, the walk first fills the coset C = a(m) ⊕ W(s). Let u be the last term of that block.
2. Every t in S with t < s lies in W(s), so u ⊕ t lies in C and is used.
3. u ⊕ s is unused. It lies in a(m) ⊕ W(s+1), so it is not a term before a(m). It is not in C, because s is not in W(s).
4. So the next term is u ⊕ s. No earlier term lies in its coset u ⊕ s ⊕ W(s). By induction the walk fills that coset next.

The two cosets together are a(m) ⊕ W(s+1). ∎

Take m = 0: the first |W(s)| terms are exactly W(s).

## Proof of the theorem
The terms are distinct by definition. If every x is an XOR of elements of S, then x is in some W(s), so x appears.
Conversely, every term is an XOR of elements of S, so if the walk hits every integer, S spans. ∎

If S is infinite, the walk never gets stuck: only finitely many numbers are used, and s ↦ a(n) ⊕ s is injective.

## The three sequences
**Leading-bit criterion.** If for every k some XOR of elements of S lies in [2^k, 2^(k+1)), then S spans. Given x in that interval and such an f,
x ⊕ f < 2^k; induct on k.

- **Fibonacci (A340447).** Each interval [2^k, 2^(k+1)) contains a Fibonacci number. If F(n) is in one interval, then F(n+1) ≤ 2F(n) is below
  2^(k+2), so it is in the next interval or still in this one. If it is still in this one, F(n+2) = F(n) + F(n+1) is in the next.
- **Primes (A340406).** 1 = 2 ⊕ 3 covers k = 0. Bertrand's postulate covers k ≥ 1.
- **Cubes (A340446).** For k ≥ 6 there is a cube in [2^k, 2^(k+1)): 4³, 6³, 7³ for k = 6, 7, 8, then double the base to go from k to k + 3.
  1, 8 and 27 cover k = 0, 3, 4. No cube has leading bit 1, 2 or 5, so use
  - 3 = 2³ ⊕ 3³ ⊕ 4³ ⊕ 5³ ⊕ 8³ ⊕ 13³ ⊕ 14³
  - 5 = 3³ ⊕ 4³ ⊕ 8³ ⊕ 13³ ⊕ 16³ ⊕ 19³
  - 61 = 4³ ⊕ 5³

**Stronger statement for A340447.** W(2^k) = {0, …, 2^k − 1}, so the first 2^k terms are exactly 0, …, 2^k − 1 for every k.

## What the walk looks like (not in Lean)
The same induction gives a(n) ⊕ a(n+1) = b(v₂(n+1)), where b(0) < b(1) < … is the greedy basis: each b(i) is the least element of S that is
not an XOR of smaller ones. So a(n) is the binary Gray code of n read in that basis. For Fibonacci numbers b is the least Fibonacci number in each
[2^k, 2^(k+1)): 1, 2, 5, 8, 21, 34, 89, 144, … The numbers 3, 13, 55, … are never used as steps.
