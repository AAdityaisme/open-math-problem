# Proof: A001523(n) − A001523(n−1) = A342528(n−1) for n ≥ 2

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-09

**Notation.**
- A *partition* is a weakly decreasing list of positive integers.
- For a partition λ: |λ| is its sum, ℓ(λ) its length, and h(λ) its largest part, with h(∅) = 0.
- λ′ is the conjugate partition.
- U(n) = A001523(n) counts weakly unimodal compositions (stacks) of n.
- C(m) = A342528(m) counts compositions of m whose odd-position parts are weakly decreasing and whose even-position parts are weakly decreasing (cᵢ₊₂ ≤ cᵢ for all i).
- For m ≥ 0, P(m) is the set of ordered pairs (λ, μ) of partitions with |λ| + |μ| = m.

## Step 1. U(n) = #{(a, b) ∈ P(n) : h(a) < h(b)} for n ≥ 1.

Send (a, b) to the composition rev(b) ++ a: the parts of b in increasing order, then the parts of a in decreasing order. The result rises weakly and then falls weakly, so it is a stack of n.

It is a bijection. Let s be a stack of n ≥ 1, and let k be the **largest** index such that s₁ ≤ … ≤ sₖ and sₖ₊₁ ≥ sₖ₊₂ ≥ …. Put b = (sₖ, …, s₁) and a = (sₖ₊₁, …).
- b is nonempty. If k = 0 then s itself is weakly decreasing, and k = 1 also works, which contradicts maximality.
- h(a) < h(b). Otherwise sₖ₊₁ ≥ sₖ, and k + 1 would also work.

So every stack has a preimage. The preimage is unique: if rev(b) ++ a = rev(b′) ++ a′ with both splits satisfying h(a) < h(b), and one split point lies strictly left of the other, then the first part of the shorter a is ≥ max b (rev b′ is weakly increasing), which contradicts h(a) < h(b).

## Step 2. #{(a, b) ∈ P(m+1) : h(a) < h(b)} = #{(λ, μ) ∈ P(m) : h(λ) ≤ h(μ) + 1} for m ≥ 0.

Map (λ, μ) ↦ (a, b) = (μ minus its first part, (h(μ)+1) followed by λ).
- b is a partition because every part of λ is ≤ h(λ) ≤ h(μ) + 1.
- The sizes add to |λ| + |μ| + 1 = m + 1.
- h(a) ≤ h(μ) < h(μ) + 1 = h(b).

Inverse: given (a, b) with h(a) < h(b), b = (y, t…) is nonempty. Put λ = t. If y = 1, then a = ∅ and μ = ∅. Otherwise μ = (y−1, a…), which is a partition because h(a) ≤ y − 1. Then h(λ) ≤ y = h(μ) + 1, and the two maps invert each other. (When μ = ∅, h(μ) = 0, so b starts with 1 and a = ∅.)

## Step 3. Subtract.

For m = n − 1 ≥ 1, Steps 1 and 2 give

U(n) = #{(λ, μ) ∈ P(m) : h(λ) ≤ h(μ) + 1} and U(m) = #{(λ, μ) ∈ P(m) : h(λ) < h(μ)}.

The second set is contained in the first, and the difference is

U(n) − U(n−1) = #{(λ, μ) ∈ P(m) : h(μ) ≤ h(λ) ≤ h(μ) + 1}.

## Step 4. Conjugate.

(λ, μ) ↦ (λ′, μ′) is a bijection of P(m). It swaps largest part and length (h(λ′) = ℓ(λ)), so

U(n) − U(n−1) = #{(λ, μ) ∈ P(m) : ℓ(μ) ≤ ℓ(λ) ≤ ℓ(μ) + 1}.

## Step 5. Interleave.

A composition c with cᵢ₊₂ ≤ cᵢ for all i is the same thing as its odd-position parts λ = (c₁, c₃, …) and its even-position parts μ = (c₂, c₄, …). Both are partitions, and ℓ(μ) ≤ ℓ(λ) ≤ ℓ(μ) + 1. Conversely, riffling any such pair gives a composition of |λ| + |μ| with that property. So the last count is C(m) = A342528(n−1). ∎

## Remarks

- No q-series is needed. The proof is three bijections (Steps 1, 2, 5), one subset subtraction (Step 3) and conjugation (Step 4).
- Steps 1 and 2 together say U(n) = #{(λ, μ) ∈ P(n−1) : h(λ) ≤ h(μ) + 1}. I have not checked whether that form is in the literature.
- Computer check: `check_bij.py` confirms Steps 1–2 and the identity for every n ≤ 13 by brute force.

## Machine check

`A001523.lean` proves `A001523.reid : ∀ n ≥ 2, a001523 n = a001523 (n-1) + a342528 (n-1)` and `reid'` (the same statement with subtraction). Both sequences are defined directly as `Finset` counts over Mathlib's `Composition n`, the stack predicate is ∃ k, take k weakly increasing ∧ drop k weakly decreasing, and the alternating predicate is ∀ i, c[i+2] ≤ c[i]. Conjugation uses Mathlib's `YoungDiagram.transpose`. Every step above is checked, and nothing is assumed. The axioms are propext, Classical.choice and Quot.sound. The file also checks a001523 9 = 130 and a342528 9 = 79 by `decide +kernel` against the OEIS terms.
