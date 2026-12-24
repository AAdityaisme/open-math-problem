# Proof: the Fibbinary numbers in A300630 are the powers of 2

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Claim (Sigrist, A300630).** Let `k ≥ 1` have no two consecutive ones in binary. Then the binary expansion of `1/k` has no two consecutive ones if and only if `k` is a power of 2.

**Step 1. Size of a Fibbinary number.** Let `2^m` be the top power of 2 in `k`. No two ones are adjacent, so

`k ≤ 2^m + 2^(m-2) + 2^(m-4) + … < 2^m · 1/(1 - 1/4) = (4/3)·2^m`.

**Step 2. Where the `11` sits.** Suppose `k` is not a power of 2. Then `2^m < k < (4/3)·2^m`, so `3/4 < 2^m/k < 1`. A number in `(3/4, 1)` starts `0.11…` in binary. Multiplying by `2^m` only shifts the binary point, so `1/k` has ones at the places `2^-(m+1)` and `2^-(m+2)`.

**Step 3. Powers of 2.** `1/2^m` has a single one, at the place `2^-m`. ∎

**Remark.** Step 2 needs only `2^m < k < (4/3)·2^m`, so every such `k` is outside A300630, Fibbinary or not (`not_mem_of_between` in the Lean file). For example `k = 19 = 10011₂`.

**In Lean.** Step 1 is `Fibbinary.three_mul_lt`: if `k < 2^n` is Fibbinary then `3k < 2^(n+1)`, by induction removing one or two low bits. Step 2 is `⌊2^(m+1)/k⌋ = 1` and `⌊2^(m+2)/k⌋ = 3`, both odd.
