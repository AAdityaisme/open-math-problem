# Paper proof: A325530

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Let S = A325440, the greedy sequence avoiding 2y−1 or 3y−1 of earlier terms.

**Lemma (membership).** S is increasing, and x ∈ S if and only if x ≥ 1 and no y ∈ S with y < x has f(y) = x or g(y) = x. (Greedy: the next term is the least positive integer not yet excluded; Lean `Avoid.mem_range_iff`.)

**Corollary.** If x ≥ 1 is not f(y) or g(y) for any y with 1 ≤ y < x, then x ∈ S.

**Free numbers.** For A325530: a number n ≥ 1 has no such preimage when n is even and n ≢ 2 (mod 3) (2y−1 = n with y < n needs n odd, n ≥ 3); this covers every n with n ≡ 0, 4 (mod 6).

**Gap.** The residues 0, 4 (mod 6) have largest cyclic gap 4. So for every x ∈ S some x + e with 1 ≤ e ≤ 4 is free, hence in S, and the next term after x is at most x + 4. All differences are in {1, …, 4} = {1, 2, 3, 4}. ∎

The Lean proof does the same case split modulo 36 (`window`), with one free witness per residue class, checked by `omega`.
