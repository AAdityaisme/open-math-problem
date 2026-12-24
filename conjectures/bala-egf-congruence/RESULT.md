# bala-egf-congruence: A193281 and A246689 (Peter Bala, 2014)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-22
**Status: settled (both statements proved for every n, Lean-checked).** Difficulty: easy. The proof is half a page;
do not present it as a hard result. Not refereed by a second reader. Nothing pushed or posted.

## The five checks

- [x] **1. Published as open by someone else.**
  - [A193281](https://oeis.org/A193281), FORMULA, Peter Bala, Aug 31 2014: "It appears that a(n) = 1 ( mod n*(n - 1) ) for n even, while a(n) = 1 ( mod n*(n - 1)/2 ) for n odd [checked up to a(100)]."
  - [A246689](https://oeis.org/A246689), FORMULA, Peter Bala (author of the entry, Sep 01 2014): "It appears that a(n) == 1 (mod n*(n-1))."
- [x] **2. Open on 2026-12-22**, as far as the searches below reach.
- [x] **3. Whole statement.** Both proved for all n ≥ 0, plus the general exponent m ≥ 3 and sharpness for odd n in A193281.
- [x] **4. Lean 4**, no `sorry`, `native_decide` or new axioms (`BalaEgfCongruence.lean`, full log `lean-check.log`, exit 0).
- [x] **5. Statement match**, side by side below.

## Result

Let a be the sequence with e.g.f. 1/(1 − x^m)^(1 + 1/x + … + 1/x^(m−1)).
- m ≥ 3: a(n) ≡ 1 (mod n(n−1)) for all n. m = 3 is A246689.
- m = 2 (A193281): a(n) ≡ 1 (mod n(n−1)) for n even and (mod n(n−1)/2) for n odd. For odd n ≥ 3 it is never ≡ 1 mod n(n−1), so Bala's halving is needed.

Mechanism: a(n) = Σ_j (n!/j!)·[x^{n−j}] ∏_{k≤j}(1 + x + … + x^{m−2} + k·x^{m−1}). Terms with j ≤ n−2 carry the factor
n(n−1); what is left is 1 + n·[x¹]P_{n−1}. Details in [PROOF.md](PROOF.md).

## Statement versus Lean

| OEIS | Lean |
|---|---|
| a(n) has e.g.f. A(x) | `IsEgf a f`: ∃ ε > 0, for all real x ≠ 0 with \|x\| < ε, `HasSum (fun n => a n * x ^ n / n !) (f x)` |
| A193281: 1/[(1 − x^2)^(1 + 1/x)] | `fun x => 1 / (1 - x ^ 2) ^ (1 + 1 / x)` (real power) |
| A246689: 1/(1 − x^3)^(1 + 1/x + 1/x^2) | `fun x => 1 / (1 - x ^ 3) ^ (1 + 1 / x + 1 / x ^ 2)` |
| A193281 claim | `A193281 (a) (ha : IsEgf a …) (n) : ∃ z : ℤ, a n = z ∧ (Even n → z ≡ 1 [ZMOD n * (n - 1)]) ∧ (Odd n → z ≡ 1 [ZMOD n * (n - 1) / 2])` |
| A246689 claim | `A246689 (a) (ha : IsEgf a …) (n) : ∃ z : ℤ, a n = z ∧ z ≡ 1 [ZMOD n * (n - 1)]` |

- The e.g.f. is read as a convergent expansion near 0, not as a formal power series; x = 0 is excluded because the formula contains 1/x.
- `exists_egf` proves such an `a` exists for both, so the theorems are not vacuous; `IsEgf.unique` proves it is unique.
- For n = 0, 1 the modulus is 0, so the Lean statement says a(0) = a(1) = 1 exactly, which is true.
- Extra theorems: `general` (every m ≥ 3) and `A193281_sharp` (odd n ≥ 3).

```
'BalaEgfCongruence.A193281' depends on axioms: [propext, Classical.choice, Quot.sound]
'BalaEgfCongruence.A193281_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'BalaEgfCongruence.A246689' depends on axioms: [propext, Classical.choice, Quot.sound]
'BalaEgfCongruence.general' depends on axioms: [propext, Classical.choice, Quot.sound]
'BalaEgfCongruence.exists_egf' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Numerics: `probe.py` computes a(n) from Manyama's OEIS recurrence (not the formula used in the proof), checks the first
nine OEIS terms, and confirms the theorem for m = 2..7, n ≤ 400 (`probe.log`).

## Openness checks (all 2026-12-22)

**The scout's flag is cleared.** Mathesis, "Weighted powers and a unified proof of Peter Bala's exponential conjectures
following Prizmic, Volkopat and Squee451" ([Zenodo 25457699](https://doi.org/10.5281/zenodo.25457699), Ma and Zhang,
v2, 2026-12-20). I opened the PDF and the GitHub repo. It proves Bala's conjectures in A119370, A167638 and A129509, which write
ordinary generating functions as exponentials of Σ (xⁿ/n)·(binomial-square sums), by Lagrange inversion. Its abstract and theorems 1 and 3 contain no
congruence statement, and neither of our A-numbers occurs in the PDF or the repo.

**Nearest prior work, and why neither covers these two:**
- Kallat, *Universal Shift Congruences for Weighted Permutation Sequences*, [arXiv:2610.15849v1](https://arxiv.org/abs/2610.15849), Cor. 32: a(n) ≡ 1 (mod n(n−1)) when the e.g.f. is exp(Σ w_m x^m/m) with **integer** w_m, w_1 = 1 and a(k) ≡ 1 (mod k). It settles A251568 and A251569. Here the weights are w_k = k/⌈k/2⌉ (A193281, w_3 = 3/2) and w_k = k/⌈k/3⌉ (A246689, w_5 = 5/2), so the hypothesis fails. For A193281 its shift congruence is itself false (n = 1, k = 2). Neither sequence is in the paper's text, its arXiv source, or its 101-sequence catalogue (.tex, .pdf, .xlsx, .csv all searched).
- [markprizmic1-source/oeis-conjecture-proofs](https://github.com/markprizmic1-source/oeis-conjecture-proofs), `notes/dec2026/exp_xH_lemma_A251569.md`: the same "only j = n, n−1 survive" argument for exp(x·H(x)) with H ∈ ℤ[[x]]. It says outright: "Does not cover A193281 or A246689 … Those claims remain open here." **Cite this note if we publish**: our step 2 is its argument applied to a different expansion, and its author is close to this result.

| Where | Query | Result |
|---|---|---|
| OEIS | both entries; edit histories | conjecture lines still there, no proof link; latest published edits are from Feb 2023 |
| trureturing mirror (dev, pulled today) | both A-numbers in Problems, Blueprint | 0 |
| Zenodo API | both A-numbers; Bala congruence queries | no record covering them (the API searches metadata, not PDF text) |
| GitHub code | both A-numbers | only OEIS mirrors, program ports and noise |
| Left to Solve | A-numbers, "Bala congruence", "bala egf" | 0 for these sequences |
| formal-conjectures, formal-papers-2026 | both A-numbers | 0 |
| About 55 public OEIS-proof repos, cloned | both numbers | only the Prizmic note above |
| Web, arXiv | sequence numbers, e.g.f., congruence | nothing on either |

`cdev9/oeis-proof-notes` no longer resolves on GitHub, so it was not checked. Google Scholar was not searched.

## Unproved observation

A246689 also seems to satisfy the shift congruence a(n+k) ≡ a(n)a(k) (mod k), checked for n, k < 80, although its
weights are not integers. Not needed here and not claimed.
