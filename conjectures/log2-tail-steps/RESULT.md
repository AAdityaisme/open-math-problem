# log2-tail-steps: A247983 / A083706

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-22. Solver: Claude Opus 5.6, research sub-agent of thread dfa5d50a. Nothing posted, pushed or filed.

**Status: settled. The answer to the question on A083706 is yes, for all n ≥ 1.**

## The 5 checks
- [x] **1. Published as open.** [A083706](https://oeis.org/A083706): "Is A247983(n+1) = A247983(n) if and only if n is in A083706?" [A247983](https://oeis.org/A247983), Kimberling, 2014, has a garbled form: "It appears that a(n+1) - a(n) if and only if n is in A083706(n), for n >= 1."
- [x] **2. Still open (searched 2026-12-22).** Nothing found that states or proves it:
  - trureturing mirror at origin/dev of 2026-12-22 16:55 +0800: `git grep` for the A-numbers over all 119,910 files; only digit runs inside unrelated numbers.
  - GitHub-wide `gh search code / prs / issues / repos` by A-number, and Left to Solve issues and PRs: no relevant hit
    (code search returns unrelated digit matches; joeis only computes the sequences).
  - `lean4human`: listed all 7,424 repo names; no A-number hit, and I scanned keyword matches (cos, log, central
    binomial, reciprocal, convergence). Nearest are A248183, A248186, A175406 and ACMS Conjecture 4.6: different claims.
    Names only, so a repo with an uninformative name could be missed.
  - Cloned and grepped contents: epoch-research/LeanOpenProblems, google-deepmind/alphaproof-nexus-results,
    google-deepmind/formal-conjectures, snapss-dev/discoveries: no hit. epoch LeanOpenProblems-results: file names only.
  - Full text of arXiv 2608.11941, 2605.22763, 2601.11757, 2605.13171: no A-number hit.
  - siphoxhealth.com/best-blood-test/lean proves the sibling A248183; no file for ours (404).
  - arXiv API and Zenodo API by A-number: 0 results. Web search: nothing.
  - Gaps: cdev9/oeis-proof-notes returned "not found"; google-deepmind/formal-papers-2026 was checked by file name in a
    truncated listing only; the OEIS edit-history pages gave no usable text.
  - Links on the entry: b-files, MathWorld pages on graphs, and de Castro arXiv:2609.14484 (opened; it uses A083706 as a blocker count and says nothing about A247983). Finch, *Mathematical Constants*, p. 15 is cited on A247983; I did not open it.
- [x] **3. Whole statement**, both directions, every n ≥ 1.
- [x] **4. Lean 4.** No sorry, native_decide or new axiom. `#print axioms`: `kimberling_A247983`: [propext, Classical.choice, Quot.sound].
- [x] **5. Statement match.** The A247983 comment lacks a verb, so the A083706 wording is the one proved.

| OEIS | Lean |
|---|---|
| least k with log 2 − Σ_{h=1..k} 1/(h2^h) < 1/2^n | `a n = sInf {k : ℕ \| 1 ≤ k ∧ w k < 1 / 2 ^ n}`, `w k = log 2 - ∑ h ∈ Finset.Icc 1 k, 1 / ((h : ℝ) * 2 ^ h)` |
| a(n+1) = a(n) iff n in A083706 (2^(j+1) + j − 1, j ≥ 0) | `a (n + 1) = a n ↔ ∃ j : ℕ, n = 2 ^ (j + 1) + j - 1` for `1 ≤ n` |

## Notes
- Numerics: all 1,000 b-file terms match; the repeats below n = 2100 are exactly 1, 4, 9, 18, 35, …, 1032, 2057.
- Also proved: a(n) is the least k ≥ 1 with 2^n ≤ (k+1)2^k (`cond_iff`).
- Count it once: A083706 and A247983 state the same claim. No independent referee has read this yet.
- Files: `PROOF.md`, `Log2TailSteps.lean` (also in `/Users/aadi/code/conjectures-lean/Conj/`).
