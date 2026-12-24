# cos-least-k: A248359

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-22. Solver: Claude Opus 5.6, research sub-agent of thread dfa5d50a. Nothing posted, pushed or filed.

**Status: settled. The conjecture is true for all n ≥ 1.**

## The 5 checks
- [x] **1. Published as open.** [A248359](https://oeis.org/A248359), Kimberling, 2014: "Least number k such that cos(Pi/k) + 1/(k*n) > 1." / "It appears that a(n+1) - a(n) is in {4,5} for n >= 1."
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
  - Links on the entry: only the b-file. Cross-references A102753 and A248360 read; neither mentions a proof. Kotesovec's a(n) ~ nπ²/2 on the entry is asymptotic and does not bound the steps.
- [x] **3. Whole statement**, every n ≥ 1.
- [x] **4. Lean 4.** No sorry, native_decide or new axiom. `#print axioms`: `kimberling_A248359` and `a_one`: [propext, Classical.choice, Quot.sound].
- [x] **5. Statement match.**

| OEIS | Lean |
|---|---|
| least number k with cos(π/k) + 1/(kn) > 1 | `a n = sInf {k : ℕ \| 1 ≤ k ∧ cos (π / k) + 1 / ((k : ℝ) * n) > 1}` |
| a(n+1) − a(n) in {4,5} for n ≥ 1 | `(n : ℕ) (hn : 1 ≤ n) : (a (n + 1) : ℤ) - a n ∈ ({4, 5} : Set ℤ)` |

## Notes
- Numerics (`check.py`): all 10,000 b-file terms match the definition; steps are {4,5} for n < 40,000.
- Difficulty: a one-page two-sided cosine estimate. Expect a referee to call it routine.
- No independent referee has read this yet.
- Files: `PROOF.md`, `CosLeastK.lean` (also `/Users/aadi/code/conjectures-lean/Conj/CosLeastK.lean`), `check.py` (all
  three folders; run from `/Users/aadi/code/conjectures-scratch/cos-least-k`, where the b-files are).
