# reciprocal-sum-rates: A248148, A248178

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-22. Solver: Claude Opus 5.6, research sub-agent of thread dfa5d50a. Nothing posted, pushed or filed.

**Status: A248148 settled (true for all n ≥ 1, with a disclosed misprint in the entry). A248178 already settled: it follows from Ohtsuka–Nakamura 2008/09, so do not count it.**

## The 5 checks
- [x] **1. Published as open.** [A248148](https://oeis.org/A248148), Kimberling, 2014: "Least k such that r - sum{1/Binomial[2h, h], h = 0..k} < 1/3^n, where r = 1/3 + 2*Pi/Sqrt(243)." / "It appears that a(n+1) - a(n) is in {0,1} for n >= 1."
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
  - Links on the entry: only b-files; cross-references A248149, A248111, A079587 read.
- [x] **3. Whole statement** for A248148, every n ≥ 1.
- [x] **4. Lean 4.** No sorry, native_decide or new axiom. `#print axioms`: `kimberling_A248148` and `sum_eq_r`: [propext, Classical.choice, Quot.sound].
- [x] **5. Statement match, with one correction.** The title says h = 0..k, but the printed r is the sum from h = 1; the
  entry's program sums from h = 1, and that version matches the data. Read literally, r − 1 < 0 makes a(n) = 0 for all
  n, which contradicts the data and makes the claim trivial. The h = 1 version is the one proved, with the printed r.
  `sum_eq_r` proves in Lean that r is that infinite sum.

| OEIS | Lean |
|---|---|
| r = 1/3 + 2π/√243 | `r = 1 / 3 + 2 * π / √243` |
| least k with r − Σ_{h=1..k} 1/C(2h,h) < 1/3^n | `a n = sInf {k : ℕ \| r - ∑ h ∈ Finset.Icc 1 k, c h < 1 / 3 ^ n}` |
| a(n+1) − a(n) in {0,1} for n ≥ 1 | `(hn : 1 ≤ n) : (a (n + 1) : ℤ) - a n ∈ ({0, 1} : Set ℤ)` |

## A248178: already settled
[Ohtsuka and Nakamura, Fibonacci Quarterly 46/47 (2008/09) 153–159, Theorem 1](https://www.mathstat.dal.ca/FQ/Papers1/46_47-2/Ohtsuka_Nakamura.pdf)
(opened) gives the floor of the reciprocal tail exactly. The {1,2} claim then follows in a few lines (end of
`PROOF.md`): a(n) is the least k with F(k−1) ≥ 2^(n+1). I found nobody who wrote that corollary down. Under the brief's
rule it does not count, so I stopped and did not formalize it.

## Notes
- Numerics: the first 1,800 of 2,000 b-file terms of A248148 match and its steps are {0,1} for n < 1800; all 100
  b-file terms of A248178 match, steps {1,2} for n < 1500.
- A248148 is a short ratio argument; the π identity took most of the Lean. No independent referee has read this yet.
- Files: `PROOF.md`, `CentralBinomRate.lean` (also in `/Users/aadi/code/conjectures-lean/Conj/`).
