# wallis-least-k: OEIS A247971 and A247973

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-22

**Status: settled (both conjectures proved, for all n ≥ 1). Lean 4 proof complete. Nothing pushed or posted.**

## Checks

- [x] **1. Published as open by someone else.** Clark Kimberling, 2014-09-28, in [A247971](https://oeis.org/A247971) and [A247973](https://oeis.org/A247973). Each entry says: "It appears that a(n+1) - a(n) is in {0,1} for n >= 2."
- [x] **2. Still open on 2026-12-22**, as far as the searches below reach. Both live entries still carry the comment (revision 8, last edited 2014-10-19).
- [x] **3. Whole statement settled.** Both sequences, every n ≥ 2 (n = 1 is also covered).
- [x] **4. Lean 4 proof.** No `sorry`, no `native_decide`, no new axioms.
- [x] **5. Lean statement matches the source.** Side-by-side below.

## Statement, side by side

| OEIS | Lean (`WallisLeastK.lean`) |
| --- | --- |
| v(1) = 0, v(2) = 1, v(n) = v(n-1)/(n-2) + v(n-2) | `v`, by recursion; `v_spec` proves these three lines for `n ≥ 3` |
| A247971: least k such that 4\*k/v(2\*k)^2 - Pi < 1/n | `sInf {k \| 1 ≤ k ∧ 4 * (k : ℝ) / v (2 * k) ^ 2 - π < 1 / (n : ℝ)}` |
| A247973: least k such that Pi - (4\*k+2)/v(2\*k+2)^2 < 1/n | `sInf {k \| 1 ≤ k ∧ π - (4 * (k : ℝ) + 2) / v (2 * k + 2) ^ 2 < 1 / (n : ℝ)}` |
| a(n+1) - a(n) is in {0,1} for n >= 2 | `A247971_conjecture`, `A247973_conjecture`: `∀ n, 2 ≤ n → (a (n+1) : ℤ) - a n ∈ {0, 1}` |

- **k ≥ 1** comes from Kimberling's Mathematica code (`Select[Range[z], ...]`). v(0) is not defined in the entry; the Lean value there is a dummy that no statement uses.
- **`sInf` is a true minimum:** `A247971_isLeast` and `A247973_isLeast` show the sets are never empty for n ≥ 1.
- **Data check:** `compare.py` recomputes both sequences from the definition. It matches all 1000 terms of the A247971 b-file and all 68 listed terms of A247973 (its b-file is only synthesized from the entry). Differences stay in {0,1} for n ≤ 3000. Lean also proves a(1) = 1 for both.

## Proof in one paragraph

Write e_k for the error at index k. The exact step formulas for the Wallis products, plus the bounds 2π/(8k−1) and 2π/(8k+5) on the errors, give e_k·e_{k+1} ≤ e_k − e_{k+1}: the reciprocal error grows by at least 1 per step. So if k works for n, k+1 works for n+1. Full proof: [PROOF.md](PROOF.md).

## How new this is

The proof is short and its ingredients are classical. The error bounds are of the same type as Kazarinoff's 1956 inequality for the Wallis ratio and the sharp Chen–Qi version (Proc. AMS 133, 2005). I saw those two only in search snippets. I found no source that states the least-k step result, but an expert could derive it from such bounds. Describe it as settling two small OEIS conjectures, not as new Wallis theory.

## Openness log (2026-12-22)

| Where | What I did | Result |
| --- | --- | --- |
| OEIS A247971, A247973 | read full entries and the start of the edit histories | comment still there; the only link is Kimberling's own b-file |
| OEIS A247972, A247974, A239224, A239225 (family) | read the entry text | no proof or paper linked; A239224/5 give only the limit Pi, credited to Cloitre in Finch |
| OEIS A247832, A247985, A247357, A248359 (similar) | read the entry text | other sequences |
| trureturing mirror (a6487875, 2026-12-22) | grep A-numbers, Kimberling, Wallis | nothing on these sequences. Opened `mahmoud-mortici-2026-wallis-remainder-monotonicity`: monotonicity of three gamma-ratio remainders, no least-k statement |
| lean4human | repo search: wallis, least k, approximation pi, kimberling; code search on both A-numbers | only a repo on the same Mahmoud–Mortici question |
| All of GitHub | code, PR, issue and repo search on both A-numbers | data mirrors, LODA programs, name lists. sequencelib has a synthesized program for A247973 checked on listed terms, not a proof |
| Left to Solve, formal-conjectures, formal-papers-2026, oeis-proof-notes, snapss-dev/discoveries | code search on A-numbers and "Kimberling Wallis" | nothing |
| markprizmic1-source and joaquinkeonimenendez-ops `oeis-conjecture-proofs` (step added to the brief 2026-12-22) | cloned (9ce7229, fffebe4); grep A247971–A247974, A239224/5, Wallis, Kimberling, "least k" | nothing on these sequences; the Kimberling notes cover other entries |
| Zenodo API | A247971, A247972, A247973, A247974; "Clark Kimberling"; Wallis terms | 0 hits on every A-number; the 3 Kimberling hits are unrelated by title. The broad Wallis searches return thousands of records, so I read only the top titles |
| arXiv API | both A-numbers; Kimberling + Wallis; Kimberling + "least k" | 0 hits (this searches metadata, not full text) |
| OEIS Open results (tadamcz.com/oeis-open) | downloaded `results.json`, searched the A-numbers | not included |
| Web search | 4 queries | only the OEIS entries themselves |

**Not checked:** Finch, *Mathematical Constants*, pp. 19 and 21 (the only reference on the entries; not opened), Google Scholar, and full-text arXiv.

## Lean

- File: `/Users/aadi/code/conjectures-lean/Conj/WallisLeastK.lean`, copied here as [WallisLeastK.lean](WallisLeastK.lean). Full log: [lean.log](lean.log).
- Rerun: `cd /Users/aadi/code/conjectures-lean && /Users/aadi/code/conjectures-scratch/slot.sh lean lake env lean Conj/WallisLeastK.lean`
- The proof uses Mathlib's `Wallis.tendsto_W_nhds_pi_div_two` for the limit.
- No independent referee has read this yet.
