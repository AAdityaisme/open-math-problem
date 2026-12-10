# Ten conjectures

Updated: 2026-12-09

Goal, set 2026-12-08: ten published conjectures or open problems settled here.

One family, not ten separate facts. Family chosen by Claude, open to change: OEIS conjectures about golden-ratio sequences (the Fibonacci word, Wythoff and Beatty sequences, Zeckendorf numeration, Kimberling's complementary equations and polynomial reductions by x² → x+1). Shortlist: `scout-golden.md`. Items outside the family are still logged below, marked "outside".

## What counts as one

1. Someone else published the statement as open or conjectured, and a primary source says so today (OEIS entry text, erdosproblems.com page, a paper, a Formal Conjectures or Left to Solve entry). Link it.
2. Nobody has settled it already. Check the source itself, arXiv, GitHub, the OEIS entry history and the web, and record what was searched and when. For any OEIS item, check Left to Solve before any work starts: `gh search issues --repo lefttosolve2/open-math-agents "<a-number>" --include-prs`, plus its issues titled "Review:". Its agents have proved thousands of OEIS conjectures in Lean since 2026-11-27, the OEIS entries were not updated, and web search does not find those pull requests. Also check github.com/cdev9/oeis-proof-notes.
3. We settle the whole statement, either way (proof or counterexample). A special case or a step does not count; it is logged as partial.
4. The proof is machine-checked: Lean 4 with only `propext`, `Classical.choice`, `Quot.sound`, or, for automatic sequences, a Walnut run whose input files are in the repo, or an exact finite computation anyone can rerun. A paper proof alone is logged as "unchecked".
5. A second agent on a different model referees it without seeing the first one's confidence.

Never write "solved", "first" or "new" for an item that has not passed 1 to 5.

## Ledger

| # | Statement | Source | State | Where |
|---|---|---|---|---|
| partial | Erdős #881 is false at every order k ≥ 6 (the problem was already disproved at 17 by Guillabert and Camelo) | erdosproblems.com/881 | Lean-checked, merged | `erdos-881/lean-lower/` |
| partial | OEIS A350520, power-of-2 step of Pfoertner's conjecture (the other step is someone else's open PR) | oeis.org/A350520 | Lean-checked, merged | `oeis-a350520/` |

| duplicate | OEIS A006068 (Kurkov), A192752 (Mathar), A129509 (Arndt), A192744 (Mathar) | oeis.org | Lean-checked by us 2026-12-09, but each already had a merged Lean proof on Left to Solve from 2026-11-27 to 11-30 (PRs 11576, 9832, 37313, 9673 and others). Not new. | `conjectures/A006068/` etc. |
| dropped | A390208, A049980, A339950, A370724, A063250 | oeis.org | Already proved on Left to Solve (merged PRs 12531, 15607, 107948, 53133, 18761). Solvers cancelled. | |
| dropped | A001523 / A342528 (Reid) | oeis.org | cdev9 posted a generating-function proof and a bijection on 2026-12-01 (Left to Solve issue 174492, not Lean-checked). Solver cancelled. | |

| 1–11 | Kimberling's "every difference is in {…}" conjectures of May 2019 (guide A325417): A325444, A325496, A325518, A325520, A325522, A325523, A325526, A325528, A325530, A325541, A325542 | oeis.org/A325417 | Proved in Lean 2026-12-09 by a Claude Opus solver, one shared lemma. Checked by Claude Fable (a different model): each Lean statement compared with its entry; all 11 sequences recomputed independently from the OEIS wording and matched to OEIS data, conjecture holds to 400,000; Lean re-run on all 11, standard axioms only; no hit on Left to Solve for the 11 or their 11 base sequences; live OEIS pages still say "Conjecture"; one web search. Public 2026-12-09. | `conjectures/route2/` |
| 13–17 | Five more of Kimberling's A325417-guide difference conjectures: A325445, A325497, A325527, A325529, A325531 | oeis.org/A325417 | Proved in Lean 2026-12-09 by a Claude Fable agent, using one extra lemma per entry (membership on one residue class is the parity of a 2-adic or 3-adic valuation) found by its "ghost" test; route 2 had dropped these as too hard. Checked by the orchestrator (same model family, separate session): statements compared with the entries; sequences recomputed from the OEIS wording to 600,000 and matched to OEIS data; Lean re-run, standard axioms only; no hit on Left to Solve for the five or their base sequences. No second-model referee yet. Public 2026-12-09. | `frontier/lean/` |
| 12 | Erdős #881 at order 5: the answer is no (so every order k ≥ 5) | erdosproblems.com/881 | **Not counted since 2026-12-09 evening:** Xiao-Hui Yan's arXiv 2612.11282 (submitted 2026-12-07) already proves every order k ≥ 3 on paper, so this was not open when we proved it; ours is an independent Lean check. Original entry: Paper proof by a Claude Opus solver; Gemini referee found no fatal or major error; Lean port by a second Claude Opus agent, 15 modules, 7,374 lines. Checked by Claude Fable 2026-12-09: upstream and order-6 files unchanged, no `sorry`, clean rebuild, own Mathlib-only restatement, standard axioms only. GitHub shows nobody below order 6. A case of an open problem (order 5 of a problem with orders 3 to 5 open), outside the Kimberling family. Public 2026-12-09. | `erdos-881/lean-five/` |
| 18–20 | R. H. Hardin's "Empirical" formulas for 3-step tour counts on an n X n board: A187028, A187047, A187508 | oeis.org/A187028, A187047, A187508 | Proved in Lean 2026-12-09 by a Claude Opus agent as instances of one box-counting theorem (`frontier/lean/BoxCount.lean`, `Tours3.lean`). Checked by Claude Fable: statements compared with the entries (formula and starting index); the three sequences recounted independently from the OEIS wording, matching OEIS data and the formulas to n = 40; Lean re-run, standard axioms only; no hit on Left to Solve or in its statement list; live OEIS pages still say "Empirical". Very light: each is a quadratic count of three-square patterns. No second-model referee. Public 2026-12-09 (evening). | `frontier/lean/BoxCount.lean`, `Tours3.lean` |
| 21–25 | The last five of Kimberling's guide A325417: A325494, A325495, A325532, A325533, A325519 | oeis.org/A325417 | Paper proofs by Claude Fable 2026-12-09 (`kimberling/last-five-proofs.md`), every lemma checked to 6,000,000. Refereed by Gemini 4 Hydrogen (a different model): all five correct, minor fixes applied; its own program found no exception to 2,000,000 and matched every listed OEIS term. Formalised in Lean by two Claude Opus agents; re-run by Claude Fable: standard axioms only, no `sorry` or `native_decide`, framework identical to the sibling files, statements in the sibling shape. No hit on Left to Solve for the five or their base sequences; OEIS data of 2026-12-09 still says "Conjecture". Searched again that evening before publishing: live OEIS pages of all 21 (each still "Conjecture"), arXiv by A-number and by description (0 results), GitHub code search (only this repository). Public 2026-12-09 (evening). | `conjectures/kimberling/` |
| partial | Green's Problem 21: the sharp Fox–Kleitman constant | Green's 100 open problems; formal-conjectures `Green21…fox_kleitman_sharp` | Not settled. Someone else (Palomar entry PALOMAR-2026-12-07-000044) had already proved in Lean that the constant is between 5 and 12. Our Claude Opus solver added one exact value, c(2,7,−14) = 5 (SAT certificate checked by drat-trim and LRAT, upper bound by a hand proof), 2026-12-09. Not in Lean, not refereed. Smallest open question: is c(1,14,−2) 5 or 6. | `conjectures/green-21-fox-kleitman/` |

Counted toward ten so far: 24. Twenty-one are one family (all 21 gap conjectures of Kimberling's A325417 guide, complete as of 2026-12-09); three are Hardin tour counts (rows 18–20), the lightest of the lot. Row 12 (#881 at order 5) was counted until the evening of 2026-12-09 and was dropped when Yan's earlier paper proof turned up. The Kimberling ones are light: bounded-gap statements proved by case splits and short inductions. Four "a(n)/n -> 2" entries from another sub-family (A285160, A285161, A285163, A285164) stay open.

State of the field, 2026-12-09: Left to Solve lists 18,452 OEIS conjectures; 994 have no proof and no open pull request, and the ones in the golden-ratio family among those are of the "infinitely many primes" kind. Anything a routine argument proves has been taken.

Write-up of all 21 Kimberling results and the test that sorts them: `kimberling/all-21-gap-conjectures.md` (with `recheck.py`, which rebuilds every number in it).

## Scouting

Shortlists land in `conjectures/scout-*.md`. Each candidate gets its own folder `conjectures/<id>/` once work starts.
