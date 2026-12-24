# gp-free-along-ap (OEIS A268811): SETTLED, with an off-by-one in the printed index

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.
Updated: 2026-12-23. Solver: Claude Opus 5.6. Nothing committed, pushed or posted. Proof: `PROOF.md`. Lean: `GpFreeAlongAp.lean`.

**Read this before counting it.** Taken literally, the second half of the comment is false: it says A265316(k+1), and the true
index is A265316(k) + 1. It fails already at k = 1 (A000452(1) = 1 appears at index 1, but A265316(2) = 2), and numerically at
every k ≤ 26. This looks like a misplaced parenthesis, but that reading is ours; Sigrist has not confirmed it. The
corrected statement is proved for all k. The first half ("all terms belong to A000452") is proved exactly as printed.

## Source
[A268811](https://oeis.org/A268811), comment by Rémy Sigrist, May 13 2021, unchanged in the live entry on 2026-12-23:
> Apparently: all terms belong to A000452, and for any k > 0, the value A000452(k) first appears at index A265316(k+1).

Offsets: A268811, A000452 and A265316 start at 1; A006997 at 0. The 2018 recurrences on A265316 already assume offset 1, so
an offset change does not explain the index.

## Result
For all n ≥ 0: **A268811(n+1) = A000452(A006997(n) + 1)**. Both halves of the (corrected) comment follow.

## Five checks
1. Published as open: YES ("Apparently: ...", quoted above).
2. Still open today: no proof found; see the log and its gaps.
3. Whole statement settled: YES. Half 1 as printed; half 2 refuted as printed and proved with the corrected index.
4. Lean: YES. `lean-check.log`: exit 0, no errors, no sorry, native_decide or new axioms.
5. Lean matches the source: YES for the definitions and half 1; half 2 uses the corrected index, and the printed index has its own refutation.

```
'GpFreeAlongAp.A268811_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GpFreeAlongAp.A268811_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'GpFreeAlongAp.A268811_printed_index_false' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Side by side
| OEIS | Lean |
|---|---|
| A268811: positive integers, each as small as possible, no a(j), a(j+k), a(j+2k) in GP | `A268811 n = sInf {v \| 1 ≤ v ∧ ∀ k ≥ 1, 2k < n → a(n−k)² ≠ a(n−2k)·v}` |
| A000452: least integer > a(n−1) not forming a 3-term GP with two earlier terms | `A000452 n = sInf {v \| a(n−1) < v ∧ ∀ 1 ≤ i < j < n, a(j)² ≠ a(i)·v}`, sentinel a(0) = 0 |
| A006997: partitioning the integers to avoid 3-term APs (greedy, classes from 0) | `A006997 n = sInf {m \| ∀ k ≥ 1, 2k ≤ n → ¬(a(n−k) = m ∧ a(n−2k) = m)}` |
| A265316(k): first member of the k-th sequence in the greedy partition | `A265316 k = sInf {n \| A006997 n + 1 = k}` |
| "all terms belong to A000452" | `A268811_conjecture.1`: `∀ n > 0, ∃ k > 0, A268811 n = A000452 k` |
| "for any k > 0, A000452(k) first appears at index A265316(k+1)" | `A268811_conjecture.2`: for all k > 0, `A265316 k + 1` is the least n > 0 with `A268811 n = A000452 k`; `A268811_printed_index_false` refutes `A265316 (k+1)` |

`sInf` of an empty set is 0 in Lean; the proofs use `IsLeast`, so every minimum used is attained.

Numerics (`check.py`): the literal greedy definitions match the b-files (A268811 to 3,000 terms, A000452 to 299) and A265316's
listed terms (27); the formula holds for all 10,000 b-file terms of A268811.

## Openness log (2026-12-23)
| Checked | Result |
|---|---|
| trureturing mirror, fetched today: A268811, A265316, A006997, A000452, A262057, Gerver | no hits |
| 61 solver repos cloned and grepped for A268811, A265316, A262057 (`peer-repos.log`) | no hits. `seqforge-results` is empty; `cdev9/oeis-proof-notes` returns 404. Text files only: PDFs inside those repos were not searched |
| GitHub code, PR and issue search; Left to Solve issues and PRs: A268811, A265316 | only OEIS mirrors, sequence programs and hash noise |
| Zenodo API: A268811, A265316 | 0 records |
| arXiv API ("geometric progression" + greedy) | 4 papers; none treats a sequence along index APs |
| Works citing Gerver-Propp-Simpson (OpenAlex, Semantic Scholar) | titles read; the one new 2026 item is Thanh, below |
| Thanh, *Greedy sequences avoiding linear expressions*, Zenodo Parts I-IV and Book through v2.1 | PDFs keyword-searched, related-work passage read. Different constraint (values forbidden by fixed expressions in recent terms); cites GPS as background |
| A268811 links and history; A265316 history | opened: b-file, C program; no proof |
| Khovanova et al. 1808.04304, 1901.09818, 2007.09705; Odlyzko-Stanley; Shallit (2); Smarandache | keyword-searched, matching passages read, not read in full. They give the A006997 recursion; the first six never mention geometric progressions |
| Propp-Sloane email (scan) | read in full: only proposes A006997-A006999 and unrelated sequences |
| Nathanson-O'Bryant 1306.0280, 1307.8135, 1408.2880; McNew 1310.2277; Best et al. 1508.02907 | same treatment, all "greedy" passages in 1310.2277, 1408.2880 and 1508.02907 checked: density and characterization of GP-free **sets**, not this sequence |

**Not read (blocked or paywalled):** Gerver-Propp-Simpson 1988 (AMS 403, no other copy found); Brown-Gordon 1996; Asada et al.; Roth 1953;
Rankin 1961 and Riddell 1969 (landing pages only). GPS matters most: it could contain something like Lemma 2. It predates
A268811 and nothing seen about it mentions geometric progressions, but that is not the same as having read it.
Someone with AMS access should skim it before any public claim. Our proof does not depend on it.


> **Referee notes (codex, 2026-12-23):** (1) Lemma 7 exposition: read the bound as J <= max(0, (sqrt(u s^2) - 3)/2); the displayed form is negative at u=1, s=2. The Lean proof handles small cases separately and uses u s^2 >= 16, so it is unaffected. (2) Credit Gerver–Propp–Simpson 1988 (PAMS, doi 10.1090/S0002-9939-1988-0929018-1), whose strengthened Theorem 2 already gives same-class blocking and a shifted witness in adjacent classes; the general arbitrary-gap witness and the interval count are the new step here.
