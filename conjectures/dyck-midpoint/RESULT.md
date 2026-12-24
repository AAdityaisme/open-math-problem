# dyck-midpoint: A112412 and A132889 (Scambler 2012)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23. **Status: settled. Both statements are true for every n, with full Lean proofs.**

## The five checks
- [x] **1. Published as open.** Both are OEIS comments by David Scambler, Aug 08 2012, marked "Apparently". Entries downloaded 2026-12-23.
  - [A112412](https://oeis.org/A112412): "Apparently: Number of Dyck n-paths with equal numbers of peaks to the left and to the right of the midpoint (ordinate x=n)."
  - [A132889](https://oeis.org/A132889): "Apparently: Summed over all Dyck (n+1)-paths, the number of ascents of length 1 to the right of the midpoint (ordinate x=n+1)."
- [x] **2. Still open** as far as the log below reaches.
- [x] **3. Whole statement.** All n, both entries. For A112412 the full distribution is proved, not only difference 0.
- [x] **4. Lean.** `DyckMidpoint.lean`: no `sorry`, no `native_decide`, no new axioms. Log: `DyckMidpoint-full.log`.
- [x] **5. Statement matches the source.** Table below.

## Statement against source
| Source | Lean |
|---|---|
| Dyck n-paths | `DyckPath n`: Mathlib `DyckWord` with `semilength = n` |
| ascent (descent) of length 1 | `IsShortRun U` (`D`): that step, with no equal step just before or after |
| peak left / right of the midpoint x = n | `IsPeakAt l x` with `x < n` / `n < x < 2n`; a peak at x = n counts on neither side |
| A112412 name = comment | `A112412_midpoint`: `#{shortAscents = shortDescents} = #{peaksLeft n = peaksRight n}` |
| 321-avoiding permutations of [n] | `Avoids321 π` for `π : Equiv.Perm (Fin n)`: no i < j < k with π i > π j > π k |
| longest increasing subsequence | `lis π`: largest set of positions on which π is increasing |
| ascents of length 1 right of x = n+1 | `shortAscentsFrom (n+1)`: short ascents starting at x ≥ n+1 |
| A132889 name = comment | `A132889_midpoint`: `∑ (321-avoiding π) lis π = ∑ (Dyck (n+1)-paths) shortAscentsFrom (n+1)` |

A length-1 ascent is a single step, so it never straddles the midpoint and the wording is unambiguous. Lean also covers
n = 0, which A132889 (offset 1) does not list. Extras: `equidistributed` (every difference d) and `A132889_formula`
(the closed formula in the entry). `check_counts.py` checks both statements straight from the definitions against the
OEIS terms, for n ≤ 10 (A112412) and n ≤ 7 (A132889).

## How deep is it
- **A112412: moderate.** The entry's PARI code already contains a quadratic for the short-run side. The new part is the
  midpoint side: a transfer operator and a linear system with a geometric solution. No bijection was found.
- **A132889: light.** It follows in a few lines from Theorem 4 of Deutsch–Hildebrand–Wilf (2003) plus deleting a UD.
  The Lean is long only because Mathlib lacks Robinson–Schensted.

## Openness log (2026-12-23)
**Papers opened (PDF text)**
- Deutsch–Hildebrand–Wilf, EJC 9(2) R12 = arXiv math/0304126, the paper the scout could not read. It gives the LIS
  counts for 321-avoiders (Theorem 4). A search for Dyck, midpoint, ascent and peak found no midpoint or short-ascent
  statement.
- Adin–Roichman, arXiv math/0304429. Matches peaks before and after the midpoint to descents of a 321-avoiding
  permutation and its inverse. Closest paper; nothing about ascents of length 1.
- Keyword-searched only: arXiv 1208.3061, math/0306125, math/0611698, math/0212247, 1812.07112, 2612.13484. No match.

**Searches, no hit for either statement**
- OEIS: both entries and their edit histories; full-text "midpoint" + Dyck (first 10 of 22 results seen); "ascents of
  length 1" + "descents of length 1" (3 results).
- the-omega-institute/trureturing mirror, refreshed to 0f7271ef: grep for both A-numbers and "Scambler".
- 64 solver repos (`peers_list.txt`) by code search for both A-numbers: 0 hits. Also Kazeshima/solved-problems and
  google-deepmind/formal-conjectures (code, issues, PRs) and google-deepmind/formal-papers-2026 (issues, PRs).
- Left to Solve (lefttosolve2/open-math-agents): issues and PRs for both A-numbers, and "dyck midpoint".
- All of GitHub: code, issues, PRs and repos for both A-numbers. Code hits were data files that contain the string by
  chance, judged by file name and not opened.
- Zenodo: both A-numbers, "dyck path midpoint", "Dyck paths peaks midpoint".
- arXiv API (title and abstract): three queries. Web: five queries, two of them extended.

**Not covered**
- cdev9/oeis-proof-notes returns 404, so it could not be checked.
- Google Scholar was not searched directly.
- GitHub code search does not index every file or fork.

## Files
- `PROOF.md`: paper proof. `DyckMidpoint.lean`: same file as `conjectures-lean/Conj/DyckMidpoint.lean`.
- `DyckMidpoint-full.log`: checksum, axioms, exit code. `check_counts.py`: brute-force check.

    'DyckMidpoint.A112412_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
    'DyckMidpoint.equidistributed' depends on axioms: [propext, Classical.choice, Quot.sound]
    'DyckMidpoint.A132889_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
    'DyckMidpoint.A132889_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
