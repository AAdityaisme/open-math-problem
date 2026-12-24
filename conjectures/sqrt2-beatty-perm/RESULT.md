# A355506 (M. F. Hasler, 2022): SETTLED, true for all n

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.
Updated: 2026-12-23

**Result.** Apart from the initial 1 and 2, the even numbers occur in order at the indices A136119 and the odd numbers
in order at the indices A184119. Precisely, a(A136119(i)) = 2i and a(A184119(i)) = 2i − 1 for all i ≥ 2.
Paper proof: [PROOF.md](PROOF.md). Lean: [Sqrt2BeattyPerm.lean](Sqrt2BeattyPerm.lean). Not posted anywhere. No
independent referee has read it yet.

## The five checks
- [x] **1. Published as a conjecture by someone else.** https://oeis.org/A355506, comment line:
  "It seems that all the odd numbers occur in order at indices A184119 and the even numbers occur in order at indices
  A136119, except for the initial 1 and 2. - M. F. Hasler, Jul 04 2022"
- [x] **2. Open today, as far as searched (2026-12-23).** No proof found; see the table and its gaps.
- [x] **3. Whole statement.** Both halves, all indices, order included.
- [x] **4. Lean 4 / Mathlib, no sorry, no native_decide, no new axioms.** Output below.
- [x] **5. Statement matches.** Side by side below.

## Side by side
| OEIS | Lean |
|---|---|
| A355506: a(n) is the least positive integer not occurring earlier … | `A355506 n = sInf {k \| 0 < k ∧ ∀ m, 1 ≤ m → m < n → A355506 m ≠ k ∧ …}`; `isA355506_A355506` proves this is a true minimum for n ≥ 1 |
| … such that, if a(m) = a(n)+1, then \|m − n\| ≥ a(n) | for each earlier m: `(A355506 m = k + 1 → k ≤ n - m) ∧ (k = A355506 m + 1 → A355506 m ≤ n - m)`; `distance_rule` proves the printed condition for all pairs m, n ≥ 1 |
| A136119: start with the positive integers and delete in step n ≥ 1 the term at position n + a(n); limiting sequence | `sieve 0 k = k`; `sieve (n+1) k = if k < (n+1) + sieve n (n+1) then sieve n k else sieve n (k+1)`; `A136119 k = sieve k k`; `sieve_stable` proves term k no longer changes after step k |
| A184119: "Upper s(n)-Wythoff sequence, where s(n) = 2n - 1; complement of A136119" | `Nat.nth` of the positive integers not in A136119; `isWythoff_A136119_A184119` proves the Wythoff description too |
| evens in order at A136119, odds in order at A184119, except the initial 1 and 2 | `hasler_conjecture`: values 1, 2 at indices 1, 2; `A355506 (A136119 i) = 2 * i ∧ A355506 (A184119 i) = 2 * i - 1` for `2 ≤ i`; both index sequences strictly increasing |
| same, read by index | `parity_by_index`: for `3 ≤ n`, the value is even iff n is in A136119, odd iff n is in A184119 |

**Reading choice.** The distance condition has to be tested against both neighbours (k+1 placed earlier, and k−1 placed
earlier). Hasler's PARI program tests both, and the printed terms need both. The Lean definition does the same.

## Lean
File: `/Users/aadi/code/conjectures-lean/Conj/Sqrt2BeattyPerm.lean`, copied here. Full output, exit code 0, no warnings
(log: `/Users/aadi/code/conjectures-scratch/sqrt2-beatty-perm/lean.log`):
```
'Sqrt2BeattyPerm.hasler_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sqrt2BeattyPerm.parity_by_index' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sqrt2BeattyPerm.isA355506_A355506' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sqrt2BeattyPerm.distance_rule' depends on axioms: [propext, Quot.sound]
```
Recheck: `cd /Users/aadi/code/conjectures-lean && /Users/aadi/code/conjectures-scratch/slot.sh lean lake env lean Conj/Sqrt2BeattyPerm.lean`

## Numerics
- C program, literal greedy rule against the closed form for the indices: no failure for n ≤ 200,000; the first 75 terms equal the OEIS data.
- [check.py](check.py): literal greedy rule against the literal deletion sieve, no closed form: no failure for n ≤ 6,000.

## Openness searches (2026-12-23)
| Where | Query | Result |
|---|---|---|
| OEIS A355506, revision #28 (May 09 2025), and A353592 (inverse) | full entry, history, links | still "It seems"; no proof. In the 2022 history Kevin Ryde calls the pattern "highly likely" and guesses the mechanism |
| Parent entries A136119, A184119, A184117 | links opened: Cloitre note, Kimberling 2011 (FQ 49-3), arXiv 2204.11805, arXiv 0711.0865 | about w and u themselves; nothing on this permutation |
| seqfan archive, July 2022 (Wayback) | Sada's thread "Is the definition of this sequence correct?" | message 021534, with the ones it quotes, is about the definition only; the other messages of the thread did not load |
| trureturing mirror (commit ed7705139, today) | A355506, A353592, A184119, A136119 | none |
| 62 solver repos, cloned today, including every one named in the brief except formal-papers-2026 | A355506, A353592 | none |
| same repos | A136119, A184119 | 2 files in joaquimmj/oeis-conjectures (saved OEIS data) |
| formal-papers-2026 (clone failed), formal-conjectures, snapss-dev/discoveries, sequencelib, Left to Solve | GitHub code search, A355506 | none |
| formal-conjectures, Left to Solve, trureturing | issues and PRs, A355506 | none |
| All GitHub | code, PRs, repos: A355506; code: A353592; issues/PRs "Hasler Beatty permutation"; repos "beatty permutation" | only chance matches inside hashes and data |
| cdev9/oeis-proof-notes | | could not check: 404 |
| arXiv API | A355506; Ali Sada; Beatty + greedy + permutation; greedy permutation; Walnut + Beatty; Pell + Walnut; Ostrowski + greedy | no paper on this sequence |
| arXiv full texts searched for the A-numbers | 2402.08331 (Schaeffer–Shallit–Zorcic), 2607.24832, 2410.07237, 2604.10822, 2610.15860, 2503.19696, 2301.00644, 1009.4220 | none |
| Zenodo API | A355506; A136119; Beatty; permutation; Ali Sada; Wythoff; greedy permutation | none. Nearest: record 22209828 (Foth, silver exclusion sieve), a different object; its text has no "permutation" or "greedy" |
| Web search | 5 queries | only the OEIS entries |

**Not checked:** Google Scholar; Fraenkel 1994 and Charles 2000 (downloads returned web pages); Wunderlich 1969 (a scan
with no text layer); the missing seqfan messages.

**Nearest known tool.** Schaeffer–Shallit–Zorcic (arXiv 2402.08331) make such Beatty sequences decidable in Walnut. A
Walnut proof of this statement looks possible; none was found.

## Size
Short and elementary: one induction, with no √2 in it. The statement had been public for about four and a half years.
The identification of A136119 with a Wythoff-type sequence was already known (Kimberling 2011, Cloitre 2008); the Lean
file reproves it so that nothing is assumed.
