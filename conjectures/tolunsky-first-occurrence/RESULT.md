# tolunsky-first-occurrence: A361172

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Status: settled. The conjecture is true for all n ≥ 1.** (2026-12-23)

**The proof is light:** about a page, one induction once you see the row shape. Expect a referee to call it routine.

## The 5 checks
- [x] **1. Published as open.** [A361172](https://oeis.org/A361172), Neal Gersh Tolunsky, Mar 2023, comment:
  "The index of first occurrences appears to be A060432 (partial sums of A002024)." Still there on 2026-12-23
  (revision #29, Mar 06 2023, is the latest).
- [x] **2. Still open: no proof found (searched 2026-12-23).** See the log and its gaps below.
- [x] **3. Whole statement.** Every n, no exceptions. Also proved: the value n itself first occurs at index A060432(n).
- [x] **4. Lean 4.** `TolunskyFirstOccurrence.lean`, exit 0; no sorry, native_decide or added axiom. `#print axioms` for both
  `tolunsky_A361172` and `first_occurrence_value`: [propext, Classical.choice, Quot.sound]. Full log: `lean.log`.
- [x] **5. Statement match.** Side by side below.

## Side by side
| OEIS | Lean |
|---|---|
| a(1)=1 | `a 1 = 1` |
| if a(n-1) is a first occurrence, set a(n)=1 | `a (n+2) = 1` unless some `p` with `1 ≤ p < n+1` has `a p = a (n+1)` |
| a(n) is the smallest positive number not among the terms between a(n-1) and the previous most recent occurrence of a(n-1) inclusive | `a (n+2) = sInf {v \| 1 ≤ v ∧ …}`, where `p` is an earlier index with `a p = a (n+1)`, no `m` strictly between has that value, and `a i ≠ v` for all `p ≤ i ≤ n+1` |
| index of a first occurrence | `IsFirstOccurrence n := 1 ≤ n ∧ ∀ m, 1 ≤ m → m < n → a m ≠ a n` |
| A002024: floor(sqrt(2n) + 1/2) | `⌊√(2 * n : ℝ) + 1 / 2⌋₊` |
| A060432: partial sums of A002024 | `∑ k ∈ Finset.Icc 1 n, A002024 k` |
| The index of first occurrences appears to be A060432 | `∀ n ≥ 1, Nat.nth IsFirstOccurrence (n - 1) = A060432 n` (`Nat.nth` counts from 0) |

`a 0 = 0` is a placeholder; no statement uses it.

## Proof in short (full version: PROOF.md)
Cut the sequence before each 1. Row r has a column j for each j with j(j−1)/2 < r. Its entry there is the member of
{j(j−1)/2 + 1, …, j(j+1)/2} congruent to r mod j. So column j cycles through its group with period j, and the
"smallest missing number" rule always picks the next column's entry. Row r has A002024(r) entries and ends with
the first occurrence of r. This also gives a closed form for every term.

## Numerics
`probe.cpp` generates A361172 from its definition. For 3,000,000 terms the row formula matches every term, and all
21,633 first occurrences sit at A060432 in order. The 10,000 b-file terms match.
Run: `g++ -O2 -o probe probe.cpp && ./probe 3000000 b361172.txt` (about 6 s; b-file from oeis.org/A361172/b361172.txt).

## Openness log (all 2026-12-23)
- OEIS: A361172 entry and revision history. Its only links are the b-file and a scatterplot. Entries A060432, A358921,
  A361101 and A361429 read for comments: none states a proof.
- trureturing mirror, origin/dev e78d18abe: `A361172` and `Tolunsky` in Problems and Blueprint, `A361172` in the whole repo. No hit.
- Cloned and grepped in full for `A361172`: 61 solver repos, from the scout's peers list (including all those named in
  the brief except the ones under Gaps) plus google-deepmind/formal-conjectures. No hit.
- GitHub-wide code, PRs, issues, repos: `A361172`, `A060432 first occurrence`. PRs and repos: `A361172 A060432`,
  `Tolunsky conjecture`. Only digit runs in unrelated files.
- Left to Solve: issues and PRs for `A361172` (none) and `Tolunsky` (other sequences: A362248, A337226, A367467,
  A359807, A359005). formal-conjectures issues and PRs for `A361172`: none.
- arXiv API: `A361172`, `Tolunsky`, "smallest missing" with OEIS: 0 results.
- Zenodo API: `A361172`, `Tolunsky`, `A060432`: 0 results. OEIS with "first occurrence": 7 results, none related by title.
- Web search, twice: only the OEIS entries themselves and general OEIS-in-Lean papers.
- **Gaps.** cdev9/oeis-proof-notes returns 404. google-deepmind/formal-papers-2026 was checked by file name and GitHub
  code search only. lefttosolve2/open-math-agents (about 10 GB) was not cloned: code, issue and PR search only.
  PalomarArchive's copy of dvgyl/oeis-proofs was skipped; the original was on the clone list.

## Sibling A367039 (largest index)
This argument does not give it. A367039 uses a different rule (largest index not of the form i ± a(i)) and has no
"window since the last occurrence", so the row and residue structure does not carry over. Not worked on.

## Referee
No independent referee has read this yet.
