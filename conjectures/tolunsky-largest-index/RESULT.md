# tolunsky-largest-index: A367039

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Status: settled. The conjecture is true for every term.** (2026-12-23)

**The proof is light:** under a page, elementary, and a referee would likely call it routine. The one idea is that
n + a(n) and the values of a are complementary, which gives a closed rule for A085262.

## The 5 checks
- [x] **1. Published as open.** [A367039](https://oeis.org/A367039), Neal Gersh Tolunsky, Nov 02 2023, comment:
  "It appears that A085262 gives the distinct values of this sequence (except for the initial zero)." Still there on
  2026-12-23 (revision #22, Nov 04 2023).
- [x] **2. Still open: no proof found (searched 2026-12-23).** Log and gaps below.
- [x] **3. Whole statement.** Every term, no exceptions. Also proved: the entry's "The sequence is nondecreasing", and
  the rule A085262(k+1) = k + (smallest term of A085262 that is ≥ k).
- [x] **4. Lean 4.** `TolunskyLargestIndex.lean`, exit 0, no warnings; no sorry, native_decide or added axiom.
  `#print axioms` for all six final theorems: [propext, Classical.choice, Quot.sound]. Full log: `lean.log`.
- [x] **5. Statement match.** Side by side below.

## Side by side
| OEIS | Lean |
|---|---|
| A367039: a(1) = 0, a(2) = 1 | `A367039 1 = 0`, `A367039 2 = 1` (fields `one`, `two` of `IsA367039`) |
| a(n) is the largest index < n not equal to i ± a(i) for any i = 1..n−1 | `IsGreatest {j \| 1 ≤ j ∧ j < n ∧ ∀ i, 1 ≤ i → i < n → (j:ℤ) ≠ i + a i ∧ (j:ℤ) ≠ i - a i} (a n)` for `n ≥ 3` |
| A085246: a(1) = 1 | `c 1 = 1` |
| a(A(n+1)) = a(n) + 1 | `∀ n ≥ 1, c (B (n+1)) = c n + 1` |
| a(m) = 0 for all m not found in A | `∀ m ≥ 1, (∀ n ≥ 1, B n ≠ m) → c m = 0` |
| A085262: a(n+2) = a(n+1) + A085246(n) + 1 | `∀ n ≥ 1, B (n+2) = B (n+1) + c n + 1` |
| a(2^(n−1)+1) = 2^n | `∀ n ≥ 1, B (2^(n-1)+1) = 2^n` |
| first term 1 | `B 1 = 1` |
| "Indices of nonzero terms of A085246" | `∀ n ≥ 1, B n = Nat.nth (fun m => 1 ≤ m ∧ c m ≠ 0) (n-1)` |
| A085262 gives the distinct values (except for the initial zero) | `IsHannaPair c B → ∀ n ≥ 1, Nat.nth (fun v => v ≠ 0 ∧ ∃ m, 1 ≤ m ∧ A367039 m = v) (n-1) = B n`, and the same as an equality of sets |

- **Neither definition is vacuous.** Lean proves that A367039 exists as defined (`isA367039`), that a pair (c, B)
  exists (`exists_hannaPair`), and that the pair is unique from index 1 on (`hannaPair_unique`).
- **Misprint in A085246.** Its name says "A026835" where A085262 is meant: A026835 is an unrelated partition triangle,
  and A085246's own example says "The indices 1,2,4,7,8,12,... form A085262". Read that way, the recursion reproduces
  all 66 published terms of A085262 and the first 40 of A085246.
- `Nat.nth` counts from 0. `A367039 0 = 0` is a placeholder; no statement uses it.

## Proof in short (full version: PROOF.md)
1. a(n+1) is n if n is not of the form i + a(i), and a(n) otherwise. The "−" hits never matter.
2. So the values above 1 are exactly the numbers missed by i + a(i), and those are k + ⌈k⌉, where ⌈k⌉ is the
   smallest value ≥ k.
3. Then consecutive values differ by 1 + (⌈n+1⌉ − ⌈n⌉), which is Hanna's recursion.

## Numerics
`probe.cpp` generates A367039 from its definition and A085262 from Hanna's recursion separately. For 20,000,000 terms
all 10,000,000 distinct nonzero values equal A085262 in order. The 10,000 b-file terms match.
Run: `g++ -O2 -o probe probe.cpp && ./probe 20000000 b367039.txt` (3 s; b-file from oeis.org/A367039/b367039.txt).

## Openness log (all 2026-12-23)
- OEIS: entries A367039, A085262, A085246, and the related A359807, A367026, A094591, A037988, A272729, A087157. None
  states a proof. A367039's only link is its b-file. Data search for A085262, for it shifted by ±1, for its first
  differences and for the run lengths: only A085262 itself.
- trureturing, origin/dev 5529badad: `A367039`, `A085262`, `A085246`, `Tolunsky` in the whole repo. No hit.
- Solver repos, grepped in full for the three A-numbers: 66 clones dated today on this box (another lane's; includes
  the brief's repos, formal-conjectures, formal-papers-2026 and alphaproof-nexus-results), plus fresh clones of
  Kazeshima/solved-problems (66356f4) and aadrianvv/kiwi-math-slopdrop (62732ccf). The only hits are digits inside
  hex constants in Left to Solve files.
- Left to Solve: no file path among 182,824 (b20178e) contains any of the three numbers; issue, PR and code search by
  number: none. `Tolunsky` gives other sequences. It has a proof for A359807, a different rule (largest a(i)+i below n).
- GitHub-wide issues, PRs, code and repos for each A-number: only LODA and jOEIS programs, an OEIS data dump, and
  digit runs. LODA's program for A367039 computes it from A085262, which is the conjecture used as a formula, not a proof.
- arXiv API: the three A-numbers and `Tolunsky`: 0. Zenodo API: the same: 0; keyword searches `phutball`,
  `Lambek-Moser`, "Hanna self-describing sequence", "largest index sequence": nothing related by title.
- Web: four searches, by id and in plain words. No proof found.
- **Gaps.** cdev9/oeis-proof-notes returns 404. arXiv full text was not searched beyond its API. The A359807 proof on
  Left to Solve was not read.

## Referee
None yet: only the Lean kernel and the author of this file have checked it.
