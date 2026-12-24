# A268696 (Seelmann, Sloane) and A329981 (Sigrist): settled, proved

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-22. Lean-checked. Nothing pushed or posted. No human referee yet.

**Bottom line.** All of it is true.
- **A268696:** a(n) ≤ ⌈√n⌉ always, the floor bound fails exactly on Sloane's set S, and the zeros are S+1 after ten initial ones.
- **A329981:** the second differences of the zero positions are 6-periodic from the third term on (0, 4, −4, 6, −2, 2).

## The five checks
- [x] **1. Published as open.**
  - [A268696](https://oeis.org/A268696), Seelmann: "It appears that a(n) <= ceiling(sqrt(n))." Sloane, Feb 12 2016: "In fact it appears that a(n) <= floor(sqrt(n)) except when n belongs to the sequence S := [99, 120, 142, 167, 193, 222, 252, 285, 319, ...], which has second differences 1,3,1,3,1,3,... and is the sequence {99; A035608(k)+21*k+120, k>=0}. For these values of n it appears that a(n) = ceiling(sqrt(n))." Also: "The zeros occur at positions [2, 3, 8, 13, 19, 28, 38, 51, 65, 82, 100, ...], which apart from the initial terms appears to be S+1."
  - [A329981](https://oeis.org/A329981), Sigrist, Nov 26 2019: "The second difference of the positions of the zeros in the sequence appears to be eventually 6-periodic."
- [x] **2. Still open today**, as far as the openness log below reaches.
- [x] **3. Whole statements settled**, for all n.
- [x] **4. Lean 4, no sorry, no native_decide.** `SelfCountFloor.lean` (about 4 minutes to check); axioms below.
- [x] **5. Statements match**, side by side below.

These are two entries by different authors with one shared method. Whether they count as one or two is a ledger decision.

## Openness log (all 2026-12-22)
| Source | Query | Result |
|---|---|---|
| OEIS live JSON | both entries, A035608, A158416, A329982, A329984, A329985, A330004 | no proof or "confirmed" comment. Links are b-files and plots; A329985 also links Sloane's slides (not opened; the entry says they mention A329985) |
| trureturing mirror, fresh `dev` | both A-numbers, Seelmann, Sigrist, A035608 | nothing on these entries |
| Left to Solve issues and PRs | both A-numbers | none |
| google-deepmind formal-conjectures (issues, PRs, file tree), formal-papers-2026 (issues, PRs) | both A-numbers | none |
| Epoch LeanOpenProblems and its results repo (arXiv:2608.11941, 492 OEIS conjectures) | both A-numbers, in full clones | not in the benchmark |
| GitHub code, PR and issue search | both A-numbers, with and without "theorem" | only program ports |
| lean4human, all 7,424 repo names | Seelmann, Sigrist, Sloane, A-numbers, occurrence, ordinal transform, self-count, second difference, six-period, square root, zero position | none match |
| Papers, full text: Fried 2410.07237, 2607.24832, JIS 25.4.3, JIS 26.1.8 | both A-numbers, Sigrist | only a different Sigrist conjecture (A328564) |
| Web search | one query per entry | nothing |

**Limits.** lean4human code is not indexed by GitHub code search (a known A-number returned nothing), so repo names were the only check there.
cdev9/oeis-proof-notes no longer resolves. Not checked: OEIS edit history and pending drafts, Google Scholar.

## Side by side
| Entry | Lean |
|---|---|
| A268696: a(1)=1; a(n+1) = floor(m/2), m = occurrences of a(n) in [a(1),...,a(n)] | `A268696`; the literal recursion is proved as `A268696_def` |
| a(n) <= ceiling(sqrt(n)) | `A268696_le_ceil_sqrt`, with the real square root |
| a(n) <= floor(sqrt(n)) except when n is in S | `A268696_le_floor_sqrt_iff` (holds exactly off S) |
| S = {99; A035608(k)+21k+120, k>=0} | `S`; A035608(k) = k^2 + floor(k/2), checked against that entry's defining g.f. in `A035608_gf` |
| on S, a(n) = ceiling(sqrt(n)) | `A268696_on_S` |
| second differences of S are 1,3,1,3,... | `S_second_diff` |
| zeros are S+1 apart from initial terms | `A268696_zero_iff` (initial: 2, 3, 8, 13, 19, 28, 38, 51, 65, 82) |
| A329981: a(1)=0; a(n+1) = floor(k/3), k = number of terms equal to a(n) among the first n | `A329981`; the literal recursion is proved as `A329981_def` |
| positions of the zeros | `zeroPos j` = `Nat.nth` of {n ≥ 1, a(n) = 0}; infinitely many by `A329981_zeros_infinite` |
| second difference eventually 6-periodic | `A329981_second_diff_periodic`; explicit values in `D_values` |

## Numerics
`check.py`: n < 5·10^6 for both sequences, 0 failures (2,237 and 3,163 zeros).

## Axioms
```
'SelfCountFloor.A268696_def' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfCountFloor.A268696_le_ceil_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfCountFloor.A268696_le_floor_sqrt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfCountFloor.A268696_on_S' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfCountFloor.S_second_diff' depends on axioms: [propext, Quot.sound]
'SelfCountFloor.A268696_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfCountFloor.A035608_gf' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfCountFloor.A329981_def' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfCountFloor.A329981_zeros_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfCountFloor.D_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfCountFloor.A329981_second_diff_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
```
