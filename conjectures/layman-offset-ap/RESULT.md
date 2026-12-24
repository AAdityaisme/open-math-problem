# A105266 (John W. Layman, 2005): SETTLED, true for all terms

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.
Updated: 2026-12-23

**Result.** The greedy sequence with no x < y < z, z − y = y − x + 1, is exactly the set of positive integers whose
base-3 representation satisfies Layman's (i) and (ii). Equivalently: n is a term iff ⌊(n−1)/3⌋ has no base-3 digit 1.
Paper proof: [PROOF.md](PROOF.md). Lean: [LaymanOffsetAp.lean](LaymanOffsetAp.lean). Not posted anywhere.

**The proof is light.** It is the classical Szekeres/Stanley base-3 argument with a one-bit carry, about a page. The
statement was public from April 2005, but it looks unattempted rather than hard.

## The five checks
- [x] **1. Published as a conjecture by someone else.** https://oeis.org/A105266, %C line, John W. Layman, Apr 15 2005:
  "It appears that {a(n)} consists exactly of those positive integers whose base-3 representation satisfies (i) only 0's
  follow a 1 and (ii) a final run of 0's must follow a 1."
- [x] **2. Open today, as far as searched (2026-12-23).** No proof found. Two papers could not be opened; see below.
- [x] **3. Whole statement.** Both inclusions, all terms.
- [x] **4. Lean 4 / Mathlib, no sorry, no native_decide, no new axioms.** Exit 0, full log in
  [lean-check.log](lean-check.log). `layman_conjecture` and `layman_exists`: `[propext, Classical.choice, Quot.sound]`.
- [x] **5. Statement matches.** Side by side below.

## Side by side
| OEIS A105266 | Lean |
|---|---|
| a(1)=1 | `a 1 = 1` |
| for n>1, a(n) is the smallest integer greater than a(n−1) such that … | `∀ n, 1 ≤ n → IsLeast {m \| a n < m ∧ OffsetFree (insert m (a '' Set.Icc 1 n))} (a (n + 1))` |
| no three terms x,y,z, x<y<z, satisfy z−y=y−x+1 | `OffsetFree S`: `∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → z - y ≠ y - x + 1` |
| base-3 representation | `rep n = (Nat.digits 3 n).reverse`, most significant digit first |
| (i) only 0's follow a 1 | `∀ u v, w = u ++ 1 :: v → ∀ d ∈ v, d = 0` |
| (ii) a final run of 0's must follow a 1 | `∀ u d k, w = u ++ d :: List.replicate (k + 1) 0 → d ≠ 0 → d = 1` |
| {a(n)} consists exactly of those positive integers | `{m \| ∃ n, 1 ≤ n ∧ a n = m} = {m \| 0 < m ∧ (i) ∧ (ii)}` |

- Natural-number subtraction is harmless here, because x < y < z.
- `layman_exists` proves that such a sequence exists, so the main theorem is not vacuous.
- Reading of (ii): if the representation ends in 0's, the digit just before that whole run is 1. This reading matches the
  greedy terms below 100,000.

## Openness searches (2026-12-23)
**Not opened (residual risk):**
- **Gerver–Propp–Simpson, Proc. AMS 102 (1988) 765–772.** AMS returned 403 or a block page. Indirect evidence that it does
  not cover this: the abstract as quoted by web search ("partitioning the natural numbers into sets free of arithmetic
  progressions of length 3"), and Propp's email attached to A006997, which lists its three sequences, all from the
  ordinary-progression partition. The paper also predates the 2005 conjecture, so only a general theorem could matter.
- **Propp, "What Are the Laws of Greed?", Amer. Math. Monthly 96 (1989) 334–336.** Academia.edu returned 403. It cites the
  paper above. Contents unknown.

| Where | Query | Outcome |
|---|---|---|
| OEIS entry | A105266, revision #6 (Sep 01 2024) | still "It appears"; no links, no proof |
| OEIS cross-reference | A003278 and its links list; A003277 and A006997 attached scans (one page of each read) | ordinary progressions only |
| Odlyzko–Stanley 1978 | text searched, partly read | ordinary progressions |
| Tseng 2011, arXiv 1107.1756 | theorem list and introduction read, text searched | homogeneous averages; no constant term found |
| Larsson 2012, arXiv 1206.5359 | §5 and §5.1 read | allows a constant term in the definitions, but gives no theorem for x + z = 2y + 1 |
| Kiss–Sándor–Yang 2017, arXiv 1710.01939 | Theorem 4 read | n ≠ kb − a with k ≥ 4; does not include k = 2 with an offset |
| Rolnick 1408.1940, Moy 1101.0022, base-3/2 paper 2007.09705 | text searched | no offset version found |
| arXiv API | "Stanley sequences"; greedy with x+z=2y; offset, shifted and almost arithmetic progressions; inhomogeneous greedy | nothing on this rule |
| Web (8 queries, 2 extended) | rule wording, x+z=2y+1, GPS, Laws of Greed | only the OEIS entry |
| Zenodo API | A105266; Stanley sequence; greedy/ternary wordings | nothing relevant by title |
| trureturing mirror (fetched today) | A105266; Layman | no A-number hit; the Layman files seen are other sequences (A119690, A193020, A196226) |
| Solver repos | 60 of the 61 in the scout's peer list, plus the brief's named repos, cloned and grepped for A105266 | 0 hits |
| formal-papers-2026 | GitHub code search only (clone failed) | no A105266 hit |
| GitHub code, issues, PRs, repos, commits | A105266 | loda-programs (a program) and Anon52MI4/oeis-alien (a list of names); no proof |
| lean4human repos | Layman, Greedy, Stanley, Ternary, ProgressionFree and others | names checked; opened StanleySequenceGrowthDichotomy, which is about ordinary progressions |
| open-math-agents, formal-conjectures | A105266, issues and PRs | none |
| cdev9/oeis-proof-notes | | could not check: 404 |

## Numerics
[check.py](check.py) runs the literal greedy rule. It equals Layman's condition and the ⌊(n−1)/3⌋ form for all
1,536 terms below 100,000.

## Recheck
`cd /Users/aadi/code/conjectures-lean && /Users/aadi/code/conjectures-scratch/slot.sh lean lake env lean Conj/LaymanOffsetAp.lean`
