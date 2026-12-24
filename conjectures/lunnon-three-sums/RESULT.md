# lunnon-three-sums: RESULT

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23. Solver: Claude Opus 5.6, research sub-agent of thread dfa5d50a. Nothing committed, pushed or posted.

**Status: settled (true as stated).** Lunnon's 2008 description of OEIS A140401 is correct for all n, with a full
Lean 4 proof. No Walnut was used. Not yet read by a second referee.

## The 5 checks

1. **Published as open.** Live A140401 entry, read 2026-12-23: FORMULA begins "It appears that this consists of…"
   (Lunnon, Jun 20 2008). No proof, comment or reference on the entry; its history has 5 edits, the last in 2014.
2. **Still open, as far as searched.** Log below.
3. **Whole statement.** Equality of sets, all six families, every positive integer.
4. **Lean.** `Conj/LunnonThreeSums.lean` (copy here), 871 lines, `lake env lean` exit 0, no errors or warnings.
   No `sorry`, `native_decide` or new axiom. Full log: `lean.log`:
   `'LunnonThreeSums.lunnon_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]`
5. **Statement match.** Below.

## Side by side

| OEIS (verbatim) | Lean |
|---|---|
| A140397: "a(n) = floor(3*phi*n) - 3*floor(phi*n) where phi = (1+sqrt(5))/2." | `A140397 n = ⌊3 * goldenRatio * n⌋ - 3 * ⌊goldenRatio * n⌋` |
| A140398: "Numbers n such that A140397(n) = 0"; A140399, A140400: = 1, = 2 | `{n \| 1 ≤ n ∧ A140397 n = 0}`, and 1, 2 |
| A140401: "Let S be the set of numbers formed from the sum of three distinct elements of A140398, or the sum of three distinct elements of A140399, or the sum of three distinct elements of A140400; sequence gives complement of S." | `S = threeSums A140398 ∪ threeSums A140399 ∪ threeSums A140400`; `A140401 = {N \| 1 ≤ N ∧ N ∉ S}` |
| "It appears that this consists of the following numbers: { F_{k}, F_{k} + F_{k-3}, F_{k} + F_{k-2}, F_{2k} + F_{2k-5}, F_{2k+1} - F_{2k-4}, F_{2k+1} + F_{2k-3} }, where F (A000045) are the Fibonacci numbers and k and other subscripts are restricted to positive values." | `lunnonList`: union of the six sets, each with its smallest subscript `1 ≤ …` |
| the claim | `theorem lunnon_conjecture : A140401 = lunnonList` |

Subtractions in `lunnonList` are on naturals, but `1 ≤ k - 3` etc. excludes truncation, and F_{2k+1} > F_{2k-4}.
The complement is taken in the positive integers (offset 1, first term 1).

**Numerics.** `brute.py` builds S from the literal definition with exact integer floors: for N ≤ 4000 the complement has
66 elements and equals the list; its first 53 are the OEIS data. The scout's probe matched to 60,000.
`dom.py` checks the finite tables and the norm description to 20,000.

## Openness log (2026-12-23)

- **OEIS, live:** A140397, A140398, A140399, A140400, A140401. Only links are b-file/table links. The one proof
  in the family is Shallit's Walnut comment on A140399 (2021), about abelian cubes in the Fibonacci word, not this claim.
- **OEIS dump:** target data, data ±1, first differences, and the list of S itself: only A140401 matches.
  No other entry cites A140401.
- **GitHub:** `search/issues` for all five A-numbers and `gh search code` for A140398–A140401: only program
  collections (joeis, loda) and unrelated hits.
- **Solver repos:** all 65 in `peers-shared/`: only OEIS crawl data in joaquimmj, nothing on this claim.
  trureturing (dev, commit a80e893e7, `Problems` and `Blueprint`): nothing.
- **Left to Solve:** issue/PR search and all directory trees. `statements/` complete, no hit; the `proofs/` listing
  is truncated by GitHub, but `proofs/oeis-a140401.lean` does not exist. `mo-140398` is a MathOverflow number.
- **formal-conjectures** OEIS folder, **Epoch OEIS Open** (all OEIS run trees and `metadata/oeis`), **cdev9**: no hit.
- **Zenodo API** (it answers now; the scout got 403): A140401, A140399, Lunnon, additive partition + Fibonacci,
  three distinct + golden, OEIS + Walnut, Wythoff sumset. Top 12 records each (all 13 for Lunnon), by title and metadata only: nothing on this
  claim. The phrase queries match loosely (thousands of hits), so this is a weak check.
- **Papers, full text searched for the A-numbers, "Lunnon", "three distinct":** arXiv 2006.04177 (Shallit, Wythoff
  sumsets), 2610.04842 (Ashburn), 2503.04122 (Walnut and OEIS), 2608.11941, 2605.22763, 2601.11757, math/9704220
  (Grabiner): no treatment.
- **Plain-words web searches:** the nearest work is the two-class theory of Chow–Long and Grabiner (sums of two
  distinct elements avoiding continued-fraction numerators).

**Not checked:** full text of Chow–Long 1999 (Ramanujan J. 3) and of Shallit's book *The Logical Approach to Automatic
Sequences*. Those are the two places a prior or more general result could sit.

## Is it light?

Fairly. The proof is elementary, about a page and a half: invariance under φ⁴, which is −1 mod 3, plus a finite check.
A Walnut user could probably decide the statement mechanically. What it adds is a reason: the exceptions are the
N whose norm N² + NM − M² lies in {1, 4, 5, 9, 11} or {−1, −4, −5}.
