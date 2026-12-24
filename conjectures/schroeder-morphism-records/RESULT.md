# schroeder-morphism-records: settled (true, for all terms)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Date: 2026-12-23. Target: scout-round4f #3. Proof: [PROOF.md](PROOF.md). Lean: [SchroederMorphismRecords.lean](SchroederMorphismRecords.lean), log [lean.log](lean.log).

## Statement vs source

| Source (OEIS, opened 2026-12-23) | Lean |
|---|---|
| [A229830](https://oeis.org/A229830): "Trajectory of 1 under the morphism 1 -> 12, 2 -> 1232, 3 -> 123432, 4 -> 12345432, etc.", offset 1 | `sigma k = range' 1 (k+1) ++ (range' 2 (k-1)).reverse`, `morph w = w.flatMap sigma`, `A229830 n` = n-th letter of `morph^[n] [1]`. `A229830_eq` proves every iterate is a prefix of it. All 87 OEIS data terms are checked in the file |
| [A104858](https://oeis.org/A104858): "Partial sums of the little Schroeder numbers (A001003)", offset 0 | `A104858 n = ∑ i ∈ range (n+1), A001003 i`, `A001003 n = Nat.smallSchroder (n+1)` (Mathlib's version has an extra leading 1). `A104858_gf` proves the g.f. printed on the OEIS page |
| Comment, Michael De Vlieger, Nov 13 2018: "Records at {1, 2, 5, 16, 61, 258, 1161, 5440, 26233, 129282, 648141, 3294864, ...}, which seems to match A104858." | `isRecord_iff : IsRecord A229830 p ↔ ∃ m, p = A104858 m`; `records_eq_A104858 : Nat.nth (IsRecord A229830) m = A104858 m ∧ A229830 (A104858 m) = m + 1` |

`IsRecord a p` means p ≥ 1 and a j < a p for all 1 ≤ j < p.

## The five checks
1. [x] **Published as open.** "seems to match", quoted above; the wording is an observation, not a formal conjecture.
2. [x] **Still open.** Nothing found; log and gaps below.
3. [x] **Whole statement.** Every m, both directions, with record values.
4. [x] **Lean.** Exit 0, no `sorry`, no `native_decide`, no new axioms; all four printed theorems use only propext, Classical.choice, Quot.sound.
5. [x] **Statement matches source.** Table above.

## How deep is it?
**Light.** About a page of generating functions. The length formula |σⁿ(k)| = [xⁿ]S^k is the standard kind of succession-rule argument for Schröder numbers (West; Banderier et al., Example 8).
The added step is counting the prefix before the first m+1. The Catalan analogue (A007001, 1->12, 2->123, …) has been stated as a fact on OEIS since 2009 (Adams-Watters). Describe this as confirming an OEIS observation, not as a theorem of note.

## Numerics (`search_check.py`)
- Direct word of 1,037,718 letters: all 11 records match.
- Exact letter counting: the position of letter m+1 equals the partial sum for every m ≤ 300. The scout had m ≤ 251.
- My partial sums match all 201 terms of the A104858 b-file.
- Length formula checked for k ≤ 7, n ≤ 6.

## Openness log (all 2026-12-23)
**Opened**
- OEIS A229830 (entry; first history page read, older pages keyword-searched for records, proof, A104858) and A104858. No proof or later comment on the claim. The other comment there, "records occur at A000111", is marked false by Sigrist.
- OEIS A007001, A001003, A006318: only the comments, links and formulas about morphisms, succession rules or records, plus all of A007001's. No mention of this morphism.
- Han, arXiv:2006.14070 (linked from A104858), text search: lists A104858 as a puzzle count, no morphism.
- Banderier et al., arXiv:math/0411250, text search: Example 8 has the rule (k) -> (0)…(k)(k+1)², counts only, nothing on positions or records. This is the paper Karttunen pointed to in the A229830 edit history (Dec 9 2013, "general principles"), when the claim there was still A000111.
- Deutsch et al., arXiv:math/0702638, text search: no morphism or records.
- Propp–Sloane 1994 email scan (linked from A007001), read: only suggests the Catalan analogue.
- Karttunen's A080237 notes, keyword search only: no hits for proof, record, Catalan or Schröder after line 30.

**Searched, no proof found**
- trureturing mirror at 63feb089: no A229830 or A104858.
- 65 of the 66 listed solver repos cloned and grepped for both A-numbers: none. `cdev9/oeis-proof-notes` returns 404, so it was not checked.
- GitHub-wide issues and PRs for A229830 and for A104858: 0. Code search: only sequence implementations and unrelated hash matches.
- Left to Solve and formal-conjectures, code and issues/PRs, both A-numbers: 0.
- Zenodo API: "A229830" 0 hits, "A104858" 0 hits; "Schroder numbers morphism" top 8 irrelevant. One site:zenodo.org web search found nothing.
- arXiv API, three Schröder + morphism/substitution/records queries: 0.
- OEIS data search: record positions shifted by ±1 have no entry; the differences give only A001003 and A080243.
- Four web searches, by A-number and in plain words: no source.

**Not opened:** West 1995 (Discrete Math. 146) and Brlek et al. 2005 (Discrete Math. 298), both cited on A006318.
West's paper is the likeliest place for the length formula; from its title and OEIS context it concerns counts, not first occurrences.
