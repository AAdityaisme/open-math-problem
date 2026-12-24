# within-two-permutations: A000898 (Myerson 2003)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23. **Status: settled (true), full statement in Lean. The proof is light: about half a page.**
Not claimed as a first: the argument is elementary and may be known informally.

## Statement, side by side

| Source ([A000898](https://oeis.org/A000898), comment, Gerry Myerson, Aug 06 2003) | Lean (`WithinTwoPermutations.main`) |
|---|---|
| "It appears that this is also the number of permutations of 1, 2, ..., n+1" | `∀ n : ℕ, Nat.card {σ : Equiv.Perm (Fin (n + 1)) // ...} = A000898 n` |
| "such that each term (after the first)" | `∀ i : Fin (n + 1), 0 < (i : ℕ) →` |
| "is within 2 of some preceding term." | `∃ j, j < i ∧ \|((σ i : ℕ) : ℤ) - ((σ j : ℕ) : ℤ)\| ≤ 2` |
| Entry name: "a(n) = 2*(a(n-1) + (n-1)*a(n-2)) for n >= 2 with a(0) = 1"; a(1) = 2 from the data | `A000898 0 = 1`, `A000898 1 = 2`, `A000898 (n+2) = 2 * (A000898 (n+1) + (n+1) * A000898 n)` |

- Values are `0..n` in Lean and `1..n+1` in the source; only differences matter.
- The comment says "Verified for n+1 <= 6". Its example "a(4) = 20" is the count for permutations of 1..4, which is
  a(3) with the entry's offset 0; the stated `n+1` matches the data.
- Extra: `count_succ` proves the recurrence for every window `k`
  (e.g.f. `exp(2(x + x²/2 + ... + xᵏ/k))`; `k = 3` is A324591, whose entry has no such comment).

## The five checks

- [x] **1. Published as open by someone else.** "It appears", quoted above; live entry read 2026-12-23.
- [x] **2. Still open today**, as far as the log below reaches.
- [x] **3. Whole statement.** Every `n`.
- [x] **4. Lean.** No `sorry`, `native_decide` or new axioms. `lean.log` has the full output.
- [x] **5. Lean matches source.** Table above.

## Openness log (all 2026-12-23)

Opened, no proof or statement of the result found:
- **OEIS:** A000898 (still "It appears"), and entries A324591, A000902, A047974, A376826, A057693, A000085.
  Searches: data from a(1), data +1 and -1, first differences, and the wording ("within 2 of", "preceding term"). No twin.
- **Links on the entry, full text scanned by keyword:** arXiv 1203.3786, 1302.6150, 1310.0988, 1804.05027, 2006.14070,
  2406.06036, math/0411250 (Banderier et al.), Cameron JIS 3, Roberts-Venkatesh. Those that mention the sequence do so for other objects.
- **trureturing** mirror at 975cf99c6; solver clones on disk (21 + 62 repos); fresh clones of markprizmic1-source,
  joaquinkeonimenendez-ops, joaquimmj, Kazeshima and snapss-dev. Only joaquimmj's raw OEIS crawl files match.
- **google-deepmind/formal-papers-2026:** file list (72,977 paths) has none of the related arXiv ids; contents not grepped locally.
- **GitHub-wide:** issues, PRs, code, commits, repos for the A-number and the phrase. The Lean hits opened (open-goat) are
  hex strings.
- **Left to Solve** catalog: 0 for A000898. **Zenodo:** 0 for the phrase.
- **Plain words / graph language:** the statement counts orderings of the square of a path with every prefix connected
  ("successive vertex orderings"). Nearest paper: arXiv 2604.07408v2, a general inclusion-exclusion formula for any connected
  graph, with the plain path (`2^(n-1)`, our `k = 1`) worked out. It does not treat path powers. 2206.13592v3 and
  2606.29157v2 do not either.

Not opened (gaps):
- Paywalled or print links: Alp-Kocer 2024, Brualdi-Ma 2015, Chow 2006, Donaghey 1976, Egge 2007, Larson, Lucas, Robinson,
  Riordan's letter, Knuth 5.1.4 Ex. 31. Titles and the papers citing them point to other objects.
- `cdev9/oeis-proof-notes` returns 404. The Semantic Scholar citation list for 2206.13592 was rate-limited.

## Numeric check

`check.py` (under a second): exact subset DP equals the recurrence for windows 1 to 4 and up to 16 values. The scout's
separate DP covers window 2 up to 19 values.

## Lean

File: `WithinTwoPermutations.lean` (same as `/Users/aadi/code/conjectures-lean/Conj/WithinTwoPermutations.lean`),
toolchain v4.35.0-rc2. Run: `slot.sh lean lake env lean Conj/WithinTwoPermutations.lean`, exit 0.

    'WithinTwoPermutations.main' depends on axioms: [propext, Classical.choice, Quot.sound]
    'WithinTwoPermutations.count_succ' depends on axioms: [propext, Classical.choice, Quot.sound]

Paper proof: `PROOF.md`. No independent referee has read it. Nothing committed, pushed or posted.
