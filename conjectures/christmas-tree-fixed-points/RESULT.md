# christmas-tree-fixed-points: A368427

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Status: settled. The conjecture is true for every index.** (2026-12-23)

**The proof is light:** about a page, one induction on the last digit. The only idea is to track three numbers for each
word (entries before it in its row, entries after it, position minus value). A referee would likely call it routine.

## The 5 checks
- [x] **1. Published as open.** [A368427](https://oeis.org/A368427), Rémy Sigrist, Dec 24 2023, comment:
  "Apparently, A088163 \ {0} corresponds to the fixed points." Still there on 2026-12-23 (revision #20, Dec 28 2023).
- [x] **2. Still open: no proof found (searched 2026-12-23).** Log and gaps below.
- [x] **3. Whole statement.** Both inclusions, every index n ≥ 1.
- [x] **4. Lean 4.** `ChristmasTreeFixedPoints.lean`, exit 0, no warnings; no sorry, native_decide or added axiom.
  `#print axioms ChristmasTree.fixedPoints_eq`: [propext, Classical.choice, Quot.sound]. Full log: `lean.log`.
- [x] **5. Statement match.** Side by side below.

## Side by side
| OEIS | Lean |
|---|---|
| A367508: start from the chain "0 1" | `pattern 0 = [[[0], [1]]]` (`pattern k` is order k + 1) |
| one-subset chain gives (c_1)0, (c_1)1 | `children [c] = [[c ++ [0], c ++ [1]]]` |
| longer chain gives (c_2)0, ..., (c_s)0 and (c_1)0, (c_1)1, ..., (c_s)1 | `children (c₁ :: c₂ :: cs) = [(c₂ :: cs).map (· ++ [0]), (c₁ ++ [0]) :: (c₁ :: c₂ :: cs).map (· ++ [1])]` |
| A367562: the iterates "read by rows and converted to decimal", offset 1 | `A367562 m` = entry number m of orders 1, 2, 3, … flattened, through `val` |
| A053644: largest power of 2 ≤ n | `2 ^ Nat.log 2 n` |
| A368427: a(1) = 1, and for n > 1, a(n) = A053644(n) + A367562(n−1) | `if n = 1 then 1 else A053644 n + A367562 (n - 1)` |
| A088161: n rotated one binary place right less n rotated one place left | `(val (bin n).rotateRight : ℤ) - val (bin n).rotateLeft` |
| A088163: numbers where that is zero | `{n \| A088161 n = 0}` |
| "A088163 \ {0} corresponds to the fixed points" | `{n \| 1 ≤ n ∧ A368427 n = n} = A088163 \ {0}` |

- `A367562 m` reads from the first m orders only. They hold 2^(m+1) − 2 ≥ m words, so entry m is always there, and the
  proof shows the default value is never used.
- Lean also checks the first 66 values of A368427 and the terms of A088163 below 700 against the definitions.

## Numerics
`probe.py` builds the pattern from the definition, with no use of the recursion in the proof. Up to index 2^20 − 1
the 30 fixed points are exactly the nonzero n with equal rotations. The scout had reached 32,767. The same
construction matches all 8,191 terms of A368427's b-file. All 1,001 terms of A088163's b-file match the closed form.
Run: `python3 probe.py` (1 s).

## Related known results (not a proof of this)
- Knuth, TAOCP 7.2.1.6, exercises 73 and 74 (pre-fascicle 4a, free on Knuth's site): the first and last elements of a
  given word's row, and how many **rows** come before it. That is a rank formula for rows. No exercise that mentions
  the pattern compares a word's position with its value.
- A088163's own comment gives its closed form (2^n − 1 or A000975(2n)), without proof. Proved here as well.

## Openness log (all 2026-12-23)
- **OEIS:** A368427, A088163, A088161, A367508, A367562, A368428, and the siblings A368398, A368400, A368431, A368463,
  A367555, A367951, A367953, A363718. None states a proof. Data searches for A368427, its displacement a(n) − n, the
  fixed points and their differences, plus shifts by ±1 of both sequences: no twin entry.
- **trureturing** origin/dev, fetched today: no hit for either A-number or "christmas tree".
- **Solver repos:** 65 of 66 cloned and grepped (the brief's repos, Kazeshima/solved-problems, formal-conjectures,
  formal-papers-2026, the scout's peer list). No mention of A368427 or A088163. cdev9/oeis-proof-notes returns 404.
- **Left to Solve and formal-conjectures:** code, issue and PR search for both A-numbers: 0.
- **GitHub-wide:** code search finds A368427 only in sequence-generating code (joeis, OEIS-Python) and in unrelated
  files. One PR matches the pattern plus "OEIS" (spin-arb/knuth-fascicles #35); opened, it indexes Knuth's text.
- **Zenodo API:** 0 for both A-numbers. "Christmas tree pattern" gives one record, a dermatology case report.
- **arXiv:** no paper with "christmas tree pattern" in its metadata. Plain-words web searches: nothing.
- **Not checked:** Google Scholar, the full text of the 1951–1976 papers linked from A367508, and the printed Volume 4A
  (only the free 2005 pre-fascicle was read, as extracted text with garbled formulas).

## Files
`PROOF.md`, `ChristmasTreeFixedPoints.lean` (copy of `Conj/ChristmasTreeFixedPoints.lean`), `lean.log`, `probe.py`.
Nothing committed, pushed or posted.
