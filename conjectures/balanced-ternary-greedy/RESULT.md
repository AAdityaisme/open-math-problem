# A343312 (Sigrist, balanced ternary greedy): both conjectures proved

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23. Status: **settled (proof), Lean checked.** Not published, not posted, not committed.

## Statement against source

Source: <https://oeis.org/A343312>, live revision #16 (Apr 15 2021), opened 2026-12-23.

| Source | Lean |
|---|---|
| "Lexicographically earliest sequence of distinct nonnegative integers such that for any n >= 0, the digits "-1" in the balanced ternary representation of a(n) correspond to digits "+1" in that of a(n+1)" | `IsA343312 a`: `Valid a` (injective, and `digit (a n) i = -1 → digit (a (n+1)) i = 1`), and every other valid `b` is larger at the first difference |
| the sequence exists | `existsUnique_A343312 : ∃! a, IsA343312 a` |
| "Apparently: the sequence preserves the number of digits in balanced ternary representation (A134021)" | `A343312_preserves_length : IsA343312 b → len (b k) = len k` |
| "Apparently: fixed points correspond to 0 and A007051" | `A343312_fixed_points : IsA343312 b → (b k = k ↔ k = 0 ∨ ∃ j, k = (3^j + 1)/2)` |

- `digit_spec` proves that `digit` and `len` are the balanced ternary digits and length: digits in {−1, 0, 1}, sum
  `n`, leading digit 1 for `n > 0`. `len 0 = 1`, as in A134021.
- A007051 is `(3^n + 1)/2` from `n = 0`: 1, 2, 5, 14, 41, …
- **Typo in the entry:** its %F line, `A343229(a(n)) AND A343228(a(n+1)) = A343228(a(n+1))`, has the containment
  backwards. It fails at `a(0) = 0, a(1) = 1`. The title, examples and data all need `= A343229(a(n))`, which is
  what is formalized.
- Also proved: `A343312_bijective`. The entry already argues this one, so it is not claimed as new.

## The five checks

- [x] **1. Published as open.** "Apparently" in the OEIS entry, quoted above. It is an observation, not a named conjecture.
- [x] **2. Open today.** Nothing found; log below.
- [x] **3. Whole statement.** Both claims, for all `n`.
- [x] **4. Lean.** No `sorry`, `native_decide` or new axioms. Main theorems use `propext, Classical.choice, Quot.sound`.
- [x] **5. Statement matches.** Table above.

## Lean

`/Users/aadi/code/conjectures-lean/Conj/BalancedTernaryGreedy.lean`, copied here with the full log `lean.log`:
0 errors, about 20 s. The warnings are deprecated names and linter notes.

## Numerical check

`explicit.py` compares the closed form in PROOF.md with a greedy run straight from the definition for
`n ≤ 88573` (all numbers of up to 11 digits), and with all 9,843 terms of the OEIS b-file. Both agree, and both
claims hold on that range. Output in `explicit.out`.

## Openness log (2026-12-23)

| Where | Query | Result |
|---|---|---|
| Web, plain words (the scout had not run it) | 5 searches: the definition in words, "greedy permutation … balanced ternary … preserves number of digits", A343312/A343313 with "proof" and "Lean", `site:zenodo.org` | OEIS entries only, no proof |
| OEIS entry and history | A343312 live, revisions to #16 | still "Apparently"; no edit since Apr 2021 |
| OEIS cross-entries and shifted data | full dump: citations of A343312/A343313, data runs | only the two entries cite each other; no twin |
| Zenodo API | "balanced ternary", with "permutation", A343312, and two on Sigrist / lexicographically earliest | worked from this box today; titles read, no match |
| arXiv API | "balanced ternary" (newest 60), and with "permutation" | no match, by title |
| GitHub issues and PRs | A343312, A343313, "balanced ternary permutation", "Sigrist balanced ternary" | none relevant |
| GitHub code | A343312, a343312 in Lean, "balanced ternary" in Lean | A-number hits are chance strings in data and certificates, judged by path; Lean hits are on other topics |
| Left to Solve, formal-conjectures, cdev9/oeis-proof-notes | A343312 | none |
| trureturing mirror (a80e893e7) | A343312/A343313 | none; its balanced ternary files are on Frank tiles |
| 65 shared peer repos, incl. formal-papers-2026 | A343312/A343313 | 2 hits, both inside hex hashes |

**Not covered:** Google Scholar was not queried directly, and Zenodo and arXiv were screened by title, not full text.

## How hard is it

**Light to moderate.** The method is elementary: an explicit formula for the position of each number, checked by
digit induction. The work was in finding the two orders that make each step raise the index by one. There is no
new technique, and the claims are small observations in one OEIS entry with no literature around them.
