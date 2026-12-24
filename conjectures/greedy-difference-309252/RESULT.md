# A309252 (Robert Israel, 2025): SETTLED, true for all n

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.
Updated: 2026-12-22

**Result.** a(n+1) = a(n) + 3 unless n = 1 or n = 7·2^k − 3 for some k ≥ 0. Proved, with the exceptions exact ("iff").
Paper proof: [PROOF.md](PROOF.md). Lean: [GreedyDifference309252.lean](GreedyDifference309252.lean). Not posted anywhere.

## The five checks
- [x] **1. Published as a conjecture by someone else.** https://oeis.org/A309252, %F line:
  "It appears that a(n+1) = a(n) + 3 unless n = 1 or 7 * 2^k - 3 for some k >= 0. - Robert Israel, Dec 31 2025"
- [x] **2. Open today, as far as searched (2026-12-22).** No proof found; see the table.
- [x] **3. Whole statement.** All n ≥ 1, all k ≥ 0, both directions.
- [x] **4. Lean 4 / Mathlib, no sorry, no native_decide.** `#print axioms A309252.conjecture`:
  `[propext, Classical.choice, Quot.sound]` (same for `a_isLeast`, `closed_form`, `not_three_dvd`).
- [x] **5. Statement matches.**

| OEIS | Lean |
|---|---|
| a(1) = 1, a(2) = 2 | `a 1 = 1`, `a 2 = 2` (`a 0 = 0` is a placeholder; the rule only looks at indices ≥ 1) |
| a(n) is the least number … | `a (n+3) = sInf {k : ℕ \| …}`; `a_isLeast` proves the set is nonempty and `a (n+1)` is its least element |
| … not in the sequence so far | `∀ i, 1 ≤ i → a i ≠ k` (i < n+3) |
| … whose absolute difference from a(n-1) is not in the sequence so far | `∀ i, 1 ≤ i → (a i : ℤ) ≠ \|(k : ℤ) - (a (n+2) : ℤ)\|` |
| a(n+1) = a(n) + 3 unless n = 1 or 7·2^k − 3 | `1 ≤ n → (a (n+1) = a n + 3 ↔ ¬ (n = 1 ∨ ∃ k, n = 7 * 2^k - 3))` |

k = 0 is never a candidate: its difference is a(n−1) itself. So "least number" means the same with or without 0.

## Openness searches (2026-12-22)
| Where | Query | Result |
|---|---|---|
| OEIS entry, revision #28 (Jan 01 2026) | every link | only the b-file; cross-refs A001651, A005408 are number lists, no parent family |
| OEIS search | the rule's wording; terms 4,7,10,…,22,11,14,17,20,23 | only A309252 |
| trureturing mirror (fetched today) | `A309252`; "absolute difference" | none for the A-number; 10 file names seen for the phrase, none about this sequence |
| GitHub code, PRs, issues, repos | `A309252` | one relevant hit: loda-lang/loda-programs, a program for the terms, no proof |
| lean4human repos | A-number; greedy; greedy difference; greedy sequence; absolute difference; Israel; Wilson; least-number; step-three; … | nothing on this sequence (names only, repos not opened) |
| lefttosolve2/open-math-agents | `A309252` code, PRs, issues; wording | none |
| formal-conjectures, formal-papers-2026, snapss-dev/discoveries | `A309252` code, PRs | none |
| cdev9/oeis-proof-notes | | could not check: repo returns 404 |
| arXiv API | `A309252`; greedy + absolute difference + sequence | 0 hits; 3 hits, nearest is 2610.15860 (Slater–Vélez), a different rule judging by title and search summary |
| Web search (3 queries, one extended) | A-number, wording | only the OEIS entry |
| paulklemstine/Lean `GreedyDifference*` | seen in search | about greedy Sidon chains, unrelated |

Not searched: Google Scholar, the seqfan archive directly.

## Numerics
[check.py](check.py) runs the literal greedy rule: conjecture and block closed form both hold for n ≤ 20,000 (the scout reported 60,000).

## Also proved
- `closed_form`: a(n) = 3n + 3 − 7·2^k for 7·2^k/2 − 2 ≤ n ≤ 7·2^k − 3, n ≥ 2.
- `not_three_dvd`: the entry's first comment, a(n) mod 3 ≠ 0.
- Not formalized: the two comment lines listing exceptions to a(n) ≥ n and a(n) < 2n. They follow from the closed form.

## Recheck
`cd /Users/aadi/code/conjectures-lean && /Users/aadi/code/conjectures-scratch/slot.sh lean lake env lean Conj/GreedyDifference309252.lean`

Size: this is a short, elementary induction. The statement had been public for about a year.
