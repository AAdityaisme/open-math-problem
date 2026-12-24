# light-bundle-b: A394343, A391137, A374318, A272934, A225294, A140488

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-22. Lane light-bundle-b, round 4. Nothing pushed or posted.

| Entry | Status | Counts |
|---|---|---|
| A394343 | already settled by others (Lean, 2026-12-11) | no |
| **A391137** | **proved, Lean-checked, no earlier proof found** | **yes** |
| **A374318** | **proved (both claims), Lean-checked, no earlier proof found** | **yes** |
| A272934 | already settled by others (2026-12-07; also follows from comments in A014741/A036236) | no |
| A225294 | already settled by others (2026-12-07); our Lean proof is independent but later | no |
| A140488 | already implied by the published formula in A140485 (June 2026); Lean-checked here | no |

Both counted proofs are short and elementary. A391137 reads like a contest problem, so an uncatalogued
solution could exist; none was found.

## A394343: already settled
joaquinkeonimenendez-ops/oeis-conjecture-proofs, commit fffebe412b (2026-12-11), `Oeisproofs/A394343.lean`,
theorem `term_mod_six`: every term k > 5 is 2 mod 6. We read the statement; we did not rebuild it.

## A391137: proved
- [x] 1. Source: https://oeis.org/A391137 (Stefano Spezia, Nov 30 2025): "It appears to be the union of {0, 3} and A005574."
- [x] 2. Open on 2026-12-22, within the searches listed below.
- [x] 3. Whole statement, both inclusions, all k.
- [x] 4. Lean: `A391137_conjecture`; axioms propext, Classical.choice, Quot.sound.
- [x] 5. Match:

| OEIS | Lean |
|---|---|
| "Numbers k such that the divisors of k^2 + 1 are all of the form m^2 + 1" | `IsA391137 k := ∀ d, d ∣ k^2+1 → ∃ m, d = m^2+1` |
| A005574, "Numbers k such that k^2 + 1 is prime" | `IsA005574 k := (k^2+1).Prime` |
| "union of {0, 3} and A005574" | `{k \| IsA391137 k} = {0, 3} ∪ {k \| IsA005574 k}` |

## A374318: proved
- [x] 1. Source: https://oeis.org/A374318 (Rémy Sigrist, Jul 04 2024): "Apparently, the sequence only contains 0's, 1's and 2's." and "Empirically, a(n) = 1 iff n belongs to A042963."
- [x] 2. Open on 2026-12-22, within the searches listed below.
- [x] 3. Whole statement, both claims, all n > 0.
- [x] 4. Lean: `A374318_conjecture`; same three axioms.
- [x] 5. Match:

| OEIS | Lean |
|---|---|
| "b_n(n+1) = 0, and for k = 1..n, if b_n(k+1) >= k then b_n(k) = b_n(k+1) - k otherwise b_n(k) = b_n(k+1) + k" | `IsRow n b` |
| "a(n) = b_n(1)" | `b n 1`, for any `b` with `IsRow n (b n)`; `isRow_run` shows such a row exists |
| only 0, 1, 2 | `b n 1 = 0 ∨ b n 1 = 1 ∨ b n 1 = 2` |
| "a(n) = 1 iff n belongs to A042963" (1 or 2 mod 4) | `b n 1 = 1 ↔ n % 4 = 1 ∨ n % 4 = 2` |

Count it as one conjecture entry (two claims, one mechanism).

## A272934: already settled
markprizmic1-source/oeis-conjecture-proofs, `notes/dec2026b/A272934.md`, commit 40e77ca2f9 (2026-12-07), full
proof. Each term also divides 2^(m+1) − 2, so it is in A014741, where Alekseyev (2012) already notes that all
terms > 1 are even. No Lean written.

## A225294: already settled
Same repo, `notes/dec2026b/short_results_dec8b.md`, commit 4b1a199a37 (2026-12-07): A ≡ 1 + x (mod 2). The
scout missed it because GitHub code search does not return that repo; a clone and grep did. Our Lean adds a
formal proof (`A225294_conjecture`, `A225294_existsUnique`), not a new result.

## A140488: already implied
A140485 states a(n+98) = a(n) + 420 for n ≥ 10 without hedging (Radcliffe, Jun 04 2026), with a periodicity
argument by Scheuerle (Jun 06 2026). A140488(n) = A140485(n+1) for n ≥ 3 (checked to n = 20000), so the claim is
the same formula shifted by one. No formal proof of either was found; `A140488_conjecture` is one.

## Checks run
- `check.py`: definitions reproduce the OEIS data; claims hold for A391137 k < 5000, A374318 n < 6000,
  A140488 n < 19900 (and fails at n = 8, so 9 is sharp), A225294 n < 40, A272934 m < 200000.
- `slot.sh lean lake env lean Conj/LightBundleB.lean`: no errors, no `sorry`, no `native_decide`.

## Openness searches, 2026-12-22 (raw output: `openness.log`)
- OEIS: all six entries, their cross-referenced and family entries, and edit histories.
- trureturing mirror at 9127fc3fb, by A-number, author and topic; its GitHub issues by A-number.
- GitHub code, issues/PRs and repos, all of GitHub and `lean4human`, by A-number and keyword.
- Clones grepped: 1337isnot1337, 1khvled, dvgyl, formal-conjectures, formal-papers-2026, HorneSci,
  joaquinkeonimenendez-ops, kolinhuang0427, markprizmic1-source, snapss-dev, wray-lee, ZhaoYiwei2005,
  epoch-research LeanOpenProblems and its results.
- Left to Solve, Zenodo by A-number (0 hits for A391137 and A374318), arXiv API, web search.
- arXiv texts grepped for the A-numbers: 2608.11941, 2410.07237, 2607.24832, 2605.22763, 2510.22805; JIS 29 Fried.
- Limits: `cdev9/oeis-proof-notes` returns "not found", so it was not checked. GitHub code search is
  incomplete, as A225294 shows. A proof published without the A-number could still be missed.
