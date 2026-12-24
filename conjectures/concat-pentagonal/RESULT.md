# concat-pentagonal — RESULT (2026-12-23)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Status: settled (disproved).** Schoenfield's 2015 formula for OEIS A264776 holds for 7 ≤ n ≤ 14 and first fails at n = 15:
the true a(15) has 7165 digits, while the formula gives a 7168-digit number. Lean-checked.

**Weight: light.** The disproof is one finite counterexample found by running the definition six terms past the last listed one
(OEIS lists a(1)..a(8)). A few seconds of big-integer arithmetic finds it. The conjecture is an "it appears that" comment on
a base-10 sequence. The scout probe stopped at n = 14, one term before the failure.

## The five checks
- [x] 1. **Published as conjectural.** https://oeis.org/A264776 (fetched 2026-12-23, revision #21, Jul 14 2019):
  `%C It appears that a(n) = ceiling((a(n-1) + 5/12)*10^(7*2^(n-6))) for n >= 7. - Jon E. Schoenfield, Nov 24 2015`
- [x] 2. **No earlier settlement found** (log below).
- [x] 3. **Whole statement settled:** the claim is "for n >= 7", and n = 15 is a counterexample.
- [x] 4. **Lean 4**, no `sorry`, no `native_decide`, no new axioms. Big-integer steps use `decide +kernel`.
  `schoenfield_false` and `a15` both depend on [propext, Classical.choice, Quot.sound]. Full log: `lean-check.log` (exit 0).
- [x] 5. **Lean statement matches the source** (table below).

## Side by side
| OEIS | Lean |
|---|---|
| pentagonal: (3n^2 - n)/2 | `IsPentagonal m := ∃ k, m = (3 * k ^ 2 - k) / 2` |
| concatenation of a(1) ... a(n) | `concat l := Nat.ofDigits 10 (l.reverse.flatMap (Nat.digits 10))` (Mathlib digit lists are least significant first, hence `reverse`) |
| a(n) is least number > 0 such that ... | `IsA264776 a := ∀ n, IsLeast {x \| 0 < x ∧ IsPentagonal (concat ([a 1, ..., a n] ++ [x]))} (a (n + 1))` |
| the sequence itself | `A264776` (greedy `sInf`), with `isA264776 : IsA264776 A264776`, so the result is not vacuous |
| a(n) = ceiling((a(n-1) + 5/12)*10^(7*2^(n-6))) | `Formula a n := (a n : ℤ) = ⌈((a (n - 1) : ℚ) + 5 / 12) * 10 ^ (7 * 2 ^ (n - 6))⌉` |
| for n >= 7 (**false**) | `schoenfield_false : (∀ n, 7 ≤ n → n ≤ 14 → Formula A264776 n) ∧ ¬ Formula A264776 15 ∧ ¬ ∀ n, 7 ≤ n → Formula A264776 n` |

`a15` also proves, for any `a` with `IsA264776 a`, that a(15) equals the explicit term `x15` and has 7165 digits.

## Openness log (all 2026-12-23)
- trureturing mirror, HEAD 5529badad: grep A264776 → 0 files.
- 66 shallow clones grepped for A264776 → 0 files. They cover the scout-3 peer list, all repos named in the brief except the one
  below, a full checkout of lefttosolve2/open-math-agents (25,792 files), and epoch-research/LeanOpenProblems.
- `cdev9/oeis-proof-notes`: GitHub reports no such repository, so it was not checked.
- `gh search` prs / issues / repos for A264776 → 0. `gh search code` → an OEIS data scrape; the other paths returned look like
  unrelated number or hash matches (judged by path, not opened).
- Issue/PR search in open-math-agents, formal-conjectures and trureturing ("A264776", "pentagonal concatenation") → 0.
- Zenodo API: "A264776" → 0 records. "pentagonal concatenation" → 7,029 loose matches, first five titles unrelated.
- arXiv API: "concatenation" with "pentagonal" or "polygonal numbers" → nothing relevant.
- Full text of arXiv 2607.24832 (Fried), math/0409509 (Stephan) and 2608.11941 (OEIS Open) → no mention of A264776.
- OEIS entry links: only Wikipedia's "Pentagonal number".
- Siblings A264738, A061109, A061110, A264733, A264777, A264804, A264842, A264848, A264849, A261696, A051671: no proof and no
  comparable formula. A261696 (squares) has comments saying its similar digit pattern is interrupted at some terms.
- Not searched: Google Scholar; the SeqFan archive beyond one thread page.

## Independent checks
- `verify.py` (stdlib, 13 s): builds a(1)..a(15) from the definition, trying every length from 1 digit up. It matches the
  8 listed OEIS terms, agrees with the formula for n = 7..14, and gives 7165 digits against 7168 at n = 15.
- `witness.py` (under 1 s): checks only the counterexample, using the formula, `k15.txt` and digit strings.
- A separate gmpy2 search by square roots found the same 7165-digit extension at n = 15.

## Suggested OEIS wording (not posted)
"The formula holds for 7 <= n <= 14 but fails at n = 15: a(15) has 7165 digits, whereas the formula gives a number with 7168 digits."

Files: PROOF.md, ConcatPentagonal.lean (also /Users/aadi/code/conjectures-lean/Conj/ConcatPentagonal.lean), lean-check.log,
verify.py, witness.py, k15.txt.
