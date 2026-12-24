# secretary-exceptions (OEIS A306480): DISPROVED, light, with a counting caveat

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Date: 2026-12-23. The task was to prove the repaired formula. It is false, so this is a counterexample.

**Result.** k0 = 69225339976850 is a term of A306480 that the entry omits. 2 k0 - 1 is not the denominator of any
convergent of 1/e, so `(d+1)/2` fails for every choice of convergent indices, including Corbelli's.

## Counting caveat (decide before counting it)
- The threshold at k0 is 25466579385587, which is **already the 6th listed term of A277603** (exceptional Bobo
  numbers, Kifowit, 2016). That entry also describes the "Type-2" family (odd multiples m >= 3) causing the failure.
- The terms of A306480 are exactly floor(e r) for r in A277603 (PROOF.md section 3, a short paper proof).
- Towell's `queelius/lefttosolve-ledger/evidence/bobo` (2026-12-20) characterizes the exceptional Bobo numbers.
- No source I found mentions A306480 or the secretary problem next to these. Read strictly, the brief's rule
  "a general theorem that implies the claim = already settled" may still rule this out. New here: the translation,
  the observation that A306480 is missing terms, and the Lean proof. The bad number itself is not new.

## Reading pinned
Source, https://oeis.org/A306480 (%F, Giovanni Corbelli, Jul 23 2021): "Empirical observation: a(n) = (2*d(6k+3)+1)/2,
where d(m) is the denominator of the truncated continued fraction [a_0;a_1,a_2,...,a_m] of 1/e."

- As printed it is a half-integer, never an integer (`printed_not_integer`).
- (d+1)/2 at zero-based index 6n+2, n >= 1 (the (6n+3)-th convergent counting from 1) matches 12 of 12 listed terms.
  The other candidates tried, including zero-based 6n+3, match 0 of 12 (`readings.py`).
- The disproof does not depend on the index choice.

## The five checks
1. **Published by someone else:** yes, quote above. It is labelled "Empirical observation", not "Conjecture".
2. **Open today:** no source found that settles it for A306480; see the caveat. Searches below.
3. **Whole statement:** yes, refuted for every choice of convergent indices.
4. **Lean:** passes, exit 0, no sorry / native_decide / new axioms (`lean.log`, with file hash).
5. **Statement match:** table below.

| Source | Lean |
|---|---|
| A054404(n), the r maximizing (r/n)(1/r+...+1/(n-1)) | `A054404 n`: greatest r < n maximizing `P n r` over the rationals; `P n 0 = 1/n` |
| k with A054404(k) != floor(k/e - 1/(2e) + 1/2) | `IsTerm k` (k >= 1, real floor, `exp 1`) |
| d(m), denominator of [a_0;...;a_m] of 1/e | `d m = (Real.convergent (1 / exp 1) m).den` |
| a(n) = (d+1)/2 at index 6n+2 | `corbelli_repaired_false` (negation) |
| any index choice | `sequence_formula_false`, `formula_false` |

**Not in Lean:** that A306480 = {floor(e r) : r in A277603}, and that k0 is the first omitted term.

## Numerical checks
- Literal argmax with exact fractions agrees with the A054404 b-file for n <= 250 (`literal.py`).
- S(r0,k0) - 1 = -1.1366e-31 at 80 digits; interval arithmetic gives the same sign (`exc_check.py`).
- Omitted terms below the last listed one, found by searching odd multiples of convergent pairs: 69225339976850,
  159369866841890525, 499490581559785233122, 2044983154806472239521669, 10597350024918281817228694082,
  67802988852826905608842889987165, 524937342993089810206582473701815730.

## Literature opened
- arXiv 2606.19298 (Sanchez Galan): the threshold is p when p/q is a convergent of 1/e, q >= 3. Not the exception set.
- arXiv 2608.24552: asymptotic rounding laws, valid away from the rounding boundary. Not the exception set.
- arXiv 2611.19541 (Grau Ribas, Sanchez Galan): second-order asymptotics. No mention of A306480 found.
- A277603, A242679, Kifowit's denver.pdf and sheboy2.pdf; Towell's bobo/README.md (in part).

## Searches (all 2026-12-23)
- trureturing mirror (fetched today): A306480, A054404, A277603, the three arXiv ids, "secretary problem", Corbelli. None on this.
- GitHub-wide code, issues/PRs and repos for A306480, A054404, A277603: nothing on this claim. A LODA program encodes the
  formula for A306480 and so would inherit the error.
- Left to Solve (secretary, bobo) and formal-conjectures (secretary): nothing on this claim seen.
- Cloned and grepped for A306480/A277603: 13 repos, including Kazeshima/solved-problems, both oeis-conjecture-proofs repos and
  joaquimmj. Hits only in lefttosolve-ledger and a snapss-dev dead-end note on A136616. `cdev9/oeis-proof-notes` no longer
  resolves. The remaining repos in peers_list.txt were covered only by GitHub code search, not cloned.
- Zenodo API: 0 hits for A306480 and A277603; keyword queries were noise and one returned HTTP 500.
- OEIS: data shifted by +/-1, first differences, thresholds (this found A277603). Web: plain-words and A-number searches.

## Difficulty
**Light.** One explicit counterexample, a harmonic-sum bound and the convergent inequality |x - p/q| <= 1/q^2.
