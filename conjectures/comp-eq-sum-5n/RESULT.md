# comp-eq-sum-5n (OEIS A305847, A305848): settled, with one correction at n = 1

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.
Updated: 2026-12-23

**Verdict.** Kimberling's bounds are proved for all n ≥ 1, except that the second chain's strict lower bound is false at n = 1
(equality) and true for n ≥ 2. The proof is **light**: one recursion and a strong induction, about a page. Count it as a small result.

## Counting bar
- [x] 1. **Published as open.** [A305847](https://oeis.org/A305847) and [A305848](https://oeis.org/A305848) (Kimberling, Jun 11 2018):
  "It appears that 2 - r <= n*x - a(n) < r and 2 - r < b(n) - n*y < r for all n >= 1."
- [x] 2. **Open on 2026-12-23**, as far as the searches below reach.
- [x] 3. **Whole statement settled:** first chain true as printed; second chain refuted as printed, and proved with ≤ for all n and < for n ≥ 2.
- [x] 4. **Lean 4:** no sorry, native_decide or new axioms.
- [x] 5. **Statement match:** side by side below.

## Side by side
| OEIS | Lean (`CompEqSum5n.lean`) |
|---|---|
| "increasing complementary sequences a() and b() … uniquely determined by the titular equation and initial value" | `structure IsSolution`; `isSolution` (existence), `unique` |
| program: `mex[list, start]`, `u = 5; v = 5`, a = {1}, b = {4} | `mex`, `prog`, `A305847`, `A305848` (offset 1) |
| x = (5 − √5)/2, y = (5 + √5)/2, r = y − 2 = golden ratio | `x`, `y`, `r`, `r_eq_goldenRatio` |
| 2 − r ≤ nx − a(n) < r, all n ≥ 1 | `main`, part 1 |
| 2 − r < b(n) − ny < r, all n ≥ 1 (**false at n = 1**) | `main`, part 3 (negation); `equality_at_one` |
| corrected: ≤ for n ≥ 1, < for n ≥ 2 | `main`, part 2 |

**Extra, not in the OEIS entry:** for n ≥ 2 the best lower constant is 7 − 4r = 0.5278…, attained at n = 4 (`sharp_lower`); the
upper constant r is best possible (`sharp_upper`).

## Proof idea (full version in PROOF.md)
With d(n) = nx − a(n) = b(n) − ny and k = a(n) − n, we have d(n) = r⁻²(d(k) + i) with i = a(n) − b(k) ∈ {1, 2, 3}; i = 3 happens only if
a(k+1) = a(k) + 1, which is exactly what keeps d below r.

## Lean status
`lake env lean Conj/CompEqSum5n.lean` (via slot.sh, full log in `lean.log`): exit 0, no errors or warnings.
`main`, `unique`, `sharp_lower`, `sharp_upper`, `r_eq_goldenRatio` each depend on [propext, Classical.choice, Quot.sound] only.

## Numerics
- `check.py`: exact integer arithmetic, n ≤ 2,000,000. Both bounds hold; equality only at n = 1.
- Greedy terms match both OEIS b-files (10,000 terms each); the evaluated Lean definitions match their opening terms.

## Openness log (all 2026-12-23)
| Where | Query or item | Result |
|---|---|---|
| OEIS | both entries, A305849, A001614, A118011; history pages of both | still "It appears"; the only links are b-files; Connell pair is 4n, unrelated bounds |
| trureturing mirror (fetched) | A-numbers, 2506.13337, "complementary equation" | only the Fokkink–Joshi anti-recurrence problem |
| Solver repos in peers_list.txt plus those named in the brief, cloned | A305847/8/9, "complementary equation" | no treatment of this equation. joaquimmj covers a(n) = a(n−1) + a(n−2) + g(b, n); vexpaer covers forbidden-sum sequences |
| GitHub-wide code, PRs, issues, repos | A305847, A305848, A305849, "complementary equation" | loda and joeis term programs, name lists; no proof |
| Left to Solve | A-numbers, "complementary equation" | no entry for these sequences |
| formal-conjectures (clone and issue/PR search), formal-papers-2026 (clone) | same | nothing |
| Zenodo API | Kimberling + complementary, "complementary equation(s)" | 25172515 (Gupta), 25468592 (Chen), 25365148 (Ashburn): other equations |
| arXiv API and web search (standard and extended) | complementary equation(s)/sequences, A-numbers | papers below |

Papers opened and searched for this equation or a theorem that implies it (none does):
- Ashburn, arXiv:2611.36931v1 and Zenodo 25365148: a(n) = 2b(n−s) − b(n−s−1) + kn + c.
- Fokkink–Joshi, arXiv:2506.13337: positive linear forms in blocks of k > 1 terms of b, no linear term.
- Kimberling–Moses, Fib. Quart. 57-5: Theorem 3.2 is about the limits of a(n)/n and b(n)/n, not bounds.
- Kimberling, JIS 24 and Fib. Quart. 49-3; Integers z104: other equations.
- Chen, Zenodo 25468592: a(n) = b(2n) + b(4n) + c.
- N. Gupta, alphaXiv, 20 Dec 2026 (abstract page only): a(n) = b(n) + b(n+k).
- Bosma et al., arXiv:2503.04122 (Walnut and OEIS): neither A-number appears.
- Ho, arXiv:2609.31336 (greedy queens): a different object.
- **Closest:** Fraenkel–Peled, "Harnessing the unwieldy MEX function", Theorem 4.3: if b(n) − a(n) is within O(1) of a line, so are a and b.
  Here that hypothesis is equivalent to the conclusion, and no sharp constants come out.

**Not checked:** `cdev9/oeis-proof-notes` and `lean4human/lean4human` do not exist under those names; Google Scholar was not searched;
the alphaXiv paper was read from its abstract page only.
