# A073720 (Cloitre, 2002): settled, proved

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-22. Lean-checked. Nothing pushed or posted. No human referee yet.

**Bottom line.** The whole "It appears" statement is true: the closed form and the description of every b(k). Barker's empirical
g.f. follows. The proof is an easy induction, so expect it to read as light.

## The five checks
- [x] **1. Published as open.** [A073720](https://oeis.org/A073720), Benoit Cloitre, Aug 30 2002: "It appears that for n>1 a(n)=( 47*5^(n-2)-3 )/4 and if 2*a(n-1)+1 < k < 2*a(n)+1, then b(k)= -a(n), if k = 2*a(n)+1 b(k)= +a(n)." Colin Barker, Jun 17 2013: "Empirical g.f.: -x*(3*x^2-5*x-1) / ((x-1)*(5*x-1))."
- [x] **2. Still open today**, as far as the openness log below reaches.
- [x] **3. Whole statement settled**, for all n > 1 and all k in the stated ranges.
- [x] **4. Lean 4, no sorry, no native_decide.** `TruncNestedWalk.lean`; axioms below.
- [x] **5. Statement matches**, side by side below.

## Openness log (all 2026-12-22)
| Source | Query | Result |
|---|---|---|
| OEIS live JSON | the entry and a search for entries citing it (the entry has no links) | no proof or "confirmed" comment; still revision 8 of 2013 |
| trureturing mirror, fresh `dev` | A073720 | none |
| Left to Solve issues and PRs | A073720 | none |
| google-deepmind formal-conjectures (issues, PRs, code, file tree), formal-papers-2026 (issues, PRs) | A073720 | none |
| Epoch LeanOpenProblems and its results repo (arXiv:2608.11941, 492 OEIS conjectures) | A073720, in full clones | not in the benchmark |
| GitHub code, PR and issue search | A-number, `47*5^(n-2)-3`, "theorem" | only copies of the entry and program ports |
| lean4human, all 7,424 repo names | Cloitre, A-number, trunc, nested, recurrence | 14 Cloitre repos, none on this sequence by name |
| Papers, full text: Fried 2410.07237, 2607.24832, JIS 25.4.3, JIS 26.1.8; Fokkink 2507.16956; Cloitre 2604.06237; Stephan math/0409509 | A073720 | not mentioned |
| Web search | recurrence plus closed form | nothing |

**Limits.** lean4human code is not indexed by GitHub code search (a known A-number returned nothing), so repo names were the only check there.
Stephan's 2004 list prints formulas rather than A-numbers; I searched it only for the A-number and `trunc(`. cdev9/oeis-proof-notes no
longer resolves. Not checked: OEIS edit history and pending drafts, Google Scholar.

## Side by side
| Entry | Lean |
|---|---|
| trunc(x) = floor(x) if x>=0, ceiling(x) otherwise | `trunc (x : ℚ) : ℤ := if 0 ≤ x then ⌊x⌋ else ⌈x⌉` |
| b(1) = 1, b(k+1) = b(k) - k*trunc(k/b(k)+1) | `b`, by recursion, with rational division |
| a(n) = successive absolute values taken by b(k) | `a n` = absolute value of `b (pos n)`, where `pos n` is the first index showing the n-th new absolute value |
| a(n) = (47*5^(n-2)-3)/4 for n>1 | `a_closed_form` (also proves 4 divides) |
| both clauses on b(k), n>1 | `b_description` |
| (sanity) `a` misses no absolute value of b and is increasing | `a_enumerates` |
| Barker's g.f. | `barker_gf` (denominator cleared) |

## Numerics
`check.py`: every k < 3·10^6, 0 failures of the b(k) description; the 10 values reached match.

## Axioms
```
'TruncNestedWalk.a_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'TruncNestedWalk.b_description' depends on axioms: [propext, Classical.choice, Quot.sound]
'TruncNestedWalk.a_enumerates' depends on axioms: [propext, Classical.choice, Quot.sound]
'TruncNestedWalk.barker_gf' depends on axioms: [propext, Classical.choice, Quot.sound]
```
