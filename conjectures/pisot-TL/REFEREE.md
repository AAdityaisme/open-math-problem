# Independent referee review

All ten Lean statements match the live OEIS entries. One prose proof needs completion.
Verdicts concern the submitted results. Priority remains provisional.

| Entry | Verdict | Rule, first target index and coefficients in order of increasing lag from 1 |
|---|---|---|
| [A020736](https://oeis.org/A020736) | ACCEPT | ceiling (5,8), n≥4, (3,−3,2,−1) |
| [A020750](https://oeis.org/A020750) | FIX | floor (5,9), n≥5, (2,0,0,−2,1). Lean passes source review. Fix prose below. OEIS says 40000. |
| [A020745](https://oeis.org/A020745) | ACCEPT | floor (3,5), n≥4, (2,−1,1,−1). Both recurrence and GF listed. |
| [A020749](https://oeis.org/A020749) | ACCEPT | floor (5,8), n≥4, same. Since floor(25/3)=8, uniqueness gives A020745(n+1), proved by T_5_8_eq. Count once. |
| [A019489](https://oeis.org/A019489) | ACCEPT | strict (3,7), n≥4, (3,−2,1,−1). A077852 supplies the candidate, not the rounding proof. |
| [A019494](https://oeis.org/A019494) | ACCEPT | strict (4,10), n≥4, (3,−2,2,−2) |
| [A018923](https://oeis.org/A018923) | ACCEPT | strict (16,32), n≥6, (2,0,0,0,0,−1) |
| [A022039](https://oeis.org/A022039) | ACCEPT | strict (8,65), n≥7, (8,1,0,−1,−1,−1,−1) |
| [A010920](https://oeis.org/A010920) | ACCEPT | floor (3,13), n≥2, (5,−3). Exclude from novelty count. |
| [A048580](https://oeis.org/A048580) | ACCEPT | ceiling (3,10), n≥2, (4,−2). Exclude from novelty count. |

All offsets are 0. [A008776](https://oeis.org/A008776) fixes ordinary T and L.
Strict means ceiling minus one, distinct from floor at integral quotients (32²/16 gives 63 here).
IsStrictT literally uses the greatest integer ratio condition. Each iff proves existence and uniqueness.
All seven GF identities match both numerator and denominator, with unit constant denominator.
No finite upper bounds, sorry, admit, native_decide, axiom declaration, unsafe, implemented_by or extern found.
Only Mathlib imported. The 17 #print axioms commands are queries. No build or independent kernel check performed.

## Salem proof

PROOF.md §4 leaves “small” unbounded and compares against A instead of a. The Lean argument closes both gaps.
For n≥6 write P=A_n, B=A_(n+1), x=e_n, y=e_(n+1). The two invariant values sum to −36/13.
Expanding the residual gives R=(s−2)B−(1+s)y−36/13−x(sB−2P)−y((1−s)P−2B).
By e9_bounds and A9_ratio, P≥100, |x|,|y|≤.07 and B/P lies in [1.7219,1.7222].
The last two terms together have magnitude ≤(.38+.001+.001)P by w9_window, lines 1104–1124.
Hence .138P−1−36/13 ≤ R ≤ .912P+1−36/13, strictly between 0 and P−1.07 ≤ a_n.
Include these bounds and derive the ellipse and ratio estimates or explicitly cite the Lean lemmas.
The six early windows are direct. T_5_9_eq and A020750_recurrence quantify over every natural index.

## Priority checks

No earlier proof of the eight found in live OEIS notes/links, Left to Solve statement/proof filenames and PR searches,
the trureturing mirror (git grep), or the public GitHub material checked for KalleNikula-Gill, Kabiri and charlesreid1.
[charlesreid1](https://github.com/charlesreid1/pisot-recurrences) has size zero. Repository, PR and gist searches did not identify the 14 siblings. Overlap remains possible.
[ESZ](https://arxiv.org/abs/1609.05570) excludes the endpoints. [Output](https://sites.math.rutgers.edu/~zeilberg/tokhniot/oPisot1.txt) 24 and 180 treat nearest rounding for (3,13) and (10,34).
The residual signs bridge those cases to the last two entries. Neither is a literal endpoint theorem there.
[Boyd 1993](https://www.researchgate.net/publication/258834801) eq. (13) anticipates A022039 experimentally for a family, without proving this strict instance.
Older Boyd coverage incomplete. No claim of exhaustive priority verification.
