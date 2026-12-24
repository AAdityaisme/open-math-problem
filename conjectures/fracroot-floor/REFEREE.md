# Independent referee report

Nine recurrence results accepted. Two prior solutions excluded from novelty.
I read the live OEIS pages linked below. All start at 1. The ten Lean definitions
extend to natural numbers and agree on the OEIS domain, including the real root,
Int.fract, reciprocal and floor. Every lag, sign and coefficient matches.
The last column gives all failures at admissible indices through 30, independently
recomputed from the roots at 70 decimal digits. Each includes start minus one.

| Entry | Verdict | Root parameter and result | Recurrence failures |
|---|---|---|---|
| [A184534](https://oeis.org/A184534) | ALREADY-SETTLED | Cube root, 4. Valid from 8, start unspecified | 5,6,7 |
| [A184538](https://oeis.org/A184538) | ACCEPT | Fourth root, 3. Valid from 9, start unspecified | 7,8 |
| [A184628](https://oeis.org/A184628) | ACCEPT | 4. From 6, cube from 2 | 5 |
| [A184629](https://oeis.org/A184629) | ACCEPT | 5. From 15 | 10,12,13,14 |
| [A184630](https://oeis.org/A184630) | ACCEPT | 6. From 11, closed form from 5 | 7,8,9,10 |
| [A184631](https://oeis.org/A184631) | ACCEPT | 7. From 13 | 11,12 |
| [A184632](https://oeis.org/A184632) | ACCEPT | 8. From 7 | 6 |
| [A184633](https://oeis.org/A184633) | ACCEPT | 9. From 9 | 7,8 |
| [A184634](https://oeis.org/A184634) | ALREADY-SETTLED | 10. Outside the ten. Left to Solve proves recurrence from 12 | — |
| [A184635](https://oeis.org/A184635) | ACCEPT | n. From 5, 4n² from 2 | 4 |
| [A184636](https://oeis.org/A184636) | ACCEPT | 2n. From 5, 2n² from 2 | 4 |

## Scope and wording

- PROOF §4 should say “first evaluable at 5” instead of “claimed from 5”.
  OEIS gives no threshold. A184534 residuals are −1, 2, −1. Barker gives 12
  at 3 where a(3) = 7. Lean refutes the universal claim and proves the shift
  to a(n+1) for n ≥ 3. The numerator is divisible by 8 by parity.
- [A049347](https://oeis.org/A049347) starts at 0 with period 1, −1, 0.
  The A184630 numerator is divisible by 3 in each residue class, so Lean's
  integer division gives the exact quotient here too.
- Only A184534 and A184538 explicitly formalize recurrence failures in the main
  file. The other sharpness checks are numerical in the report. A184629 happens
  to satisfy the recurrence at 9 and 11. All four generating functions are paper only.
- Both main copies agree byte for byte. No hits for sorry, native_decide, axiom,
  unsafe, implemented_by or extern in either module. Static review only, no build.

## Prior work

[Stone](https://github.com/blakestone-x/math/tree/HEAD/A184534) covers A184534.
[Left to Solve](https://github.com/lefttosolve2/open-math-agents/blob/HEAD/proofs/oeis-a184634.lean)
contains recur and OMA.solution for A184634. Its recursive root listing was truncated.
No other relevant paths surfaced there or in the complete [HorneSci tree](https://github.com/HorneSci/oeis-proofs).
Local trureturing git grep hits were hexadecimal data and a hash. These checks
support provisional novelty only.
