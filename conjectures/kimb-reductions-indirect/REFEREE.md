# Independent referee report

Verdicts concern the exact Barker identities. Priority of the underlying mathematics is a separate question.

- [A192313](https://oeis.org/A192313) **ACCEPT**. Constant coefficient of F(n−1). The table starts at F(0), and Mathematica indexes it from 1.
- [A192337](https://oeis.org/A192337) **ACCEPT**. Same table, coefficient of x, explicitly labeled in A192313.
- [A192345](https://oeis.org/A192345) **FIX** the write-up only. The title incorrectly says both “Constant term” and “A161516”. Its program points to [A192344](https://oeis.org/A192344), whose code repeats the wrong reference in a comment but computes the plus Binet formula of [A162516](https://oeis.org/A162516). It labels coefficient 0 as A192344 and coefficient 1 as A192345. Thus Lean correctly takes [x]P(n−1), giving 0,1,2,17 rather than 1,0,5,4. [A161516](https://oeis.org/A161516) is a q-series. Document both corrections.
- [A192374](https://oeis.org/A192374) **ACCEPT**. [A192373](https://oeis.org/A192373) starts its table at Q(1) and labels [x]Q(n) as A192374, without the halving used for A192375.

All four live entries have offset 1. All numerators and denominators match exactly, including signs and shifts. Lean sets the series constant to zero and reduces modulo X²−X−1. F matches [A157751](https://oeis.org/A157751) including reflection. P_binet and Q_binet give the two Binet identities after clearing denominators, with Q from [A162517](https://oeis.org/A162517).
Static scan of KimbReductionsIndirect.lean found only Mathlib imported and no sorry, native_decide, axiom declaration, unsafe, implemented_by or extern. The ten #print axioms commands are diagnostics. No build run.

## Priority caveat

[Left to Solve A192373](https://github.com/lefttosolve2/open-math-agents/blob/HEAD/proofs/oeis-a192373.lean) already proves, inside its solution, simultaneous remainder identities for P and Q. Its second and fourth coordinates give exactly the two desired x-coefficients before indexing. [A192344](https://github.com/lefttosolve2/open-math-agents/blob/HEAD/proofs/oeis-a192344.lean) also derives both P coordinates.
In fact the existing constant-term results imply both formulas immediately. Write A,B for the unshifted constant and linear coordinate series of either family. The recurrence gives 2zB=(1−3z²)A−I with I=1 for P and z for Q. Substitution gives the claimed zB for P and B for Q. Treat these as direct corollaries, not independent new mathematical discoveries. I found no explicit prior statement proving either target g.f. in those files.

Left to Solve A192338 and Kolte’s A192338/A192339 use x²=x+2. The former's A157751 family file concerns real roots. [Wiktorowicz’s Theorem A](https://oeis.org/A192232/a192232.pdf) concerns polynomial-in-index input sequences, and the A192245 note treats a different sequence. No matching proof surfaced in the entry links, local mirror grep, cached snapss-dev/discoveries scan, or HorneSci/oeis-proofs. These searches cannot establish priority.
