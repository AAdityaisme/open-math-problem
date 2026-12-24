# A073720 — ACCEPT

[Live formula field](https://oeis.org/A073720/internal) · [History](https://oeis.org/history?seq=A073720)

> It appears that for n>1 a(n)=( 47*5^(n-2)-3 )/4 and if 2*a(n-1)+1 < k < 2*a(n)+1, then b(k)= -a(n), if k = 2*a(n)+1 b(k)= +a(n).
>
> Empirical g.f.: -x*(3*x^2-5*x-1) / ((x-1)*(5*x-1)).

Offset 1,2. Lines 18–33 implement b(1)=1, rational division with +1 inside truncation toward zero, and first appearances of distinct magnitudes. The dummy index zero is excluded. The initial signs are +, −, +, − with magnitudes 1,1,1,11. The block proof rules out division by zero.

Lines 207–235 give the exact quotient including divisibility, both signed ranges for every n>1, exhaustiveness and strict increase. Line 269 gives Barker's identity after multiplication by a denominator with constant term 1, hence a unit. No extra hypotheses.

Light proof. The truncation values 0, −1, 3 force each subsequent block and its successor magnitude 5m+3. The exceptional m=1 is computed separately. The first three coefficients and the homogeneous recurrence from degree four verify the generating function. No gap found.

## Scope and priority · 2026-12-22

The Lean copies match byte for byte. No sorry, native_decide, axiom declaration, unsafe or implemented_by found. Python checks passed. Source review only, with builds left to the orchestrator.

No earlier proof surfaced in the linked OEIS histories, web and site:zenodo.org searches by A-number, or case-insensitive A-number grep of shallow GitHub clones [markprizmic1-source](https://github.com/markprizmic1-source/oeis-conjecture-proofs) at 9ce7229, [joaquinkeonimenendez-ops](https://github.com/joaquinkeonimenendez-ops/oeis-conjecture-proofs) at fffebe4 and [trureturing](https://github.com/the-omega-institute/trureturing) at c17e712. This cannot establish priority or exclude work under other names.
