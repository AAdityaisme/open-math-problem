# ACCEPT — [A248148](https://oeis.org/A248148) with corrected lower limit

The program and data require h = 1. Including c(0) = 1 makes every residual negative, yielding a constant minimum. sum_eq_r proves the shifted sum. The sInf allows zero but a_pos excludes it for n ≥ 1, the offset. nonempty and a_mem justify the minimum. kimberling_A248148 gives exactly the integer step claim.

The integral recurrence and primitive check by differentiation. The summable majorant (2h+1)/4^h justifies integration. The ratio is strictly below 1/3 starting at h = 2, exactly enough for the tail inequality at k = 1. No floating-point dependency.

## REJECT as new — [A248178](https://oeis.org/A248178)

[Ohtsuka–Nakamura, Theorem 1 and Lemmas 1–2](https://fq.math.ca/Papers1/46_47-2/Ohtsuka_Nakamura.pdf) give the stated floor and strict endpoints at m = k+1. For N = 2^(n+1) ≥ 4 the only problematic equality would have odd j = k−1 and F(j) = N. Odd-index Fibonacci numbers modulo 4 cycle through 1,2,1, ruling this out directly. Thus the first j with F(j) ≥ N gives k = j+1. Minimality gives F(j) < 2N and F(j+2) > 2N. This confirms the step claim without a classification of Fibonacci powers of two. No Lean claim here.

## Scope

The Lean file matches the Conj copy byte for byte. No sorry, native_decide, axiom declaration, unsafe or implemented_by found. Builds reserved for the orchestrator. Web and Zenodo ID searches and local GitHub greps of markprizmic1-source/oeis-conjecture-proofs (9ce7229), joaquinkeonimenendez-ops/oeis-conjecture-proofs (fffebe4) and the-omega-institute/trureturing (9127fc3fb) found no prior proof of the accepted claim(s). This spot-check cannot establish priority.
