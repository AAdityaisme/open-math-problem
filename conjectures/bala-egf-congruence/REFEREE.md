# Referee report · 2026-12-22

- **ACCEPT [A193281](https://oeis.org/A193281)**. The even and odd moduli match Bala's formula. For odd n ≥ 3 the residue of a(n)−1 modulo n(n−1) is exactly n(n−1)/2, proving the stated sharpness.
- **ACCEPT [A246689](https://oeis.org/A246689/internal)**. The full modulus holds for every index. The general theorem covers m = r+1 ≥ 3.

Both live entries have offset 0,3 and begin 1,1,3. The first offset gives the starting index. The literal real powers agree with the analytic germs since the base is positive near zero and the logarithm vanishes to order m, canceling the pole of order m−1. The punctured expansion therefore determines the Taylor coefficients including the constant. `isEgf_c`, `exists_egf` and `IsEgf.unique` supply existence and uniqueness. Neither named theorem requires anything beyond the defining expansion and a natural index. Both prove integrality. Modulus zero forces equality at 0 and 1.

The Lean copies matched byte for byte. No sorry, native_decide, axiom declaration, unsafe or implemented_by appeared. The #print axioms commands are diagnostics. Source review only, with compilation left to the orchestrator.

## Argument and priority

No gap in PROOF.md. The binomial expansion is pointwise for each nonzero x, and nonnegative polynomial coefficients give the finite absolute majorant F(|x|). The factorial ratio eliminates j ≤ n−2. The linear coefficients of the remaining product sum to n−1 or n(n−1)/2. **Light**, a half-page argument since both product expansions already appear in OEIS.

- [Mathesis v2](https://zenodo.org/records/25457699) concerns powers of quadratic solutions and generating function identities for A119370, A167638 and A129509. Its source gives no applicable congruence.
- [Kallat, Corollary 32](https://arxiv.org/pdf/2610.15849#page=11) requires integral weights. The unique weights k[x^k]log F = k/ceil(k/m) include 3/2 and 5/2 respectively. The corollary cannot be invoked.
- [Prizmic's December note](https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/9ce7229/notes/dec2026/exp_xH_lemma_A251569.md) explicitly excludes both. Its fixed H = log(F)/x has coefficient 1/2 at degree m here. Credit its factorial argument. The change is to use varying integral products in place of H^j.
- Cloned and searched tracked text. Only the cited note matched in Prizmic (9ce7229). Neither A-number matched in [Menendez](https://github.com/joaquinkeonimenendez-ops/oeis-conjecture-proofs) (fffebe4) or [trureturing](https://github.com/the-omega-institute/trureturing) (dev c17e712a5).

No prior solution identified in the requested sources. This does not establish priority. Update the stale second-reader sentence in RESULT.md.
