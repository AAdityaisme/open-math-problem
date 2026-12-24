# Referee report · 2026-12-22

Accept both proposed proofs. No earlier proof surfaced in the searches below. Priority remains provisional.

## [A391137](https://oeis.org/A391137) — ACCEPT

Offset 1 indexes the list beginning with 0. The set theorem at line 69 correctly quantifies over all natural values k. Since k²+1 is positive, its natural divisors exclude 0. The witness m=0 covers 1. [A005574](https://oeis.org/A005574) is exactly the primality predicate. Both inclusions are unconditional.

Section 1 is sound. A repeated prime would give (p−m)(p+m)=1, impossible for p>1. For distinct primes p<q, b<m<q forces the positive multiple m+b of q below 2q to equal q. The factorization gives consecutive roots, forcing the even prime 2 and then 5. Any extra prime factor would have to pair with both, impossible even allowing repetitions. The reverse direction covers 1, 10 and primes.

## [A374318](https://oeis.org/A374318) — ACCEPT

Offset 0 includes a(0)=0. The name specifies n>0. Lines 130–150 match the terminal zero, inclusive comparison, descending steps and output at 1. At n=1 the initial 0 becomes 1. At n=2 the output is also 1. The combined theorem at line 213 assumes a family satisfying precisely the defining recurrence for positive rows. Existence and output uniqueness follow from isRow_run and A374318_spec. The concrete theorems at lines 188 and 203 are unconditional even at zero, where run 0 0=0. [A042963](https://oeis.org/A042963) gives the stated residues.

Section 2 is sound. For k≥2, k+1≤2k−1 closes the induction. The final step allows 2. Either branch adds k modulo 2, so triangular-number parity detects exactly the value 1.

## Prior results

- [A394343](https://oeis.org/A394343) — ACCEPT as settled. [term_mod_six](https://github.com/joaquinkeonimenendez-ops/oeis-conjecture-proofs/blob/fffebe412b/Oeisproofs/A394343.lean#L72) uses the OEIS exclusion and k>5. The numerator is even since xy and gcd(x−1,y−1) have opposite parity.
- [A272934](https://oeis.org/A272934) — ACCEPT as settled. The [prior proof](https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/40e77ca2f9/notes/dec2026b/A272934.md) works. Doubling gives membership in [A014741](https://oeis.org/A014741), hence evenness above 1. Odd triangular count then forces residue 2 modulo 4.
- [A225294](https://oeis.org/A225294) — ACCEPT as settled. The [earlier note](https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/4b1a199a37/notes/dec2026b/short_results_dec8b.md) proves the parity claim. Section 3 independently pairs consecutive summands correctly and cancels a series with constant term 1.
- [A140488](https://oeis.org/A140488) — ACCEPT as implied. Both trajectories reach 13 at indices 3 and 4 respectively. The identical deterministic rule proves the shift forever, so the [A140485 formula](https://oeis.org/A140485) from index 10 applies from 9. Section 4 sketches the finite check supplied in Lean. For d=8, nondivisibility by 4 excludes divisibility by 8 throughout the residue class.

## Scope

Both Lean copies compared byte-identical. No sorry, native_decide, axiom declaration, unsafe or implemented_by found. The five axiom references are print commands. Relied on the orchestrator’s build and axiom results. No rebuild performed.

Searched both identifiers in fresh shallow clones of both cited repositories, GitHub code including lean4human, trureturing issues and Zenodo (zero records for each). Web searches included AoPS, IMOmath, olympiads.win and Math Stack Exchange with divisor and square-plus-one variants. [LODA](https://github.com/loda-lang/loda-programs/blob/main/oeis/391/A391137.asm) already uses a primality shortcut for A391137 without proving it. Searches can miss unindexed or differently phrased solutions.
