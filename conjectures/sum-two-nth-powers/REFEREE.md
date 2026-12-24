# Referee report

**(B) ACCEPT the proof. (A) ACCEPT the disproof and REJECT the proposed identity.** The mathematics of (B) is light. Qualify the “still open” claim in RESULT.md. No explicit earlier resolution surfaced in this search, which cannot establish priority.

## Live comments, verbatim

[A366419](https://oeis.org/A366419)

    It appears that the number of distinct integers of the form x^(p^k) + y^(p^k) mod (p^k)^m for a prime p>2 and natural k is A121278(p)*p^(k-1)*p^(k*(m-2)) for m>1. For m=1 see A366418.
    It appears that the number of distinct integers of the form x^n + y^n mod n^m for an odd n, m>1 is A121278(n)*n^(m-2).

[A366420](https://oeis.org/A366420)

    It appears that the number of distinct integers of the form x^(p^k) + y^(p^k) (mod (p^k)^m) for a prime p>2 and natural k is A121278(p)*p^(k-1)*p^(k*(m-2)) for m>1. For m=1 see A366418.
    It appears that the number of distinct integers of the form x^n + y^n (mod n^m) for an odd n, m>1 is A121278(n)*n^(m-2).

## Statement and trust checks

[A121278](https://oeis.org/A121278) counts distinct sums modulo n². Lean defines it literally by `cnt n 2`. The image uses both complete residue ranges modulo n^m, sufficient by reduction even for negative inputs (`cnt_eq_ncard`). Only the computation uses `A121278_eq`, a proved reduction to inputs below n by binomial expansion. The two Lean files compared byte-identical. Static review only, no build. No sorry, native_decide, axiom declarations, unsafe or implemented_by. The supplied log lists only propext, Classical.choice and Quot.sound. Large decisions are explicit kernel checks for the 671 witnesses and the reduced 11² input pairs. Ordinary decide checks oddness.

`conjectureB` assumes exactly odd natural n and m > 1, including n = 1 and composites. `ConjectureA` matches both factors and exponents with k positive, the natural reading given k−1. Even including zero would leave the counterexample intact. `not_conjectureA` specializes at (11,2,2). Lean proves ≥671, not equality, and derives strict failure for every m > 1 by (B).

Independent exhaustive computation gave 51 and 671, against 51 × 11 = 561.

```python
for n in (11, 121):
    q = n**2
    powers = {pow(x, n, q) for x in range(q)}
    print(len({(a+b) % q for a in powers for b in powers}))
```

## Proof and prior art

No gap in PROOF.md. For n ≥ 3, n² < 3^n follows by induction since (1+1/n)² < 3. Thus two local nonunits give zero and can be replaced by (1,−1). CRT permits separate swaps. The quadratic term gains the required extra n by oddness, higher terms vanish even at the first step, and the linear coefficient stays invertible. Counting fibers gives the formula, with one residue for n = 1. The optional explanation in §3 uses the standard odd-prime principal unit fact, immediate under the p-adic logarithm since multiplying pℤ_p by p^k gives p^(k+1)ℤ_p.

[On Waring’s Number (mod m), Lemma 1(i), p. 3](https://www.math.ksu.edu/~cochrane/research/waringmodm.pdf#page=3) already lifts a sum with one unit from p^(e+1) for e = v_p(n) and exponent n. For each p dividing n, reduce the base representation from precision 2e ≥ e+1, replacing two nonunits as above. Lift to precision em for any target in that fiber and combine by CRT. This directly implies (B).

Web and [Zenodo](https://zenodo.org/records?q=A366419%20OR%20A366420%20OR%20A121278) searches found no specific proof or disproof. Zenodo records API returned zero matches. Shallow clones of markprizmic1-source/oeis-conjecture-proofs (9ce7229), joaquinkeonimenendez-ops/oeis-conjecture-proofs (fffebe4) and the-omega-institute/trureturing (c17e712a5) had no case-insensitive matches for the three A-numbers with prefix. This does not exclude unindexed work or other formulations.
