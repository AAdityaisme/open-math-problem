# A268696 — FIX prose only

[Live comments](https://oeis.org/A268696/internal) · [History](https://oeis.org/history?seq=A268696)

> It appears that a(n) <= ceiling(sqrt(n)).

Sloane's exact wording is transcribed in RESULT.md under check 1, with the zero list abbreviated there. The full displayed list is [2, 3, 8, 13, 19, 28, 38, 51, 65, 82, 100, 121, 143, 168, 194, 223, 253, 286, 320, ...].

Offset 1,7. Lines 28–65 start at 1 and count equal terms inclusively over indices 1 through n before dividing by 2. Lines 367–375 and 445–488 prove the ceiling bound, floor bound iff outside S, ceiling equality on S, alternating second differences starting with 1, and exactly ten initial zero positions followed by S+1. S begins with 99 and continues with A035608(k)+21k+120 for k≥0. Line 536 verifies the [A035608](https://oeis.org/A035608) generating function. No extra hypotheses.

Restrict the count table and sweep to N≥6 as in Lean. At N=2 the table assigns C(1) both 4 and 2. The actual sweep from position 8 is 0,1,2,1,3 before the next zero. The printed even template would give nine terms. Check through position 38 directly, recording pre-zero counts (6,12,8,5,3,2,1). This suffices for induction. For clarity, in an even sweep the center gains three visits, in an odd sweep each middle value gains two, and both tails add two ones and one each of N−1,N,N+1. The square comparisons and threshold M=10 check out.

# A329981 — ACCEPT

[Live comments](https://oeis.org/A329981/internal) · [History](https://oeis.org/history?seq=A329981)

> The second difference of the positions of the zeros in the sequence appears to be eventually 6-periodic.

Offset 1,12. Lines 28–69 start at 0 at index 1 and use inclusive counts divided by 3. Lines 749–777 enumerate positive zero positions from ordinal 1, prove infinitude and give signed differences 0,4,−4,6,−2,2 starting at ordinal 3 for every cycle. This strengthens the conjecture without extra assumptions. The separate OEIS assertion about every value recurring is outside this claim.

The sweep works for N≥6. To make the compressed count update explicit, start at position 15 with counts (6,6,2). For positive low v, the floor increases by one precisely when N−v is odd, giving three visits then. Ordinary high values gain three visits. At N=3h+1 the center starts at 3h−1 and gains four visits, reaching 3(h+1). The last value starts with zero or one prior occurrence, so its visit returns to zero. The gap formula gives 2,2,6,2,8,6,8 for N=2 through 8, fixing the phase.

These are two distinct inductions using one method. The divisor-two parity split, exceptional tail and square estimates differ from the divisor-three stride-two pairing, merged center and six residue classes.

## Scope and priority · 2026-12-22

The Lean copies match byte for byte. No sorry, native_decide, axiom declaration, unsafe or implemented_by found. Python checks passed. Source review only, with builds left to the orchestrator.

No earlier proof surfaced in the linked OEIS histories, web and site:zenodo.org searches by A-number, or case-insensitive A-number grep of shallow GitHub clones [markprizmic1-source](https://github.com/markprizmic1-source/oeis-conjecture-proofs) at 9ce7229, [joaquinkeonimenendez-ops](https://github.com/joaquinkeonimenendez-ops/oeis-conjecture-proofs) at fffebe4 and [trureturing](https://github.com/the-omega-institute/trureturing) at c17e712. This cannot establish priority or exclude work under other names.
