# ACCEPT — A273098

The mathematical argument is sound. Priority remains unverified. This is a source review only, with the Lean build and axiom output left to the orchestrator.

## Statement and source

The live [OEIS entry](https://oeis.org/A273098) gives offset 0,3. Rows begin at zero. Its comment defines the discriminator directly. Lean's natural indices run from zero through floor(n/2) inclusive, with unequal indices required to have unequal residues. The infimum ranges over positive natural moduli. The set is nonempty for every row because the half-row increases strictly and a modulus larger than its maximum works. For the target rows the proof supplies membership explicitly. The theorem quantifies over exactly the natural k ≥ 3 and gives the equality Israel proposed on May 15, 2016.

The two Lean files compared byte-for-byte equal. No sorry, admit, native_decide, axiom declaration, unsafe or implemented_by found. The three axiom matches are print commands.

## Collision audit

The known upper bound needs only separation. The even lower bound counts odd residues correctly. For odd m the proof is independent of any proposed adjacent pair. Three equal residues in the full row cannot all fold to one index. For D dividing m but not M+1, the two progressions are disjoint and already supply at least 2m/D indices. One more suffices.

- Case 0 uses an odd quotient at least three. Otherwise select a prime whose exponent in m exceeds that in M+1. After A fails the positive gap M+1−m is at most q and cannot equal q. This gives exactly the stated alpha range.
- B and C use a strict residue inequality at q and pq respectively. The identity for M times B supplies the extra p even when p divides L. In C use q as the factor multiplying the binomial coefficient. D combines coprime factors and excludes both progression memberships.
- E1 has unique mixed-radix representations in the second set, with maximum m−2. The first set has maximum p[P(pG+p−1)−1]−1 = M−p. The excess is P(p−1−G)−1. Its only nonpositive possibility forces M=14.
- E2 has index difference G(w−2) and twice the larger index is at most N since N−2(p−2−G)=p(G−1)+1+2G. Lucas and symmetry give equality modulo p, and both values vanish modulo G.
- E3 excludes powers of three including one by reduction modulo eight. Since h < ℓ ≤ G, ph < m. The residue of ph strictly exceeds that of M modulo Aℓ, and neither progression contains ph−1. At m=55 this gives index 21 in addition to the symmetric pair 54 and 9.

Minor editorial suggestion for PROOF.md — state explicitly that p is prime in F3 and that Lx is positive in F2. All applications meet these hypotheses.

## Priority spot-check

No earlier minimality proof located. Shallow clones of the GitHub oeis-conjecture-proofs repositories of markprizmic1-source (9ce7229) and joaquinkeonimenendez-ops (fffebe4), plus the-omega-institute/trureturing (c17e712a5), were searched for the A-number and title fragment. [Zenodo](https://zenodo.org/api/records?q=A273098&size=1) returned zero records by identifier. Web searches for GitHub, Zenodo, [AoPS 2008 shortlist material](https://artofproblemsolving.com/downloads/printable_post_collections/3959), and discriminator literature involving Moree, Sun and Haque–Shallit revealed no matching converse. The [binary recurrence literature](https://pure.mpg.de/rest/items/item_3266579/component/file_3266580/content) uses binomial divisibility in a different problem. Individual AoPS replies were not fully accessible. Describe minimality as apparently new pending a broader literature check.
