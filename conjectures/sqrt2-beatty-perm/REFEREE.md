# ACCEPT — Hasler’s A355506 conjecture

The elementary proof works. The contribution is the greedy permutation argument. The complementary Wythoff pair was known. Priority remains uncertain. I reviewed the two byte-identical Lean sources without building them.

## Claim and indexing

[M. F. Hasler, July 4, 2022](https://oeis.org/A355506)

> A permutation of the positive integers (or of the nonnegative integers, if prefixed by a(0) = 0). It seems that all the odd numbers occur in order at indices A184119 and the even numbers occur in order at indices A136119, except for the initial 1 and 2.

All three start at 1. The offset fields are 1,2 for [A355506](https://oeis.org/A355506) and [A136119](https://oeis.org/A136119), and 1,1 for [A184119](https://oeis.org/A184119). The second field describes the location of the first term exceeding 1 in absolute value.

* Legal checks both orientations of the global inequality against earlier terms, exactly as Hasler’s PARI program does. The smaller value sets the distance threshold. isA355506_A355506 establishes attainment of the infimum.
* The sieve shifts positions starting at n plus the current nth value. Stability justifies the diagonal. Nat.nth uses rank n−1 among positive non-survivors.
* hasler_conjecture gives both initial values, both first positions, both formulas for every i ≥ 2 and strict increase. The partition follows from cover and w_ne_u, with parity_by_index making exhaustiveness explicit. This proves the permutation assertion too. The optional zero prefix is immediate by extension and is outside the Lean statement. The Lean function’s own index zero should not be used for that extension.

## Proof audit

The difference is known from [Kimberling’s Wythoff description](https://oeis.org/A136119) and independently proved here. Deletion positions dₙ = n+wₙ increase because the nth entry survives and the next entry is larger. Beyond each cut the list shifts by one. Thus before cut n, position dₙ holds dₙ+n−1. These deleted values increase and exhaust the complement since any never-deleted value v stabilizes at a position at most v. Lean proves this through sieve_tail, sieve_deleted, sieve_ne, sieve_surj and A184119_eq (lines 309–393).

The critical boundary is strict blocking before uᵢ and equality there. At wᵢ the as-yet unused odd 2i−1 is blocked by 2i−2, including i=2 where 2 is at position 2. Earlier pending odds are blocked by their upper neighbors. At uᵢ both neighbors clear the threshold and every smaller value has appeared. No gap found. For clarity the paper could move the one-line argument for increasing w ahead of the tail induction.

No sorry, native_decide, axiom declaration, unsafe or implemented_by found. The finite example uses kernel decision. Printed axiom commands are diagnostics. Build and axiom output verification remain with the orchestrator.

## Prior work

The live entry and [inverse](https://oeis.org/A353592) give no proof. Searches by both identifiers, including Zenodo, yielded no prior solution. [Cloitre’s note](https://oeis.org/A136119/a136119.txt) addresses the sieve and its formula. The link to the greedy distance rule is a small but genuine result suitable for a short note. No claim of a first proof is warranted.

I attempted all 62 listed repositories plus trureturing. Searches for A355506 and A353592 found no matches in the searchable clones, including wj2007123, joaquimmj, markprizmic1-source and IvanGrigin. The two joaquimmj hits for the auxiliary sequences are OEIS data. I searched OEIS-Settled directly in Git after checkout failed. Seqforge-results appeared empty. For blakestone-x/math, formal-papers-2026 and trureturing I could only check GitHub paths after clone failures or timeout. The latter two trees were truncated.

I could not independently retrieve the [July 2022 seqfan message](https://list.seqfan.eu/pipermail/seqfan/2022-July/021534.html) or the Charles, Wunderlich and Fraenkel full texts. [Eismann’s abstract](https://arxiv.org/abs/0711.0865) concerns a different decomposition. These limits qualify the novelty assessment.
