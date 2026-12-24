# Referee report · 2026-12-22

| Entry | Verdict | Reason |
|---|---|---|
| [A130147](https://oeis.org/A130147) | ACCEPT | Exact ordered record positions [A002627](https://oeis.org/A002627), plus the value k+1. |
| [A132424](https://oeis.org/A132424) | ACCEPT | Exact ordered record positions [A286286](https://oeis.org/A286286) and all odd values 2k+1. |

**FIX the priority claim in RESULT.md before circulation.** Nishant Gautam Ritiv’s [Windows in the family](https://doi.org/10.5281/zenodo.24254659) (2026-11-15, p. 1, §2) already states the same first-occurrence recurrence for every positive d and asserts the two-level block property. Together these imply both claims directly. The two-page note gives no derivation of those assertions. Its open question concerns window density. Cite it and describe this work as a proof of a previously stated result. Remove the assertion that the results are new.

## Statement and source audit

The live entries have offsets 0,2 for both inputs and 0,3 for both position sequences. All start at index zero. The four initial conditions and recurrences match lines 19–44 after substituting n+1 for the positive index. Natural division implements floor because each denominator is at least one by the level lemma. All 12 input terms and eight position terms per sequence in the Lean examples match OEIS.

Lines 238–256 have no hypotheses. Strict comparison with every earlier term includes zero and excludes ties. Range equality gives both directions, strict monotonicity fixes the order, and the value identities quantify over every natural k. The two source copies compare byte for byte. No sorry, native_decide, axiom declarations, unsafe or implemented_by found. Only two ordinary decide calls check eight position terms each, largest 190633. Build and axiom results supplied by the orchestrator, no rebuild performed.

## Induction

No gap found. Strong induction proves both bounds simultaneously for every k. The quotient is at most m, and the inference R_M ≤ m uses U at M−1 if M is positive and R_0 = 0 otherwise. In U the smaller-level case uses L at m with index M, since u_M is strictly below u_(M+1). In L the small-level product bound leaves slack u_(j+1) ≥ 1, covering the predecessor subtraction. The large-level product difference is c²(N−j), and N ≥ j+2 permits the comparison of record indices. Both quotient bounds therefore use only earlier induction instances. The two bounds pin down the predecessor value at u_k R_k, including k = 0 separately. The final argument excludes both earlier and later occurrences as competing records.

## Search scope

Web and GitHub searches, the local trureturing mirror, and the visible OEIS histories for [A130147](https://oeis.org/history?seq=A130147), [A132424](https://oeis.org/history?seq=A132424), [A002627](https://oeis.org/history?seq=A002627) and [A286286](https://oeis.org/history?seq=A286286) yielded no earlier proof in this spot-check. The Zenodo hit above precludes claiming novelty of the statement. The [trureturing theorem](https://github.com/the-omega-institute/trureturing/pull/7478) concerns only [A335925](https://oeis.org/A335925), seeded at index one with first occurrences A000522. Shifting its index also shifts the inner argument, so neither claim follows by specialization.
