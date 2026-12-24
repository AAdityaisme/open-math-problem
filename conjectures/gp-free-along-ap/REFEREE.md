# ACCEPT — A268811, with a correction

Count one substantive settlement. The inclusion is proved as printed. The universal first-index claim is false, and the stronger pointwise identity supplies a proved replacement. Do not describe the printed conjunction as true or attribute the correction to Sigrist.

[Rémy Sigrist, May 13 2021](https://oeis.org/A268811/internal)

> Apparently: all terms belong to A000452, and for any k > 0, the value A000452(k) first appears at index A265316(k+1).

## Definitions and independent check

The live entries agree with the Lean definitions on their domains.

- [A268811](https://oeis.org/A268811) starts at 1. A positive step with 2k < n keeps the first index positive. The square equality includes constant triples and rational ratios.
- [A000452](https://oeis.org/A000452) starts at 1 with value 1. The zero sentinel enforces positivity. Increasing order makes the later old term the middle of any new GP.
- [A006997](https://oeis.org/A006997) starts at 0 with class 0. Here 2k ≤ n allows index 0. The greedy interpretation is equivalent to the listed recurrence by A006997_eq.
- [A265316](https://oeis.org/A265316) starts at 1 with value 0. Israel's description numbers classes from 1, hence class label k−1. A265316_isLeast establishes attainment.

I parsed the four OEIS b-files as index/value dictionaries, extending A006997 beyond index 86 by its published recurrence. For k = 1,…,10 I independently minimized the A268811 index carrying A000452(k) and the A006997 index carrying k−1. Adding one to the latter matched the observed index and A265316(k)+1 throughout.

| k | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| value | 1 | 2 | 3 | 5 | 6 | 7 | 8 | 10 | 11 | 13 |
| first | 1 | 3 | 8 | 22 | 24 | 65 | 70 | 72 | 194 | 208 |
| printed | 2 | 7 | 21 | 23 | 64 | 69 | 71 | 193 | 207 | 209 |

At k = 1 the printed position carries 1 again. It fails minimality. This is a misplaced shift in the formula under OEIS's own conventions.

## Proof audit

The Lean copies compared byte-for-byte equal. A268811_eq quantifies over every natural n with both shifts correct. A268811_conjecture uses positive indices and IsLeast for every positive k. A268811_printed_index_false negates the universal printed clause and specializes to 1. No sorry, native_decide, axiom declaration, unsafe or implemented_by found. The small checks use decide +kernel. Build verification is reserved for the orchestrator.

No material gap in PROOF.md read with the formal case table. The digit reduction must preserve strict order as well as the carry equation. The step lemmas handle this. For bad v the inequality gives 2p−q ≤ G(v) ≤ c(n), and q < p forces p < c(n), so the witness is strictly earlier. The count uses half-open intervals consistently.

Minor exposition fix in Lemma 7 — write J ≤ max(0,(√(us²)−3)/2). The displayed bound is negative at u=1,s=2. Lean separates small cases before this estimate and uses us² ≥ 16. The reciprocal sum follows by bounding 1/d² by (1/(d−1)−1/(d+1))/2 and telescoping.

## Priority

I located the [1988 Gerver–Propp–Simpson paper in full text](https://www.academia.edu/128078939/Greedily_partitioning_the_natural_numbers_into_sets_free_of_arithmetic_progressions) ([DOI](https://doi.org/10.1090/S0002-9939-1988-0929018-1)). Its strengthened Theorem 2 already gives same-class blocking and an auxiliary shifted witness in adjacent classes. Credit that precedent. I found no general arbitrary-gap mixed-class assertion there or GP application. The general witness together with the interval count is the substantive step here.

[McNew](https://www.nathanmcnew.com/GeometricSeqs.pdf) credits Rankin's construction and Brown–Gordon's greedy identification. I checked these through secondary literature. [Nathanson–O'Bryant](https://arxiv.org/abs/1408.2880) study GP-free sets with integer ratios. None of these findings supplies the indexed sequence identity. Zenodo web and API searches for A268811 and A265316 returned no records. Absence of a hit does not establish priority.

I shallow-cloned all 62 listed repositories plus the-omega-institute/trureturing. One listed repository (seqforge-results) had no HEAD. Case-insensitive git grep for A268811 across the remaining tips yielded only two checksum files. No relevant match in trureturing for A265316, A006997, A000452 or Gerver either. This checks tracked text, without PDF extraction or history.
