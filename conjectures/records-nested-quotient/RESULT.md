**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

> **Priority note (orchestrator, 2026-12-22):** N. G. Ritiv, *Windows in the family*, Zenodo [10.5281/zenodo.24254659](https://doi.org/10.5281/zenodo.24254659) (2026-11-15, §2) already states the first-occurrence recurrence and block property that imply both claims, without proof. This work is the first proof we found of a previously stated result, not a new statement. Any claim of novelty below is withdrawn in that sense.

# records-nested-quotient: SETTLED (proved), both entries
Updated: 2026-12-22. Lane: round 4, scout-round4b section 9. Not pushed or posted.

Both of Layman's 2007 conjectures are true. They are the cases c = 1, 2 of one theorem (PROOF.md), so this is one
argument covering two OEIS entries.

## The five checks
1. [x] **Published as open by someone else.**
   - [A130147](https://oeis.org/A130147), J. W. Layman, 2007-08-20: "Records occur at 0,1,3,10,41,206,1237,8660,69281,623530,6235301, which appears to be A002627." [A002627](https://oeis.org/A002627): "Conjectured to give records in A130147."
   - [A132424](https://oeis.org/A132424), J. W. Layman: "Records are 1, 3, 5, 7, 9, ... and occur at {0,1,4,21,148,1333,14664,190633,2859496,48611433,...}, which appears to be A286286." [A286286](https://oeis.org/A286286): "Conjectured to give indices of records in A132424."
2. [x] **No proof found as of 2026-12-22** (searches and gaps below).
3. [x] **Whole statement**, all n, both sequences.
4. [x] **Lean 4**, no sorry / native_decide / new axioms: `RecordsNestedQuotient.lean` (also `conjectures-lean/Conj/`).
5. [x] **Statement matches the source** (table below).

## Side by side
| OEIS | Lean |
|---|---|
| A130147 "a(0)=1. a(n+1) = a(floor(n/a(n))) + 1." | `A130147 0 = 1`, `A130147 (n+1) = A130147 (n / A130147 n) + 1` (Nat division; `A130147_floor` restates it with the real floor) |
| A132424 "a(0)=1 and, for n>0, a(n)=a(Floor((n-1)/a[n-1]))+2" | `A132424 0 = 1`, `A132424 (n+1) = A132424 (n / A132424 n) + 2` (`A132424_floor`: the literal n > 0 form) |
| A002627 "a(n) = n*a(n-1) + 1, a(0) = 0" | `A002627 (n+1) = (n+1) * A002627 n + 1` |
| A286286 "a(0) = 0; thereafter, a(n) = (2*n-1)*a(n-1) + 1" | `A286286 (n+1) = (2*(n+1) - 1) * A286286 n + 1` |
| "Records occur at ..." | `{n \| IsRecord a n} = Set.range R`, with `IsRecord a n := ∀ m < n, a m < a n` |
| "appears to be" (as a sequence, in order) | `StrictMono R`; with the set equality, the k-th record index is R k |
| "Records are 1, 3, 5, 7, 9, ..." | `∀ k, A132424 (A286286 k) = 2*k + 1` (and k + 1 for A130147) |

```
'RecordsNestedQuotient.A130147_records' depends on axioms: [propext, Classical.choice, Quot.sound]
'RecordsNestedQuotient.A132424_records' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Independent numerics (`check.c`): the predicted records are the only ones for n ≤ 7*10^8, both sequences.

## Closest prior work: say this if it is ever announced
The sibling [A335925](https://oeis.org/A335925) (Alkan 2020: a(n) = a(floor((n-1)/a(n-1))) + 1, a(1) = 1, first
occurrences = A000522) and A335901 were already proved in Lean by others: trureturing
(issue 7464, PR 7478, merged 2026-09-13; `alkan_a335925`), Left to Solve (`proofs/oeis-a335925.lean`,
`proofs/oeis-a335901.lean`) and lean4human. Their theorems are stated only for their own sequence. A335925 has a
different start (1,2,2,2,3,... against 1,2,2,3,3,...), is not a shift of A130147 (tested, shifts 0-59), and its records
are A000522, not A002627. So it does not imply our claims, but the induction is the same kind. The method is not new;
the two results are. Issue 7464 itself describes A130147 as still at the "appears" stage.

## Openness log (all 2026-12-22)
- trureturing mirror, dev at 9c3de67c8: grep A130147, A132424, A286286, A002627, A130193, A335925. Only the A335925 files.
- OEIS: full entries and histories of A130147, A132424, A286286; no pending drafts on the first two. Neighbours read: A130193, A335925, A335901, A288914, A130535, A283207, A000522. No proof noted.
- GitHub, all repos (code, issues/PRs, repos, commits): "A130147", "A132424"; plus "A286286", "A335925", "A002627". Only data dumps, joeis code, unrelated digit matches and trureturing 7464.
- Repo-scoped code search, 0 hits for both numbers: formal-conjectures, formal-papers-2026, open-math-agents, oeis-proof-notes, snapss-dev/discoveries. Left to Solve wiki: neither problem exists.
- lean4human by keyword (nested floor, nested quotient, records occur, Quet, Layman, Alkan, first occurrence, self-referential, ...): only the A335925 and A335901 siblings.
- arXiv API for the A-numbers and "nested recurrence"; web searches. Cloitre arXiv:2506.00093 treats a different family (iterates a^(m), no quotient).
- Links on A002627, text-searched for these sequences and for records: arXiv 1712.07856, 2404.07958, 2405.09009, 2605.08444, JIS 24 (Beagley-Pudwell). None relevant. Also arXiv 2605.15500 (Mathar's recurrence for A002627; different claim), 2410.07237, 2607.24832, 2608.11941.
- **Not opened:** Balasuriya-Shparlinski-Winterhof (RMJ 2009, character sums), the INRIA ECS page, Barcucci et al. 1996 and Singh 1952 (both predate the 2007 sequences). Google Scholar was not queried. A000522's long link list was not opened.
