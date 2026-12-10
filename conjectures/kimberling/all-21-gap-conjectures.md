# All 21 of Kimberling's gap conjectures, and a test for which ones a case split can reach

Updated: 2026-12-09 19:00 PST. Directed by Aadi; proved, measured and written by AI agents (Claude Opus 5.5, Claude Fable 5.2; one referee pass by Gemini 4 Hydrogen). Not reviewed by a mathematician. Nothing here has been submitted to the OEIS.

Status words: **Lean** (compiles in Lean 4 with Mathlib, axioms `propext`, `Classical.choice`, `Quot.sound` only, no `sorry`), **rechecked** (recomputed for this note by `recheck.py`, output in `recheck.out`), **computed** (one agent's script, not rerun here), **paper** (prose proof, not formalised).

## Summary

- **The source.** Clark Kimberling's OEIS guide entry [A325417](https://oeis.org/A325417) (2019) defines eleven sets of integers by one greedy rule and states 21 conjectures of the form "every gap of this set is in {…}".
- **The result.** All 21 are proved in Lean. Eleven fall to one residue case split. Five more need one extra lemma each. The last five need a description of the set that no bounded unfolding finds (section 8).
- **The definition.** A statement is **local** if it follows from the rule near n alone. A **ghost** is a fake set that obeys the rule from some point on and still breaks the statement forever. A case split can only prove local statements.
- **What the definition did.** A cheap test for ghosts sorted the 21 into the eleven that had fallen and the ten that had not, with no proof search. For five of the ten, the place where the ghost lives named the missing lemma. The last five were then proved by hand, with the test saying in advance that no case split alone would do.
- **How big this is.** Small. The proofs are case splits and short inductions. The part worth reading is the test, which says in advance whether more unfolding can ever work.

## 1. The conjectures

**The rule.** Fix two maps f and g, such as f(y) = 2y and g(y) = 3y + 1. The set S is built greedily: a(n) is the least positive integer that is not an earlier term and not f or g of an earlier term. C is the complement of S.

**The statements.** For each S and most C, Kimberling lists the differences of consecutive terms and conjectures that they all lie in a small set.

| Set S | Avoids | Gaps of S | Status | Gaps of C | Status |
|---|---|---|---|---|---|
| A325417 | 2y, 3y+1 | [A325444](https://oeis.org/A325444) ⊂ {1,2,3,4} | Lean | [A325445](https://oeis.org/A325445) ⊂ {1,2,3,4,6} | Lean, with lemma |
| A325419 | 3y, 2y+1 | [A325494](https://oeis.org/A325494) ⊂ {1,2,3} | Lean, section 8 | [A325495](https://oeis.org/A325495) ⊂ {1,2,3,4} | Lean, section 8 |
| A077477 | 2y+1, 3y+1 | [A325496](https://oeis.org/A325496) ⊂ {1,2,3,4} | Lean | [A325497](https://oeis.org/A325497) ⊂ {1,2,3,4,6} | Lean, with lemma |
| A325425 | 2y, ⌊3y/2⌋ | [A325518](https://oeis.org/A325518) ⊂ {1,…,6} | Lean | [A325519](https://oeis.org/A325519) ⊂ {1,…,7} | Lean, section 8 |
| A325427 | 2y+1, ⌊3y/2⌋ | [A325520](https://oeis.org/A325520) ⊂ {1,…,6} | Lean | not in the list | |
| A325429 | 3y, ⌊3y/2⌋ | [A325522](https://oeis.org/A325522) ⊂ {1,2,3} | Lean | [A325523](https://oeis.org/A325523) ⊂ {1,2,3,5} | Lean |
| A325462 | 2y, 3y−1 | [A325526](https://oeis.org/A325526) ⊂ {1,2,3,4} | Lean | [A325527](https://oeis.org/A325527) ⊂ {1,2,3,4,6} | Lean, with lemma |
| A325464 | 2y, 3y−2 | [A325528](https://oeis.org/A325528) ⊂ {1,2,3,4} | Lean | [A325529](https://oeis.org/A325529) ⊂ {1,…,5} | Lean, with lemma |
| A325440 | 2y−1, 3y−1 | [A325530](https://oeis.org/A325530) ⊂ {1,2,3,4} | Lean | [A325531](https://oeis.org/A325531) ⊂ {1,2,3,4,6} | Lean, with lemma |
| A325442 | 2y−1, 3y | [A325532](https://oeis.org/A325532) ⊂ {1,2,3} | Lean, section 8 | [A325533](https://oeis.org/A325533) ⊂ {1,2,3,4} | Lean, section 8 |
| A325539 | 2y+1, 3y+2 | [A325541](https://oeis.org/A325541) ⊂ {1,2,3,4} | Lean | [A325542](https://oeis.org/A325542) ⊂ {1,…,7} | Lean |

- **All 21 hold for every term up to 2,000,000**, and every value in every conjectured set does occur, so no set can be shrunk (rechecked).
- **Before this work:** none of the 21 had a proof in the OEIS entry, on Left to Solve, on arXiv or on the web, as far as the searches in section 7 could see.

## 2. One rule

The greedy definition is the same as a membership recursion (Lean: `Avoid.mem_range_iff`, identical in all 21 files):

> x is in S exactly when x ≥ 1 and no smaller member y of S has f(y) = x or g(y) = x.

Call a smaller y with f(y) = x or g(y) = x a **preimage** of x. Read as a game: from x a player may move to any preimage of x, and S is the set of positions where the player to move loses.

Everything below uses only this rule.

## 3. Eleven that a case split reaches

**Free numbers.** If x has no preimage at all, x is in S whatever S looks like below. For x ≥ 2, whether a preimage exists depends only on x modulo 6, so the free numbers are whole residue classes (rechecked for all eleven sets).

**The whole proof of A325444** (avoid 2y and 3y + 1). An odd number is not 2y. A number that is not 1 modulo 3 is not 3y + 1. So every n ≡ 3 or 5 (mod 6) is free and lies in S. Those two classes never leave a hole longer than 4. So after any member, another member comes within 4. ∎

**The other ten.** Same argument, different classes. For the two complement statements (A325523, A325542) the forced members are replaced by forced non-members: if y is free, then f(y) and g(y) are not in S.

| What | Detail | Status |
|---|---|---|
| Entries | A325444, A325496, A325518, A325520, A325522, A325523, A325526, A325528, A325530, A325541, A325542 | Lean |
| Shape of each proof | Four shared lemmas, then one witness per residue class modulo 36, each closed by `omega` | Lean |
| Size | 319 to 446 lines per file; 20 to 50 s to check | measured |
| How written | One generator takes the two maps and the conjectured set and writes the file | `gen_lean.py` |
| Statement fidelity | Each file defines the sequence from the OEIS wording and checks 40 terms of the base sequence and 15 to 40 of the difference sequence against OEIS data inside Lean | Lean |

**Then it stopped.** The same method was pushed on the other ten by unfolding the rule six levels deep and checking all 6⁷ = 279,936 residue classes. Every one of the ten still had failing classes (A325445: 648 of them) (computed). Nothing said whether depth 7 would help.

## 4. Why ten resisted: local statements and ghosts

**Labelling.** Any assignment μ of "member" or "non-member" to the positive integers. It **obeys the rule at y** if μ(y) = member exactly when no preimage of y is labelled member. The true set is the only labelling that obeys the rule everywhere.

**Local.** A statement Φ about a window n, …, n + D is **local at scale K** if, for all large n, it holds for *every* labelling that obeys the rule at all y > n/K. The true set plays no part. Only the rule near the top does.

**Ghost.** A labelling that obeys the rule above some bound and still breaks Φ for infinitely many n.

**Why this is the right line.** A proof that unfolds the rule a bounded number of times and splits into residue classes only ever uses the rule at numbers above n/K. So it proves the statement for every labelling that obeys the rule there. If a ghost exists, no such proof exists, at any depth.

| Result | Status | Where |
|---|---|---|
| A325496 (gaps of A077477 are ≤ 4) is local at scale 1 | Lean | `GhostA077477.lean`: `gapS_local` |
| A325497 (gaps of its complement are in {1,2,3,4,6}) is not local at any scale | Lean | `gapC_not_local` |
| A ghost rules out locality at every scale | Lean, for this rule | `not_local_of_seed` |
| Local ⇔ has a finite residue proof ⇔ no ghost in the profinite completion | paper | `frontier/PROGRAMME.md` section 3 |

**The ghost, explicitly.** Take A077477's rule and change one value: declare 8 a non-member (it is a member). Keep the rule everywhere else. The result obeys the rule at every y ≥ 2 except 8, and for every j ≥ 2 the non-member 27·4ʲ − 7 is followed by six members in a row, so the next gap of the complement is at least 7 (Lean: `chi8_window`, `chi8_bad`).

- **Rechecked:** below 2,000,000 the changed set breaks A325497 at 425, 1,721, 6,905, 27,641, 110,585, 442,361 and 1,769,465, each time with a gap of 8. These are exactly 27·4ʲ − 7 for j = 2, …, 8. It breaks nowhere else past the flip itself.
- **Meaning:** one wrong bit at 8 produces a violation near 1.7 million. No argument that looks only near n can tell this set from the real one.

## 5. The ghost names the lemma: five more

**Where the ghost sits.** In A077477 (avoid 2y + 1 and 3y + 1), a number n ≡ 5 (mod 6) has exactly one preimage, (n − 1)/2. Write n + 1 = 3k·2ⁱ with k odd. Stepping to the preimage i times lands on 3k − 1, which is free. Each step flips membership. So:

> n ≡ 5 (mod 6) is in A077477 exactly when the power of 2 in n + 1 is even.

The chain runs toward −1, the fixed point of y → 2y + 1, in the 2-adic sense. A bounded unfolding sees a bounded piece of the chain and cannot know the parity. The ghost of section 4 is the same chain with the other parity.

**Add the lemma and the statement is local again.** With it, A325497 follows from a case split modulo 36 at unfolding depth 2. Without it, 21 windows below 600,000 are still unsettled at depth 11 (computed).

| Conjecture | Avoids | Lemma: n is a member exactly when | Fixed point | Case split |
|---|---|---|---|---|
| A325445 | 2y, 3y+1 | n ≡ 0 (6): power of 2 in n is even | 0 | mod 36, 14 cases |
| A325497 | 2y+1, 3y+1 | n ≡ 5 (6): power of 2 in n + 1 is even | −1 | mod 36, 12 cases |
| A325527 | 2y, 3y−1 | n ≡ 0 (6): power of 2 in n is even | 0 | mod 36, 12 cases |
| A325529 | 2y, 3y−2 | n ≡ 0 (6): power of 2 in n is even; n ≡ 1 (6): power of 3 in n − 1 is even | 0 and 1 | mod 12, 10 cases |
| A325531 | 2y−1, 3y−1 | n ≡ 1 (6): power of 2 in n − 1 is even | 1 | mod 36, 14 cases |

- **Status:** all five are Lean (`theorem main : ∀ n, 1 ≤ n → A3254xx n ∈ {…}`), 760 to 805 lines each, written by one generator (`gen1.py`) from the two maps, the gap set and the chain classes.
- **Rechecked:** each of the six lemmas has no exception among n ≤ 2,000,000.

## 6. The test, run on all 21

**Corruption test.** Replace the first 40 labels by random bits, continue with the true rule, and ask whether the conjecture is still broken somewhere in (150,000, 300,000]. Twenty random starts per statement. A statement that survives every start behaves as local; one that keeps breaking has a ghost.

| Group | Statements | Runs still broken, agent's seeds (computed) | Runs still broken, new seeds (rechecked) |
|---|---|---|---|
| Proved by case split | the 11 of section 3 | 0 of 20, every one | 0 of 20, every one |
| Proved with a lemma | A325445, A325497, A325527, A325529, A325531 | 15, 13, 11, 14, 9 | 14, 10, 10, 17, 16 |
| Proved last, bases 2 and 3 mix | A325494, A325495, A325532, A325533 | 20 of 20, every one | 20 of 20, every one |
| Proved last, floor map | A325519 | 0 of 20 | 3 of 20 |

- **It sorts without proving anything.** In both runs the test separates the eleven that fell from the ten that did not. It costs seconds, against a depth-6 search that ended with no verdict.
- **It grades the rest.** The five that needed one lemma break in about half to three quarters of runs. The four mixed-base ones break in every run, and they needed the most new structure.
- **One reading changed.** A325519 looked local in the first run. With new seeds it breaks late in 3 of 20 runs, which points to a sparse ghost. Its proof (section 8) does use two non-local relations, which fits.

## 7. What was checked

| Check | Result |
|---|---|
| Lean re-run of every file by a session other than the prover's | all 21: standard axioms only, exit 0. The last five were re-run on 2026-12-09 (22, 53, 22, 54 and 81 s) |
| No escape hatches in the last five | no `sorry`, `native_decide`, added axiom or `unsafe`; the shared framework is the sibling's, line for line, apart from the namespace and one doc comment |
| Statement against entry | each Lean statement compared with its OEIS entry: definition, offset, gap set |
| Independent recomputation | all 11 sets rebuilt from the OEIS wording; all 21 conjectures hold and are exact to 2,000,000 (`recheck.py`) |
| Different-model referee | the 11: proved by Claude Opus, checked by Claude Fable. The five of section 5: prover and checker are both Claude Fable, in separate sessions. The last five: paper proofs by Claude Fable, refereed by Gemini 4 Hydrogen (`REFEREE.md`: correct, minor fixes), formalised by Claude Opus, re-run by Claude Fable |
| OEIS | data of 2026-12-09: each of the 21 entries has one comment line, it still reads "Conjecture", and no proof follows it (recounted for this note) |
| Left to Solve | `gh search issues --repo lefttosolve2/open-math-agents "<a-number>" --include-prs`: 0 hits for the 21 and for their base sequences (the last five searched again on 2026-12-09). The only entries of this guide family there are A325498, A325499 and A325525, which are different sequences |
| arXiv | papers by Ashburn, Dekking, Shallit, Fokkink–Joshi (2506.13337) and Allouche–Dekking–Queffélec (2010.00920) searched for the A-numbers; none mentions them |
| Web | three searches (two by the prover, one by the checker); only the OEIS pages |

Full search log: `../route2/PRIOR-ART.md`.

## 8. The last five

Paper proofs: `last-five-proofs.md`. Lean: `lean/A325494.lean`, `A325495.lean`, `A325532.lean`, `A325533.lean`, `A325519.lean`, each with a check log.

**A325494, A325495 (avoid 3y and 2y + 1) and A325532, A325533 (avoid 2y − 1 and 3y).** The earlier attempt covered the residue classes with one preimage and stopped at x ≡ 3 (mod 6), which has two; it read that class as needing the base-2 and base-3 digits of x together. It does not.

| x mod 6, set A325419 | Membership |
|---|---|
| 2, 4 | member |
| 0 | member iff the power of 3 in x is even |
| 5 | member iff the power of 2 in x + 1 is even |
| 3 | **never a member** |
| 1 | x ≡ 7 (mod 12): member. x ≡ 1 (mod 12): member iff the power of 3 in x − 1 is odd |

- **The step that was missing:** "3 mod 6 is never a member" and the row below it prove each other, by one induction on x.
- **Then both conjectures are two lines.** For n ≡ 0 (mod 6): if the power of 3 in n is even, n is a member; if odd, n + 1 is. So no gap of the set exceeds 3. And n − 1, n, n + 1 are never all members, so no gap of the complement exceeds 4.
- **A325442 is the mirror image** (swap x + 1 and x − 1).

**A325519 (avoid 2y and ⌊3y/2⌋).** This set has no closed form: for odd x, membership follows a walk x − 1 = 3ᶜM → 1 + 2ᶜM that behaves like a Collatz iteration. The proof needs two relations and two residue facts, not the closed form.

| Fact | Status |
|---|---|
| x is a member exactly when 3x is | Lean |
| For even M: 1 + 3ᶜM is a member iff (1 + 2ᶜM is a member) xor (c is odd) | Lean |
| x ≡ 10 (mod 18) and x ≡ 16 (mod 24) are never members | Lean |
| So 36k, 36k + 3, 36k + 4 are never all members, which is the only place a gap above 7 could occur | Lean |

**Still open in this family.**

- **Locality as a decision problem.** Given two maps and a window statement, decide whether it is local. Section 4 makes one direction checkable by search; the other is open.
- **A closed form for A325425**, or a proof that none exists.

## 9. Limits

- **These are light results.** Eleven are four-line arguments on paper. The next five add one induction each. The last five are one to two pages. None is deep.
- **Order of events.** The eleven were proved first, by plain case split. The definition came after, explained why the other ten had resisted, and produced five. The last five were proved by hand on 2026-12-09; the definition said where not to look, and did not write those proofs.
- **"Local" is Lean-checked for one statement** (A325496) and "not local" for one (A325497). For the other 19 the verdict rests on the corruption test and, for the eleven, on the shape of their proofs.
- **The equivalence in section 4 is a paper proof.** It is not in Lean and has not been refereed by a second model.
- **The five of section 5 have no different-model referee.** The last five do.
- **Whether the definition is new.** No source was found that defines locality for a recursively defined set of integers or reads the missing lemma off the obstruction. Only abstracts and search results were read, and Google Scholar, MathSciNet and zbMATH were not searched. Every ingredient is known (section 10).
- **Use outside this family is untested here.** One agent ran the same idea against the Z3 solver: with the rule unfolded 1 to 5 times, "A325497 fails somewhere" stays satisfiable; with the lemma added it is unsatisfiable at 2 and 3 (computed, `fuel_z3.py`). That suggests a use for program verifiers that unfold recursive definitions a fixed number of times. It is one experiment.

## 10. Related work

Read at the level of abstracts and search summaries, not full papers.

| Known thing | Overlap | Link |
|---|---|---|
| Counterexamples to the inductive step of k-induction | A failed inductive proof returns a state that need not be reachable. A ghost is that, for unfolding proofs over the integers | [arXiv 1904.02501](https://arxiv.org/abs/1904.02501) |
| Skolem conjecture | "No integer zero iff no zero modulo some m": a local-global principle about certificates, for linear recurrences | [arXiv 2204.13417](https://arxiv.org/abs/2204.13417) |
| Covering congruences | Whether every true instance has a residue proof is an old question for Sierpiński numbers | [Wikipedia](https://en.wikipedia.org/wiki/Sierpi%C5%84ski_number) |
| "Ghost cycle" for Collatz | The same word, for a 2-adic solution that finite automata cannot tell from an integer one | [arXiv 2601.12772v1](https://arxiv.org/abs/2601.12772v1) |
| Klarner's affine-map sets | The profinite setting for sets generated by maps like 2x and 3x + 2 | [arXiv 2611.22034](https://arxiv.org/abs/2611.22034) |
| Win-move games in database theory | The membership rule is the win-move program | [arXiv 1312.2919](https://arxiv.org/abs/1312.2919) |
| Anti-recurrence sequences (Fokkink–Joshi) | Additive avoidance rules, not the multiplicative ones of A325417 | [arXiv 2506.13337](https://arxiv.org/abs/2506.13337) |

## 11. Files

| What | Where |
|---|---|
| The eleven: Lean file, paper proof, check log, entry notes | `../route2/<A-number>/`, summary in `../route2/SUMMARY.md` |
| The five of section 5 | `../../frontier/lean/A325445.lean`, `A325497.lean`, `A325527.lean`, `A325529.lean`, `A325531.lean`, each with a `.check.log` |
| Local and not local, the ghost | `../../frontier/lean/GhostA077477.lean` |
| Generator for the five | `../../frontier/lean/gen1.py` |
| Definitions, the paper proof of the equivalence, open problems | `../../frontier/PROGRAMME.md` |
| The last five | `last-five-proofs.md`, `lean/` (five Lean files, check logs, two agent reports), `REFEREE.md`, `check-last-five.py` and `.out` |
| Recheck for this note | `recheck.py`, `recheck.out` (35 s, no packages) |
| Ledger of what counts | `../README.md` |
