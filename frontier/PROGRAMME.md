# PROGRAMME: Ghosts — a local-global principle for machine proofs

Updated: 2026-12-09 05:10 PST. Nothing committed, pushed or posted. Companion files: `CANDIDATES.md` (16 candidates, the cut, the prior-art record), `CORPUS.md` (the other agent's data-driven half; where the two meet is section 10), `lean/` (the Lean files of this programme with their check logs).

Status words: **Lean-checked** (compiles with `lake env lean`, axioms `propext, Classical.choice, Quot.sound`, no `sorry`, no `native_decide`), **paper** (proved here in prose, not formalised), **computed** (exact computation, script named), **conjectured**.

## The programme in five lines

1. **Object.** Sets of integers defined by a recursion that divides (n is in the set unless some (n − b)/a is, for a few maps y → ay + b): greedy avoidance sequences, losing positions of division games, Collatz-type sets. Statements are about windows n, …, n + D of the set.
2. **Definition.** A statement is **local** if it follows from the recursion above n/K alone, whatever the set looks like below. A **ghost** is a labelling that obeys the recursion everywhere above some point and still breaks the statement infinitely often.
3. **Principle.** Local = provable by unfolding the recursion a bounded number of times and splitting into residue classes = what a machine sweep, or a program verifier with finite fuel, can reach. A statement is local exactly when it has no ghost in the profinite completion. A true statement with a ghost is one that needs an idea, and the ghost is a checkable certificate of that.
4. **Mechanism.** The ghost's position names the missing idea. In Kimberling's family the ghosts sit at fixed points of the maps, the idea is "membership there is the parity of a p-adic valuation", and with that one lemma the statement is local again.
5. **Result.** One definition sorted 21 open OEIS conjectures into 11 local (proved earlier), 5 with a fixed-point ghost (**proved here, Lean-checked; they were open**), 4 where bases 2 and 3 mix (open; the flagship), and 1 with a floor map that is unclear.

## The first theorems

| # | Result | Status | Where |
|---|---|---|---|
| T1 | **Separation.** For A077477 (avoid 2y+1 and 3y+1): "gaps of the set are ≤ 4" (A325496) is local at scale 1; "gaps of the complement lie in {1,2,3,4,6}" (A325497) is not local at any scale. | **Lean-checked** | `lean/GhostA077477.lean`: `gapS_local`, `gapC_not_local` |
| T2 | **A ghost, explicitly.** Change one value of A077477 (declare 8 a non-member) and keep the recursion. The complement then has a gap of at least 7 after 27·4ʲ − 7, for every j ≥ 2. | **Lean-checked** | same file: `chi8_window`, `chi8_bad` |
| T3 | **Ghost soundness.** A labelling that obeys the recursion above a bound and breaks Φ infinitely often rules out locality at every scale K. | **Lean-checked** for this recursion (the proof never uses its shape) | `not_local_of_seed` |
| T4 | **The ghost names the lemma, and the lemma closes the conjecture.** n ≡ 5 (mod 6) is in A077477 iff the power of 2 in n + 1 is even. With it, A325497 follows from a case split modulo 36 at unfolding depth 2. Same method, four more: **A325445, A325527, A325529, A325531.** | **Lean-checked**, 5 files | `lean/A325445.lean`, `A325497`, `A325527`, `A325529`, `A325531`: `main`, `chain2`, `chain3` |
| T5 | **Local-global principle.** A window statement is local at some scale iff it has a finite residue proof iff no point of the profinite completion carries a labelled backward tree that violates it. | **paper** (section 3) | this file |
| T6 | **Fuel.** In Z3, with A077477's membership test unfolded k times and unknown below, "A325497 fails at some x" is satisfiable at every fuel tried (1 to 5); with the T4 lemma added it is unsatisfiable at fuel 2 and 3. | **computed** (section 5) | `fuel_z3.py` |

**Bearing on the use** (section 5): T2 is the attack on the naive method: no amount of unfolding, and so no fuel setting, proves A325497 (T2 is Lean-checked; the step from "not local" to "no residue proof" is the easy half of T5, on paper). T4 is the working prototype: a generator that takes the ghost's position and writes a kernel-checked proof; run on five open conjectures, five pass.

---

## 1. Definitions

**Division system.** A finite set of maps fᵢ(y) = aᵢy + bᵢ with integers aᵢ ≥ 2. A **labelling** is μ : ℕ → {0, 1}. It **obeys the rule at n** if μ(n) = 1 exactly when no preimage p = (n − bᵢ)/aᵢ (integral, 1 ≤ p < n) has μ(p) = 1. The one labelling obeying the rule at every n ≥ 1 is the set S itself. For two maps this is Kimberling's "a(n) is the least number not f(a(m)) or g(a(m)) for m < n" (guide entry [A325417](https://oeis.org/A325417)); it is also the set of losing positions of the game with moves n → (n − bᵢ)/aᵢ.

**Window statement.** Φ(μ, n) depending only on μ(n), …, μ(n + D). Example: "if n is a non-member, the next non-member is at distance 1, 2, 3, 4 or 6".

**Local.** Φ is *local at scale K* if there is N such that for all n ≥ N and **every** labelling μ obeying the rule at all y > n/K, Φ(μ, n) holds (Lean: `Ghost.Local`). The true set plays no part; only the recursion near the top does.

**Ghost.** A *seed ghost* of Φ is a labelling obeying the rule at all y above some bound with Φ(μ, n) false for infinitely many n. A *profinite ghost* is a point x̂ of ℤ_M = lim ℤ/Mᵏ (M the least common multiple of the aᵢ) with a labelling of the infinite backward tree of the window at x̂ (nodes are the affine forms (X − c)/q reachable by legal divisions at x̂) that obeys the rule at every node and violates Φ at the root.

**Level.** Φ is *local relative to* a set Λ of lemmas if it holds for every labelling that obeys the rule above n/K and satisfies Λ. Level 0: local. Level 1: local relative to the chain lemmas (valuation parities at fixed points of single maps). Level 2 and up: needs a lemma on a class where two divisions apply.

## 2. What the definition did to real data

**Corruption test (computed, `corrupt.py`, N = 300,000, 20 random 40-term seeds per statement).** For each of Kimberling's 21 gap conjectures: replace the first 40 terms by random bits, continue with the true recursion, count the runs that still violate the conjecture in (N/2, N].

| Group | Statements | Runs with late violations | Verdict |
|---|---|---|---|
| Proved by residue case split (route 2, 2026-12-09) | 11 | 0 of 20 for every one | local |
| Resisted; chain at a fixed point | A325445, A325497, A325527, A325529, A325531 | 15, 13, 11, 14, 9 of 20 | ghost; **proved here** with one lemma |
| Resisted; both divisions apply | A325494, A325495, A325532, A325533 | 20 of 20 for every one | ghost; open |
| Resisted; floor map ⌊3y/2⌋ | A325519 | 0 of 20 late; last violation at 81,646 | unclear |

The test predicted, with no proof search, which statements the residue method had failed on (20 of 21 clear, 1 unclear). The earlier attempt had unfolded these to depth 6 over 6⁷ = 279,936 residue classes without knowing whether depth 7 would help. T2 shows that for A325497 no depth does.

<details><summary>Smallest ghosts found (computed, <code>minseed.py</code>): several resistant statements break with a 2-term seed</summary>

Seeds of length ≤ 10 searched exhaustively, N = 60,000. With (0, 0) in place of the true start (1, 1): A325494 violates at 436, 1756, 3892, 15580, 34996, …; A325495 at 12 places up to 31164; A325497 at 137, 569, 2297, 9209, 36857 (= 9·4ʲ − 7); A325533 at 15 places. A325445 and A325519: no seed of length ≤ 10 found (A325445 does break with 40-term seeds). The single flip of T2 breaks exactly the windows at 27·4ʲ − 7 below 2·10⁶ (7 of them). Full output in `~/code/conjectures-scratch/frontier/`.

A search for ghosts that are one consistent labelling of a rational point (`ghost.py`, all p/q with |p/q| ≤ 12, q ≤ 35) found none for any of the 21. Reason: at a fixed point such as y = −1 the rule reads μ(−1) = ¬μ(−1). Ghosts need the tree form above (one label per affine form), where labels alternate down an infinite chain.
</details>

## 3. The principle (T5), with proof

**Theorem (paper).** For a division system and a window statement Φ the following are equivalent:
(a) Φ is local at some scale K;
(b) there are a depth d and a threshold N such that for each residue class of n modulo Mᵈ⁺² the propositional formula "rule at every internal node of the depth-d backward tree of the window ⇒ Φ" is a tautology (a *residue proof*);
(c) Φ has no profinite ghost.
Also, a seed ghost gives a profinite ghost (T3 with (c) ⇒ (a)).

<details><summary>Proof (about 12 lines)</summary>

Write the nodes of the backward tree of the window at n as affine forms (n − c)/q, q a product of the aᵢ; two paths giving the same form are the same node. "Internal" means depth < d, including nodes with no preimage, where the rule forces the label 1. Whether a division is legal at a node depends only on n modulo q·aᵢ, so the shape of the tree to depth d depends only on n mod Mᵈ⁺¹, and for large n distinct forms take distinct values.

(b) ⇒ (a). Internal nodes of the depth-d tree are at least (n − C)/a_maxᵈ⁻¹, which exceeds n/K for K = a_maxᵈ and n large. A labelling obeying the rule above n/K therefore obeys it at all internal nodes, and the tautology gives Φ.

(a) ⇒ (b). Take d with a_minᵈ > K. A labelling of the depth-d tree obeying the rule at internal nodes extends to all of ℕ obeying the rule above n/K: keep the frontier values, set everything else below n/K arbitrarily, and define μ above n/K by the rule (preimages are smaller, so this is a recursion, and it reproduces the tree labels). Locality gives Φ. So the formula holds for every labelling, in each class.

not (a) ⇒ not (c). If Φ is local at no scale then for each d infinitely many n have a depth-d tree labelling that obeys the rule and violates Φ. The pairs (n mod Mᵈ⁺², labelling of the depth-d tree) form finite non-empty sets with restriction maps. By König's lemma there is a compatible sequence: a point x̂ of ℤ_M with a labelled infinite tree, a profinite ghost.

not (c) ⇒ not (a). A profinite ghost truncated at depth d transfers to every large integer n ≡ x̂ (mod Mᵈ⁺²). So violating tree labellings exist at every depth, and by the extension argument Φ is local at no scale.
</details>

**What it says.** At an integer the backward tree is finite and the labelling is forced: that is the truth. At a non-integer profinite point the tree is infinite and admits labellings the integers never realise. "True but not local" means true at every integer and false at some profinite point. It has the shape of an equation with solutions modulo every m and no integer solution, with "has a case-split proof" in place of "has a solution".

**Consequences (paper).** Having a residue proof of depth d is a finite check for each d, so locality is semi-decidable. Whether it is decidable is open (problem P1).

## 4. The mechanism (T4): ghost → lemma → proof

**Where the ghost sits.** In A077477 a number n ≡ 5 (mod 6) has exactly one preimage, (n − 1)/2. From n = 3k·2ⁱ − 1 (k odd) this gives a chain of length i, so membership is the parity of i. The chain converges 2-adically to −1, the fixed point of y → 2y + 1. A bounded unfolding sees a bounded piece of the chain and cannot know the parity. The ghost of T2 is the same chain with the other parity.

**Chain lemmas and proofs (all Lean-checked inside the five files).** Every conjecture is Kimberling's (2019) and concerns the differences of the complement of the avoidance set.

| Conjecture | Avoided maps | Lemma: n is a member iff | Fixed point | Case split |
|---|---|---|---|---|
| [A325445](https://oeis.org/A325445) ⊂ {1,2,3,4,6} | 2y, 3y+1 | n ≡ 0 (6): v₂(n) even | 0, 2-adic | mod 36, 14 cases |
| [A325497](https://oeis.org/A325497) ⊂ {1,2,3,4,6} | 2y+1, 3y+1 | n ≡ 5 (6): v₂(n+1) even | −1, 2-adic | mod 36, 12 cases |
| [A325527](https://oeis.org/A325527) ⊂ {1,2,3,4,6} | 2y, 3y−1 | n ≡ 0 (6): v₂(n) even | 0, 2-adic | mod 36, 12 cases |
| [A325529](https://oeis.org/A325529) ⊂ {1,2,3,4,5} | 2y, 3y−2 | n ≡ 0 (6): v₂(n) even; n ≡ 1 (6): v₃(n−1) even | 0, 2-adic; 1, 3-adic | mod 12, 10 cases |
| [A325531](https://oeis.org/A325531) ⊂ {1,2,3,4,6} | 2y−1, 3y−1 | n ≡ 1 (6): v₂(n−1) even | 1, 2-adic | mod 36, 14 cases |

- **Check.** Each file ends with `theorem main : ∀ n, 1 ≤ n → A3254xx n ∈ {…}`. 760 to 805 lines; A325497 compiles in 50 s, the others were not timed singly. Each log reads `'A3254xx.main' depends on axioms: [propext, Classical.choice, Quot.sound]` and `exit=0`. The first 40 terms of each base sequence are checked against OEIS data inside the file.
- **Generated, not hand-written.** `lean/gen1.py` takes the two maps, the claimed gap set and the chain classes and writes the file. For A325497, without the lemma 21 windows below 600,000 are still unsettled at depth 11; with it, depth 2 settles every window (`lvl1.py`).
- **Were they open?** Local OEIS clone of 2026-12-09: each entry carries only the conjecture. Left to Solve: `gh search issues --repo lefttosolve2/open-math-agents` for all five and their six base sequences returns nothing (control: the sibling A325498 returns three hits); the 2026-12-08 list of 57,057 proof files has none. One web search found nothing. Route 2 had dropped all five as "too hard for this method".
- **The lemma is not new mathematics.** For one map it is the classical description of the greedy double-free set by even 2-adic valuation ([A003159](https://oeis.org/A003159)). New here: reading it off the ghost, and that it is enough for five two-map conjectures.

## 5. Real-world use, and the distance to it

**Use 1: program verifiers that unfold recursive definitions.** F* and Verus hand a recursive function to an SMT solver unfolded a limited number of times, the "fuel" ([F* manual](https://fstar-lang.org/tutorial/book/under_the_hood/uth_smt.html), [Verus guide](https://verus-lang.github.io/verus/guide/recursion.html), both opened; Dafny has a fuel attribute too, its documentation not opened). A property provable that way is a local one, so:

| Claim | Evidence |
|---|---|
| A ghost proves that no fuel setting will ever verify the property | T3, Lean-checked |
| The solver's countermodels show the window pattern of the ghost | T6, table below |
| The ghost's position gives the lemma to prove by induction and add | T4: five kernel-checked proofs from one generator; T6: unsat once added |

**T6 in numbers (computed, Z3 5.5.0, `fuel_z3.py`; query: rule instantiated to depth = fuel on the window x..x+6, x large, A325497 false at x).**

| Solver is given | fuel 1 | fuel 2 | fuel 3 | fuel 4 | fuel 5 |
|---|---|---|---|---|---|
| the recursion only | sat, x = 245 | sat, x = 1,685 | sat, x = 8,165 | sat, x = 48,953 | sat, x = 282,665 |
| the recursion and the T4 lemma | sat, x = 6,098,347 | **unsat** (1.3 s) | **unsat** (35 s) | not run | not run |

Without the lemma, fuel 6 was stopped after 6 minutes with no answer. Every model returned has the window (0,1,1,1,1,1,1): a non-member followed by six members, the pattern of T2. The lemma is given to the solver as: for t ≡ 5 (mod 6), member(t) = E(t+1), with E(u) true for odd u, E(u) = ¬E(u/2) for even u, E(3u) = E(u). The unsat verdicts are Z3's and are not kernel-checked; the Lean file is the checked version of the same fact.

- **Who would use it.** People verifying code whose loops shift and divide: binary GCD and modular inversion in cryptographic libraries, variable-length integer and base-conversion parsers, checksum loops, fixed-point arithmetic in smart contracts. Today a failed verification says "timeout" or "could not prove". This says which of "raise the fuel" and "prove an inductive lemma, at this place" applies.
- **Distance.** Not close. What exists is the theory for one family of recursions and a generator for it. Next two steps: (1) a ghost finder that takes a solver countermodel for a user's recursive function and tests whether it persists as fuel grows; (2) one real case study: the 2-adic invariant of a binary-GCD loop, verified with a ghost-suggested lemma.

**Use 2: triage for proof farms.** The corruption test costs seconds and separates "a case split will find it" from "needs a lemma" before any proof search (section 2). Distance: usable now for this family; other families need their own rule written down.

**Not claimed.** No cryptographic construction. I looked for one in the residue-trap seed and cut it down to open problems (direction 3 below).

## 6. Problems the definitions make askable

| # | Problem | Grade | First step or evidence |
|---|---|---|---|
| P1 | **Locality problem.** Decide, for a division system and a window statement, whether it is local. | Flagship (section 7) | Semi-decidable one way (T5) |
| P2 | **Seed-ghost conjecture.** Every non-local window statement has a seed ghost: a finite corruption that breaks it forever. It would make P1 decidable. | Hard | All 9 clearly non-local examples show persistent violations to 300,000 (computed); 1 Lean-checked |
| P3 | **A325494** (avoid 3y and 2y+1: gaps ≤ 3), and A325495, A325532, A325533. | Hard; the first level-2 statements | For A325494, A325495 and A325532 the chain lemmas of the two single-division classes hold to 300,000 and leave 32, 34 and 31 windows unsettled at depth 8 (computed, `lvl1all.py`; the A325533 row did not finish). For A325494 the rest traces back to n ≡ 3 (mod 6), where both divisions apply (worked by hand, not machine-checked) |
| P4 | **Level-1 completeness.** If every infinite branch of every profinite ghost of Φ is eventually a single-map chain, then Φ is local relative to the chain lemmas. | Medium; a 30-day target | Holds in the five cases of T4 |
| P5 | **Lean port of T5**, and the generator's correctness as one theorem over all two-map systems instead of five files. | Mechanical to medium | `Lvl1.lean`, `gen1.py` |
| P6 | **The floor map.** Is A325519 (avoid 2y and ⌊3y/2⌋) local at a large scale, or does it have a sparse ghost? | Medium | 0 of 20 late violations, but one at 81,646 |
| P7 | **Ghost density.** For a true non-local statement, how many n ≤ x can a seed of length L break? | Medium | T2: one per factor 4, about log₄ x |
| P8 | **Linear recurrences as the second family.** The Skolem conjecture says "uₙ is never 0" always has a modulus certificate; its ghosts are p-adic zeros. With Skolem's problem decidable (announced by Alpöge, proofs to be released), which instances have a certificate small enough for a proof checker? | Hard; a known field, a new question in it | [Bilu et al. 2022](https://arxiv.org/abs/2204.13417), [arXiv 2609.16392](https://arxiv.org/abs/2609.16392) |
| P9 | **Collatz-type systems.** Which window statements about the 3x+1 recursion are local, and how do ghosts relate to its 2-adic cycles? | Open-ended | [arXiv 2601.12772v1](https://arxiv.org/abs/2601.12772v1) already calls the 2-adic solution of the cycle equation a "ghost cycle" |
| P10 | **Fuel-completeness.** Characterise the recursive definitions over ℤ with division for which every valid window property is local, so that no lemma is ever needed. | Medium | Single-base systems should be finite-state (not proved here); for mixed bases no finite-state description is known |

## 7. Flagship: the locality problem at mixed bases

**Statement.** Decide whether a window statement about a two-map division system with multipliers 2 and 3 is local. Concretely: prove or refute A325494 and find the lemma that makes it local.

**Why it is hard.** Whether a division is legal at the node (n − c)/(2ⁱ3ʲ) depends on n modulo 2ⁱ⁺¹3ʲ⁺¹. Following the tree therefore needs the base-2 and the base-3 digits of n together, and sets that are finite-state in both bases are only the eventually periodic ones (Cobham's theorem). This is the obstruction behind Collatz-type questions, and Conway's theorem that generalised Collatz problems are undecidable is a warning that problems near this one can have no algorithm. When all multipliers are powers of one base the tree should be finite-state and truth decidable by automata; I did not prove that.

**Progress in 30 days would be** any one of: (1) a Lean-checked proof of A325494 with its level-2 lemma; (2) a proof of P4; (3) a division system with a few more maps for which locality is provably undecidable.

**Where Alpöge's results enter** (planning assumption; in print: "announced by Alpöge, proofs to be released"). A decision procedure for Skolem's problem settles truth for the linear-recurrence family. It does not hand a proof checker a short certificate per instance. P8 asks for that certificate, and effective bounds (abc, effective Roth) are the kind of input that would turn "no ghost" into a bound on the certificate's size.

## 8. Is it new, and why would anyone care

**Honest claim.** Every ingredient is known. I found no source that defines locality of a statement about a recursively defined set of integers, proves the three-way equivalence of T5, or reads the missing lemma off the obstruction. Full record with queries: `CANDIDATES.md`.

| Known thing | What it already has | Link |
|---|---|---|
| Counterexamples from the inductive step of k-induction | The over-approximating step of a failed inductive proof returns a counterexample that need not be reachable. A ghost is that, for unfolding proofs over ℤ | [arXiv 1904.02501](https://arxiv.org/abs/1904.02501) |
| "Ghost cycle" for Collatz (January 2026) | The same word, for the 2-adic solution of the cycle equation, with the claim that Presburger arithmetic and finite automata cannot tell it from an integer cycle (version 1 of the preprint; later versions have a different title and abstract) | [arXiv 2601.12772v1](https://arxiv.org/abs/2601.12772v1) |
| Skolem conjecture (exponential local-global principle) | "No integer zero iff no zero modulo some m": a local-global principle about certificates, for linear recurrences | [arXiv 2204.13417](https://arxiv.org/abs/2204.13417) |
| Covering congruences | Most known Sierpiński numbers are proved by a covering set; Izotov (1995) proved some fourth powers are Sierpiński without one. "Does every true instance have a residue proof?" is an old question there | [Wikipedia: Sierpiński number](https://en.wikipedia.org/wiki/Sierpi%C5%84ski_number) |
| Klarner's affine-map sets (November 2026) | The profinite group ℤ_P for sets generated by maps like 2x, 3x+2 (closure sets, a density result) | [arXiv 2611.22034](https://arxiv.org/abs/2611.22034) |
| Win-move games in database theory | Our rule is the win-move program (a position wins if it has a move to a position that does not); its semantics on graphs that are not well founded is a studied subject | [arXiv 1312.2919](https://arxiv.org/abs/1312.2919) |

- **Not searched:** Google Scholar, MathSciNet, zbMATH (no access). ECCC and IACR ePrint got one site-restricted query each. Abstracts and search summaries were read, not full papers.
- **Why a verification researcher would care.** Bounded unfolding is how SMT-based verifiers reason about recursive definitions, and a failed proof does not say whether more unfolding would ever help. A checkable certificate that it will not, with a pointer to the inductive lemma to add, is a diagnosis I found no tool or paper giving.
- **Why an AI-for-mathematics researcher would care.** "This conjecture resisted the sweep" becomes a property one can prove about the conjecture, with a difficulty scale (levels) that has a theorem on each rung. It predicted the resistant 10 of Kimberling's 21 from a seconds-long test.
- **Why now.** (1) The sweeps produced the data: thousands of statements closed by case split and a visible remainder. (2) Each proof here is 760 to 805 generated lines; that is only cheap with a proof checker. (3) With Skolem's problem decidable (announced by Alpöge, proofs to be released), truth is settled for the linear-recurrence family and the certificate question is what is left.

## 9. The other two kept directions (definitions, problems and prior art in `CANDIDATES.md`)

| Direction | Definition | Use | Honest status |
|---|---|---|---|
| **2. Reading-robust statements** | A machine-checked theorem is *robust* if it stays provable when every partial operation in its statement (division, subtraction on ℕ, `nth`, offsets, initial terms) is replaced by an arbitrary function that agrees with it on its domain. Otherwise it is an *artifact* of the library's choice. | Auditing statements whose proofs nobody reads: 41,424 on Left to Solve; the 41 statement-only files of 7 December. | **Mostly a known, young field** (a junk-value linter at NeurIPS 2026; benchmark audits). Ours: robustness as a theorem and not a lint, and the link to direction 1 (a local statement survives any change of initial terms; T2 shows A325497 does not). No theorem proved here. |
| **3. Hidden-modulus traps** | Given integers whose residues modulo a secret Q lie in a structured set (as in the #881 residue trap), find Q. With small noise this is the approximate-GCD problem. | A candidate hardness assumption for encryption over the integers. | **Weak.** It reframes a known problem ([DGHV, ePrint 2009/616](https://eprint.iacr.org/2009/616); [attacks, 2015/1145](https://eprint.iacr.org/2015/1145)). I have no evidence that the structured-residue version is hard and did not test it. Kept only for its open problems. |

## 10. Where this meets `CORPUS.md`

- **One question, two sides.** `CORPUS.md` measures how long the finite check is when one exists (its "horizon", Lean-checked for finite-state counts). This file characterises when no bounded check exists (a ghost) and what to add then.
- **Shared example.** Kimberling's 21. Its horizon table lists them as "no bounded case split in general", 11 of 21 solved. Sharper here: 11 have a bounded case split, 10 do not (1 Lean-checked, 8 computed, 1 unclear), and 5 of those 10 are now proved with one extra lemma.
- **Shared next step.** Its Skolem census finds essentially no pure Skolem instances in the corpus and 68 open statements just outside (a recurrence meeting squares, factorials or digit sets; Positivity). P8 here is the certificate side of that family.

## 11. Records

**Lean files** (`~/code/conjectures-lean/Conj/`, copies and logs in `frontier/lean/`): `GhostA077477.lean` (13 s), `A325445.lean`, `A325497.lean`, `A325527.lean`, `A325529.lean`, `A325531.lean` (50 s for A325497); generator `gen1.py`; shared lemmas `Lvl1.lean`. `FiniteCheck.lean` in the same folder belongs to `CORPUS.md`.

**Scratch** (`~/code/conjectures-scratch/frontier/`): `core.py` (the 11 systems and 21 targets), `corrupt.py` and `corrupt.out`, `minseed.py`, `ghost.py` and `ghost.out`, `explain.py`, `lvl1.py`, `lvl1all.py`, `oracle_scan.py`, `fuel_z3.py` and its `.out` files, `lts-search-five.txt`.

**Not done, not checked.**
- T5 is a paper proof: not in Lean, not refereed by a second model.
- T3 is Lean-checked for A077477's rule only; the general statement has the same four-line proof.
- "Local" for the 11 earlier statements rests on the shape of their proofs (depth ≤ 1) and the corruption test. Only A325496 is Lean-checked as local.
- Non-locality is Lean-checked for A325497 only; for the other eight it is computed.
- The five proofs were not refereed by a second model. Nothing was submitted to OEIS or Left to Solve.
- A run of `lvl1all.py` hit its time limit before its last row (A325533). A probe for period-2 structure (`lvl2probe.py`) was stopped without output.
- The statement of each of the five proofs was read against its OEIS entry by me only (definitions: `seq f g` for the avoidance set, `Nat.nth` of its complement, first differences; A325497's first four values 1, 1, 2, 6 are checked in the file).
- Prior art (`CANDIDATES.md`): abstracts and search results were read, full papers were not.
- The #881 residue-trap seed is not used in the top direction. Its trap is a residue certificate with a public modulus; what is left of it is direction 3, which is weak.
- The five new proofs are not entered in `conjectures/README.md`; that ledger belongs to the other lanes.
