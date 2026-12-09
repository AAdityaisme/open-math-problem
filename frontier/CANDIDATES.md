# Candidates and prior-art record

Updated: 2026-12-09 05:05 PST. Final for this run. 16 candidates, 3 kept, 13 cut or merged. Results for the top direction are in `PROGRAMME.md`.

Planning assumptions: the generalised Riemann hypothesis is proved; Alpöge's 7 December list (abc, effective Roth and Mordell, Vojta, Zilber–Pink, decidability of Skolem's problem) is treated as true for planning. Anything here that leans on those is marked **[A]**; in text meant for publication they read "announced by Alpöge, proofs to be released".

## The cut in one table

| # | Direction | Verdict | One-line reason |
|---|---|---|---|
| 1 | **Ghosts: a local-global principle for machine proofs** (profinite models as the exact obstruction to finite residue proofs) | **KEPT, top** | One definition sorted Kimberling's 21 conjectures and gave 5 new Lean-checked proofs; linear recurrences (Skolem certificates) and Collatz-type recursions are the next families |
| 2 | **Reading-robust statements** (a theorem must hold for every admissible reading of its statement: junk values, conventions, offsets) | **KEPT** | Directly usable on the AI-proved corpus and on statement-only releases; mathematics is lighter and parts are known under other names |
| 3 | **Hidden-modulus traps** (residue certificates that exist but are hard to find; the residue trap as the noiseless skeleton of approximate-GCD encryption) | **KEPT, weakest** | The one honest bridge from our seeds to cryptography; mostly a reframing of known schemes, kept for its open problems |
| 4 | Decidability frontier for two-base affine recursions (Kimberling's family as a class) | merged into 1 | Same objects; direction 1 supplies the mechanism |
| 5 | Residue-depth hierarchy as a calibrated benchmark for AI provers | merged into 1 | A use of direction 1, not a separate programme |
| 6 | Blind proof search (hide the statement from the prover, transport the proof back) | cut | Instance-hiding is a known field with known impossibility results; new part is thin |
| 7 | Deletion-robust additive bases (finite #881; graceful degradation by raising the order) | cut | Finite version is trivial near 0; the non-trivial version is robust sparse sensor arrays, a known field |
| 8 | Private-target sets as a cryptographic primitive (veto / mandatory-signer structure) | cut | Every use I found is done better by commitments or signatures; the additive structure adds nothing |
| 9 | Anchoring length (how many data terms pin down a definition in a class) | merged into 2 | It is one of the certificates in direction 2; alone it is the known "ansatz / cutoff" idea |
| 10 | Unconditional-isation of "assuming GRH" cryptography **[A]** | cut | A backlog, not a new problem family; and the corpus agent is already counting "assuming X" hubs |
| 11 | After Skolem: decidability just outside linear loops **[A]** | merged into 1 | Positivity and two-base recursions are exactly where direction 1 predicts the gap |
| 12 | Planted-proof theorem distributions (benchmarks that cannot be saturated) | cut | Equivalent to one-way functions when hardness is meant seriously; no insight content |
| 13 | Reversibility-typed agent actions (an agent confined to provably undoable actions) | cut | Real use, thin mathematics; the systems idea exists (undo runtimes for agents) |
| 14 | Proof-carrying agent actions / policy certificates | cut | Proof-carrying code and proof-carrying authorisation under a new name |
| 15 | Additive bases as range-proof and precomputation tables | cut | Already deployed mathematics (sum-of-squares range proofs; fixed-base exponentiation tables) |
| 16 | Weight reduction for weighted threshold cryptography | cut | Someone else's well-posed 2023 problem; nothing of ours bears on it |

## The 16 candidates

**1. Ghosts (kept, top).** A statement about a recursively defined set of integers is *local* if it follows from the recursion above n/K alone; a *ghost* is a labelling that obeys the recursion above some point and breaks the statement infinitely often, or a point of the profinite completion carrying such a labelling. Local = has a finite residue proof = has no profinite ghost (paper proof). First results, Lean-checked: a separation on A077477, an explicit ghost, and five open OEIS conjectures proved by adding the lemma the ghost points to. Use: telling a program verifier or a proof farm whether more unfolding can ever work, and what lemma to add if not. Everything is in `PROGRAMME.md`.

**2. Reading-robust statements (kept).** An informal statement has a set of formal readings (which value a partial operation takes outside its domain, whether 0 is a natural number, the offset, exact or at-most). A machine-checked theorem is *robust* if it holds for all of them and an *artifact* if it holds only for the library's choice. Certificate: the same theorem proved with the operation replaced by an arbitrary one satisfying its specification. Use: auditing statements whose proofs nobody reads.

**3. Hidden-modulus traps (kept, weakest).** In the #881 construction a target is unreachable because of its residue modulo a public Q. Hide Q behind noise and the same fact is the decryption-correctness statement of encryption over the integers. Question family: when is a residue certificate hard to find, and what can be built from that gap.

**4. Two-base decidability frontier.** Greedy avoidance sets for (2y, 3y+1)-type maps are the losing positions of a game with moves x → x/2 and x → (x−1)/3. Membership is computable in polylog time (O(log² x) reachable positions), yet bounded-gap statements resist. Sits next to Büchi arithmetic with two bases, which is undecidable. Pure; no use of its own. Merged into 1.

**5. Residue-depth ladders as benchmarks.** Families of true statements provable at unfolding depth k and provably not at depth k−1, as a difficulty scale for provers with a theorem behind each rung. A use of 1.

**6. Blind proof search.** If questions are the scarce asset, hide the question from a commodity prover: mask the statement, get a proof of the masked one, map it back. Abadi–Feigenbaum–Kilian showed generic information-theoretic instance hiding of NP-hard problems is impossible unless the polynomial hierarchy collapses; private SAT solving and zero-knowledge proofs of Lean theorems exist. What would be new (proof transport checked by the kernel) is small.

**7. Deletion-robust additive bases.** Finite form of #881: lose f elements, recover by allowing one more summand. Near 0 small elements are always essential, so the finite question is trivial; the asymptotic one is #881 itself. For differences instead of sums this is the theory of robust sparse sensor arrays (essential sensors, fragility), which exists.

**8. Private targets as a primitive.** "Every representation of n_a uses a" reads like a veto. Every system I could name gets the same guarantee from a signature.

**9. Anchoring length.** For a class of definitions, the number of initial terms that separates any two members. Classical for linear recurrences (2d terms) and automata; it is Zeilberger's "ansatz" principle. Kept only as one certificate type in 2.

**10. Unconditional-isation [A].** With GRH a theorem, results proved "assuming GRH" become theorems: Miller's deterministic primality test, Bach's bounds, class-group computations behind CSI-FiSh, the equivalence of the supersingular endomorphism-ring and isogeny-path problems, expander bounds for isogeny graphs. Valuable, but it is clearing a list.

**11. After Skolem [A].** If Skolem's problem is decidable, zero-reachability for linear loops is a procedure. Just outside: Positivity, two matrices, piecewise-affine maps, two-base recursions. Direction 1 gives these a common description (where the local-global principle fails).

**12. Planted-proof distributions.** Sample a true statement with a hidden proof. Serious hardness is one-way functions (factoring, hash preimages), which measures no mathematics.

**13. Reversibility-typed agents.** Allow an agent only actions with a proved undo inside its own permissions; irreversibility then equals information sent to an observer outside the system. Useful, shallow.

**14. Proof-carrying actions.** Default deny; an action is allowed when a checked proof of compliance comes with it. Necula's proof-carrying code and Appel–Felten's proof-carrying authentication.

**15. Additive bases in deployed cryptography.** Squares are a basis of order 4; that is how integer range proofs work (Lipmaa, Groth, Sharp). Fixed-base exponentiation tables are finite additive bases (Brickell–Gordon–McCurley–Wilson). Known and deployed.

**16. Weight reduction.** Turning real stake weights into few integer tickets for threshold schemes. A live problem with owners.

## The other two kept directions in full

### Direction 2: reading-robust statements

**Definition.** Fix a library in which partial operations are made total by a default value (x/0 = 0, a − b = 0 on ℕ when a < b, an out-of-range list entry, the terms of a sequence before its offset). For a formal statement T, a *reading* of T replaces each such operation ⊙ by a function ⊙′ that agrees with ⊙ on its mathematical domain and is arbitrary outside it. T is **robust** if every reading is provable, equivalently if T is provable with ⊙′ universally quantified under the agreement hypothesis. T is an **artifact** if T is provable and some reading is false. The *guard* of T is the weakest hypothesis under which it becomes robust.

| # | Problem | Grade |
|---|---|---|
| R1 | A Lean command that builds the quantified reading T^∀ from T and tries the original proof on it; prove the transformation sound | Mechanical |
| R2 | Rate of artifacts among the 41,424 machine-proved statements on Left to Solve | Empirical; needs the corpus tables |
| R3 | Decide robustness for linear arithmetic with truncated subtraction and division by constants | Medium |
| R4 | Compute the guard for that fragment | Medium |
| R5 | Initial-term readings: a window statement about a division system is robust to every change of finitely many initial terms iff it has no seed ghost. Tie to P2 of `PROGRAMME.md` | Easy one way; the converse is P2 |
| R6 | Reading-robustness report on the 41 statement-only Lean files of 7 December (announced by Alpöge, proofs to be released) | Applied, a week |
| R7 | Offset readings for OEIS statements: a(n) against a(n+1), offset 0 against 1 | Easy |

- **Why an expert would care.** A Lean proof certifies the formal statement and says nothing about whether that statement is the one the paper meant; default values are a known way the two come apart. A robustness proof is a kernel-checked certificate that one class of such gaps is absent, which a linter cannot give.
- **Why now.** Tens of thousands of machine-proved statements exist that no person has read.
- **Prior art (it is a known, young field).**
  - [A Guard-Aware Junk-Value Linter for Lean 4](https://neurips.cc/virtual/2026/168432) (NeurIPS 2026; abstract page read through a search summary): a registry of 1,056 declarations with default-value behaviour; 269 candidate unfaithful statements in 13 Lean benchmarks, with Lean certificates for 96 false ones.
  - [Faults in Our Formal Benchmarking](https://arxiv.org/abs/2606.29493) (arXiv, 2026; abstract fetched): dataset defects in Lean benchmarks.
  - [miniF2F-Lean Revisited](https://arxiv.org/abs/2511.03108) (search hit, not opened).
  - Underspecification as the standard treatment of partial functions in logics of total functions ([Journal of Automated Reasoning 2025](https://link.springer.com/article/10.1007/s10817-025-09722-z), search summary only).
- **Verdict.** Not a new field. What would be ours: robustness as a theorem instead of a lint, the guard, and R5, which makes locality (direction 1) a special case. No theorem proved in this run.

### Direction 3: hidden-modulus traps

**Definition.** A *residue trap* is a finite set A of integers, a modulus Q and a target n such that every representation of n as a sum of at most h elements of A uses a designated element b, and the reason is visible modulo Q (in the #881 construction b is alone in its residue class). The *hidden-modulus trap problem*: given A with every element except b perturbed by noise of absolute value at most ρ, and Q secret, decide whether n has a representation avoiding b, or find Q.

| # | Problem | Grade |
|---|---|---|
| H1 | Noise-free case: Q is a common divisor of differences of elements in the same class, so a few gcds reveal it. Write the attack and its cost | Easy (not run) |
| H2 | With noise, relate the problem to approximate GCD in both directions | Medium |
| H3 | Do the additive invariants of the #881 set (its B₂, Sidon-type, conditions) leak more than random approximate-GCD samples? | Medium |
| H4 | Can "only the holder of b can represent n" be made a one-time signature or veto whose security reduces to approximate GCD? | Hard, may be empty |
| H5 | A generic lower bound for finding a residue certificate when the modulus is hidden | Hard |

- **Why an expert would care.** Approximate GCD is one of the few assumptions stated over plain integers, and its structured variants are thinly mapped. That is the whole case, and it is thin.
- **Why now.** Nothing specific; the #881 constructions exist and are Lean-checked, which is the only new input.
- **Prior art.** This is the approximate-GCD problem of [van Dijk, Gentry, Halevi, Vaikuntanathan (ePrint 2009/616)](https://eprint.iacr.org/2009/616) with a structured sample distribution; attacks in [ePrint 2015/1145](https://eprint.iacr.org/2015/1145) and the noise-free analysis cited there (search summaries, papers not opened).
- **Verdict.** Kept as the third because the other 13 were worse, not because it is good. I have no evidence the structured version is hard and ran nothing. The brief's "planted or trapdoor structure" reading of the residue trap did not survive: with a public modulus the trap is a certificate, not a secret.

## Prior-art record

All searches on 2026-12-09 with the web search tool (one query each unless noted), plus arXiv abstract pages fetched directly. "Read" below means the abstract or the page section named, never a full paper. **Not searched:** Google Scholar, MathSciNet, zbMATH (no access). ECCC and IACR ePrint: one site-restricted query each.

### Direction 1 (ghosts)

| Query (shortened) | What came back | Bearing |
|---|---|---|
| "Skolem conjecture" "exponential local-global principle" | [Skolem Meets Schanuel, arXiv 2204.13417](https://arxiv.org/abs/2204.13417) (abstract read); [Thackeray, arXiv 2501.19387](https://arxiv.org/abs/2501.19387) (abstract read); [arXiv 2609.16392](https://arxiv.org/abs/2609.16392) (abstract read: the prime-power strengthening is false, explained by p-adic and "twisted rational" zeros); [On the p-adic Skolem Problem, arXiv 2504.14413](https://arxiv.org/abs/2504.14413) (abstract read) | **Closest classical relative.** A local-global principle for a certificate, with p-adic zeros as the obstruction, for linear recurrences. Our definition is the analogue for divisional recursions and for proofs |
| Collatz "2-adic" local obstruction | [arXiv 2601.12772v1](https://arxiv.org/abs/2601.12772v1) (v1 abstract read): the 2-adic solution of the Collatz cycle equation is called a "ghost cycle"; Presburger arithmetic and finite automata cannot separate it from integer cycles. The current version has another title (Büchi-arithmetic undefinability of the Collatz transition relation, Dhiman and Pandey) | **Same word, same intuition, different object.** One equation (cycles), no notion of locality of a statement, no equivalence theorem, no lemma extraction |
| "counterexample to induction" k-induction p-adic OR profinite | k-induction papers: [arXiv 1904.02501](https://arxiv.org/abs/1904.02501), [arXiv 1706.02136](https://arxiv.org/abs/1706.02136) (abstracts read). Nothing p-adic | **The verification-side ancestor.** A ghost is a counterexample from the over-approximating step, for unfolding proofs over the integers |
| Sierpiński numbers without covering set | [Wikipedia: Sierpiński number](https://en.wikipedia.org/wiki/Sierpi%C5%84ski_number) (section read): most known Sierpiński numbers have covering sets; Izotov 1995 proved some without one. A search summary of the Erdős problem 1113 page reports the Filaseta–Finch–Kozek conjecture (every Sierpiński number is a perfect power or has a covering set); page not opened | "Does every true instance have a residue proof" is an old question for one family |
| Klarner–Rado affine maps, avoidance | [Klarner's sequences have density 0, arXiv 2611.22034](https://arxiv.org/abs/2611.22034) (abstract read): profinite group ℤ_P for sets generated by 2x, 3x+2, 6x+3 | Same completion, closure sets instead of avoidance sets, density instead of proofs |
| double-free, multiple-free greedy sets, A003159 | The greedy double-free set is "even 2-adic valuation" (classical); {a,b}-multiplicative sets in Integers | The chain lemma for one map is classical. Not found for two maps |
| win-move game, well-founded semantics | [arXiv 1312.2919](https://arxiv.org/abs/1312.2919) (abstract read) and related | Our rule is the win-move program; nothing about integers or completions |
| combinatorial game n → n/2 or (n−1)/3 | Mark and i-Mark games ([arXiv 2007.00721](https://arxiv.org/abs/2007.00721)), subtraction-division games ([arXiv 2603.10414](https://arxiv.org/abs/2603.10414)); search summaries only | Different games (floor division with subtraction). Not this family |
| Stanley sequences, seed dependence | [Rolnick, arXiv 1408.1940](https://arxiv.org/abs/1408.1940), [Moy–Rolnick, arXiv 1502.06013](https://arxiv.org/abs/1502.06013); search summaries only | Seed dependence of a greedy sequence is a studied theme for 3-term-progression-free sets. Different rule, no proof-theoretic reading |
| "bit-width independent" proofs, 2-adic | [Niemetz et al., arXiv 1905.10434](https://arxiv.org/abs/1905.10434); search summary only | Proofs valid at all bit-widths. Adjacent on the verification side; no 2-adic limit object |
| Dafny OR F* fuel, "no amount of fuel" | [F* manual](https://fstar-lang.org/tutorial/book/under_the_hood/uth_smt.html), [Verus guide](https://verus-lang.github.io/verus/guide/recursion.html) (both opened: fuel bounds recursive unfolding) | The mechanism exists. Found nothing that certifies when no fuel suffices |
| local-global principle + recursively defined sequences + residue case analysis + nonstandard model | Skolem again; Lipshitz's local-to-global principle for existential Presburger arithmetic with divisibility | Nothing with our definition |
| proof complexity + case analysis modulo residue classes + obstruction (open web; then restricted to ECCC, arXiv, Dagstuhl) | Resolution over linear equations, polynomial calculus degree bounds, bounded arithmetic | Nothing matching |
| property independent of initial terms + greedy sequence + 2-adic valuation | Nothing matching | |

**Verdict for direction 1.** Each ingredient has an owner. I found no statement of the definition (locality of a statement about a recursively defined integer set), of the equivalence (T5), or of the use (lemma from the ghost). Strongest honest claim: these 15 queries and 9 abstracts turned up no prior version. The word "ghost" is taken, in a neighbouring sense, by the January 2026 Collatz preprint; cite it.

### The five conjectures (A325445, A325497, A325527, A325529, A325531)

- Local OEIS clone of 2026-12-09: each entry has one comment line, the conjecture; no proof.
- Left to Solve: `gh search issues --repo lefttosolve2/open-math-agents "<id>" --include-prs` for the five and their base sequences (A325418, A325422, A325463, A325465, A325441, A077477): no hits. Control query a325498: three hits. Raw output: `~/code/conjectures-scratch/frontier/lts-search-five.txt`. Local list of 57,057 proof files (2026-12-08): no file for any of the five.
- Web search for the five A-numbers with "proved 2026": Kimberling-related papers on other entries only ([arXiv 2611.36931](https://arxiv.org/abs/2611.36931), [2610.05776](https://arxiv.org/abs/2610.05776), [2611.36940](https://arxiv.org/abs/2611.36940), [2510.11318](https://arxiv.org/abs/2510.11318)).
- Route 2's own record (`conjectures/route2/PRIOR-ART.md`, same day) reached the same conclusion for all 21 and adds an arXiv author search.
- Not checked: Left to Solve pull requests opened after about 04:20 PST today; the OEIS live site (the clone was used).

### Directions 2 and 3

Listed inside each direction above.
