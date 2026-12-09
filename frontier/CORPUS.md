# CORPUS: what connects the conjectures the machines proved

Updated: 2026-12-09 04:00 PST. Data: Left to Solve's public repository as of 2026-12-09 02:55 PST (57,211 proof files, 41,424 statements, 26,169 reductions), compared with the 2026-12-02 clone. Scripts and result files: `frontier/corpus/` in this repository (the snapshot and the large tables are not included; the work was done in `~/code/conjectures-scratch/corpus/`) (`sh run_all.sh SNAPSHOT TABLE_DIR` rebuilds everything). Nothing was committed, pushed or posted.

Status words used below: **Lean-checked** (compiles, axioms `propext, Classical.choice, Quot.sound`, no `sorry`, no `native_decide`), **computed** (exact arithmetic in Python, not replayed in Lean), **measured** (a count from the corpus, with its script), **conjectured**.

## First screen

**Verdict.** The largest solved block (43% of the OEIS proofs) is one argument repeated, and that argument is a theorem you can state once, machine-check and run. The unsolved side is not waiting on a few famous conjectures; it is waiting on thousands of different statements of one type (a specific prime exists). The MathOverflow half of the corpus was counted, not analysed.

### The three strongest connections

| # | Connection, in plain words | Counts |
|---|---|---|
| 1 | **Finite-state means finite check.** If a sequence is counted by a machine with m states, any claimed recurrence, generating function or closed form for it is true as soon as it holds for m consecutive terms. The Left to Solve proofs I opened re-derive it by hand each time. | 5,007 of the 18,452 OEIS conjectures have this shape; 96.7% have a Lean verdict (the rest of the OEIS list: 53.7%). They are 42.9% of all OEIS proofs. Stated once and Lean-checked here; run on 1,754 OEIS conjectures of the same kind (1,680 of them never listed on Left to Solve), it decided 1,752, all true, in about 6 CPU-minutes. |
| 2 | **What resists is prime-shaped, and it is a type, not a statement.** The unsolved conjectures mostly say "a prime of this particular form exists for every n" or "infinitely often". Each is a different statement, so no single hub closes them. | 63.0% unsolved for these shapes (3,533 of 5,610) against 3.3% for shape 1. In the reduction graph, 2,217 of the 5,514 open problems have an open step about primes; only 42 open steps are shared word for word by two or more problems. |
| 3 | **Every proof is an island.** No proof file imports another, so shared lemmas are copied, not reused. Whole families are one template with the numbers changed. | 0 of 57,211 proof files import another proof. 130 template families cover 1,528 whole proofs; five templates account for 326 coordination-sequence proofs (49 MB of Lean). |

### The hubs (addendum question: what do the most problems wait on?)

Unproved statements, ranked by how many open problems close outright if the statement is proved ("closes"), next to how many have it as an open step at all ("touches"). Measured on the reduction graph, `whatif.py`.

| Hub (as it appears as an open step) | Closes | Touches |
|---|---|---|
| Schanuel's conjecture | 10 | 11 |
| Twin-prime-type step ("p and p+2 prime", per problem) | 10 | 19 |
| Primes in short intervals (Legendre and Cramér type) | 9 | 12 |
| abc | 8 | 9 |
| Riemann hypothesis, with GRH for Dirichlet L-functions and ERH for number fields | 7 | 17 |
| Goldbach-type step ("n = p + q", per problem) | 7 | 13 |

- **The single most shared open statement** is `RiemannHypothesis`, an open step of 10 problems. With GRH taken as proved, 7 problems close the day its Lean proof can be imported: Artin's primitive root conjecture (part i), Erdős 233 (upper bound) and 770 (part iii), completeness of the idoneal numbers, Mills' constant interval, the Weil positivity criterion, the Lindelöf hypothesis.
- **By type instead of by statement** the picture is much bigger: prime existence or distribution, 4,857 open steps in 2,217 problems; "for every n there exists", 3,630 in 1,628; positivity for all large n, 2,989 in 1,647.
- **Proved lemmas the most proofs reuse:** from Mathlib, `Finset.sum_congr` (13,950 files, 24%), `Finset.mul_sum` (9,734), `Finset.sum_le_sum` (8,318); `omega` appears in 68.5% of proof files and `ring` in 55.9%. Between proofs there is no reuse at all, only copying (connection 3).
- **2,003 open problems are one step from done**; 1,709 more are two steps away (`graph.py`).

## 1. The map

### 1.1 Size and sources (measured, `build_table.py`, `map_stats.py`)

| | Files | Notes |
|---|---|---|
| Proof files | 57,211 | 33,508 prove or disprove a whole problem; 23,703 are steps of a reduction |
| Whole-problem verdicts | 33,508 | 5,242 are disproofs (15.6%) |
| MathOverflow | 16,870 | 19.3% disproofs |
| OEIS | 12,069 | 11.8% disproofs |
| arXiv | 2,123 | 15.9% disproofs |
| Erdős, Green and other formal-conjectures files | 1,827 | 3.3% disproofs |
| Lean text | 2.6 GB | whole proofs 0.93 GB (median 5.9 KB, 90th percentile 64 KB, largest 653 KB); steps 1.7 GB |

- **Short proofs:** 9,001 whole proofs (27%) declare no helper lemma; 4,065 are a single short term or tactic call.
- **Long and strange:** 1% of proof files exceed 480 KB (12-02 clone). Three Erdős problems (1052, 142 lower bound, 101) own 8,020 of that clone's 18,570 reductions, in trees 20 or more levels deep.

### 1.2 The OEIS conjectures by what they assert (measured, `classify.py`, `summary.py`)

Shape is read off the Lean statement, not the subject label. A conjecture can have more than one shape.

| Shape of the statement | Total | Proved | Disproved | Unsolved | False, of decided |
|---|---|---|---|---|---|
| Generating function | 3,658 | 3,369 | 218 | 1.9% | 6.1% |
| Linear recurrence, constant coefficients | 3,028 | 2,708 | 208 | 3.7% | 7.1% |
| Linear recurrence, polynomial coefficients | 750 | 721 | 25 | 0.5% | 3.4% |
| **Identity shapes, union** | **5,007** | **4,566** | **278** | **3.3%** | **5.7%** |
| Closed form | 1,705 | 1,165 | 150 | 22.9% | 11.4% |
| Congruence or divisibility | 2,767 | 1,650 | 264 | 30.8% | 13.8% |
| Asymptotic | 1,582 | 825 | 158 | 37.9% | 16.1% |
| Inequality | 1,647 | 659 | 179 | 49.1% | 21.4% |
| Bijection or permutation | 453 | 170 | 20 | 58.1% | 10.5% |
| Mentions primes | 3,361 | 1,057 | 225 | 61.9% | 17.6% |
| Finite list is complete | 673 | 169 | 43 | 68.5% | 20.3% |
| "For every n, there exists" or positivity | 1,834 | 435 | 85 | 71.6% | 16.3% |
| Infinitely many | 988 | 200 | 50 | 74.7% | 20.0% |
| **Prime, existence, infinite, finite-list, union** | **5,610** | **1,720** | **357** | **63.0%** | **17.2%** |
| All OEIS conjectures | 18,452 | 10,644 | 1,425 | 34.6% | 11.8% |

- **The boundary in one line:** 163 unsolved against 3,533 unsolved. Of the 6,383 unsolved OEIS conjectures, 55% are in the second union and 2.6% in the first.
- **Who conjectured it predicts the outcome** (only the 3,984 conjectures whose catalogue text names the conjecturer). Colin Barker (2,392 conjectures, almost all generating functions): 0.6% unsolved, 8.3% false. Zhi-Wei Sun (104): 78.8% unsolved, 27.3% false among decided. Simon Plouffe (34): all decided, 44.1% false.
- **Shape alone predicts the next week** (measured, `predict.py`). A naive-Bayes score on shape flags, fitted on the 12-02 state, ranks the 6,582 conjectures still open that day; 602 were decided by 12-09. Out-of-time AUC 0.72. Top fifth: 21.2% decided in the week; bottom fifth: 2.0%.

### 1.3 The same argument repeated (measured, `clusters.py`)

Families are whole proofs that share at least 70% of their helper-lemma names.

| Family | Proofs | Lean | What the template is |
|---|---|---|---|
| Coordination sequences of tilings (5 templates) | 326 | 49 MB | the tiling as a periodic graph, a packed numeric certificate for its distances, checked by computation |
| Rows of two-dimensional cellular automata | 61 | 1.1 MB | the evolving pattern encoded as a finite state, one step checked by computation |
| Positions of a letter in a substitution word (2 templates) | 88 | 1.3 MB | a letter weight that the substitution multiplies by a factor below 1, so position minus n·r stays bounded |
| Mathar-type recurrences for series | 39 | 1.3 MB | a differential equation for the generating function, then read off the recurrence |
| All families of 5 or more | 1,528 | | 130 families; 14 have 20 or more proofs (646 proofs) |

- **This undercounts.** It only catches copies that kept their lemma names: of the 1,175 array-count proofs (43 MB), only 203 land in a family.
- **A second mechanism, stated and not yet tested.** The 88 substitution proofs are one fact: when the substitution's second eigenvalue is below 1 in size, the n-th position of a letter is n·r plus a bounded error, and the best bound is a finite computation. The corpus has 212 conjectures of this shape ("a(n) − n·r lies in an interval"); 51 are unsolved and 12.4% of the decided ones are false, which fits guessed constants. Prediction: each unsolved one is settled by computing the extreme error. Read from two proofs (A283964, A284469); not run.
- **Where the statement itself supplies the machine** (array counts, cellular automata, coordination sequences): 2,079 listed conjectures, 2,061 decided, in 2,061 separate Lean files totalling 110 MB.

### 1.4 The reduction graph (measured, `graph.py`, `hubs.py`, `whatif.py`)

A problem is solved if it has a whole proof, or some reduction has all its hypotheses solved.

| | Problems |
|---|---|
| With at least one reduction | 6,574 |
| Now have a whole proof | 949 |
| Closed by reductions alone | 111 |
| Still open | 5,514 (15,966 open steps) |

<details><summary>Open steps by type (11 rows) and named conjectures in catalogue text (12 rows)</summary>

| Type of open step | Steps | Problems |
|---|---|---|
| Existence or distribution of primes | 4,857 | 2,217 |
| "For every n there exists" | 3,630 | 1,628 |
| Inequality or positivity for all large n | 2,989 | 1,647 |
| Identity or equation | 1,862 | 822 |
| Asymptotic or limit | 1,164 | 535 |
| Bounded range, pure computation | 618 | 355 |
| Bounded range over primes, pure computation | 181 | 130 |
| Zeta or L-function zeros | 138 | 52 |
| Existence of an object | 84 | 60 |
| Irrationality or transcendence | 83 | 47 |
| Other | 360 | 193 |

Named conjectures by keyword in the problem text or a reduction (`named_hubs.py`; a text match, so an upper bound on real dependence):

| Named conjecture | Open problems mentioning it | Solved problems mentioning it |
|---|---|---|
| Twin primes, Polignac, bounded gaps | 317 | 79 |
| Prime k-tuples (Dickson, Schinzel, Bateman-Horn, Hardy-Littlewood) | 298 | 157 |
| Goldbach and variants | 284 | 83 |
| Mersenne, Fermat, Wieferich primes | 245 | 80 |
| Primes in short intervals (Legendre, Cramér, Oppermann, Andrica) | 186 | 67 |
| Collatz | 174 | 170 |
| Baker, Roth, Siegel, Mordell, Thue, S-units | 149 | 475 |
| Riemann hypothesis and GRH | 81 | 35 |
| abc, Szpiro, Vojta | 44 | 36 |
| Schanuel | 29 | 10 |
| Skolem, positivity of recurrences | 8 | 8 |

</details>

- **At least 355 open problems have a step that is a bounded computation** (all quantifiers bounded). Those wait on compute, not on an idea.
- **Reading:** the agents' reductions are shallow. They peel a problem down to one or two problem-specific statements, not to a named conjecture. That is why GRH, with 81 open problems mentioning it, closes only 7 through the graph as it stands.

### 1.5 What Alpöge's list changes for this corpus (planning assumptions)

| Result | Direct effect on the corpus, as the reductions stand | Mentions in open problems |
|---|---|---|
| GRH (taken as proved) | 7 problems close, 17 touched | 81 |
| abc (announced by Alpöge, proofs to be released) | 8 close, 9 touched | 44 |
| Effective Roth and Mordell (announced, as above) | 1 open step names them | 149 |
| Skolem decidable (announced, as above) | no open step names it | 8 |

- **Skolem census** (measured, `skolem_scan.py`, `lrs_census.py`; a keyword and definition scan, so a lower bound). 498 whole statements define or name a linear recurrence sequence. Pure zero-set questions, the Skolem problem proper: 7 at most, and the 4 open ones are misfiles on inspection. The corpus holds essentially no Skolem instances.
- **What sits just outside Skolem is where the open ones are:** 68 open statements.

| Statement about a linear recurrence sequence | Proved | Disproved | Open |
|---|---|---|---|
| Identity, closed form, recurrence | 290 | 20 | 21 |
| Arithmetic of the terms (primes, divisibility) | 48 | 7 | 48 |
| Sign or inequality for all n (the Positivity problem) | 10 | 3 | 10 |
| Meets another family (perfect powers, factorials, digit conditions) | 9 | 1 | 10 |
| Asymptotic | 10 | 1 | 3 |
| Zero set (Skolem) | 3 | 0 | 4 |

## 2. Connection 1 in full: the finite-check principle

### 2.1 The stronger statement

**Theorem (Lean-checked, `Conj/FiniteCheck.lean`, 418 lines, copy in `frontier/lean/`).** Let K be any field. A function on words has a *linear representation* of dimension m if it is w ↦ φ(M_w v) for a start vector v in K^m, one linear map per letter, and a linear functional φ.

| Name in the file | Statement |
|---|---|
| `LinRep.eq_zero_of_short` | If the function is 0 on every word shorter than m, it is 0 on every word. |
| `LinRep.eq_of_short` | Two representations of dimensions m and n that agree on every word shorter than m + n agree on every word. |
| `LinRep.matrix_pow_eq_of_short` | Two transfer-matrix sequences u·Aᵏv and u′·Bᵏv′ of sizes m and n that agree for k < m + n are equal. |
| `DFACount.recurrence_of_short` | If the number of length-n words accepted by a DFA with m states satisfies a constant-coefficient linear recurrence for n = 0, …, m − 1, it satisfies it for every n. |
| `DFACount.count_eq_of_short` | Two DFAs with m and n states that accept equally many words of each length below m + n accept equally many of every length. |
| `GoldenMean.fib_rec` | Worked instance: binary words with no two adjacent 1s, a 3-state DFA; the Fibonacci recurrence for all n from 3 checked cases. |

- **This is known mathematics.** The bound goes back to Schützenberger (1961) and is the standard equivalence test for weighted automata; in combinatorics it is the transfer-matrix method. Zeilberger's school calls such conjectures "provable" and declined to prove them one by one (arXiv 1707.04654, abstract read). Naming it as the theory behind the largest solved block is the finding; discovering it is not claimed.
- **What may be new:** the Lean formalisation. A search of the Mathlib checkout found no weighted automata or rational series, and two web searches found only work in progress on weighted DFAs (see the record in section 5). One search each is thin evidence.

### 2.2 Test on conjectures the corpus never saw (computed)

The OEIS marks 14,434 entries with an unproved recurrence or rational generating function ("Empirical", "Conjecture", "apparently"); 11,918 are R. H. Hardin's array counts and 10,564 of those are not on Left to Solve (`oeis_scan.py`). Two of Hardin's name templates were taken as a test: arrays where every cell has a prescribed number of equal neighbours, and arrays avoiding given patterns along rows and columns (`hardin_check.py`, `hardin_check_b.py`, `hardin_big.py`).

| | Entries |
|---|---|
| In the two templates | 1,754 |
| Decided: the empirical recurrence is true for all n | 1,752 |
| Decided false | 0 |
| Outside the class (n × n arrays, both sides grow) | 2 |
| Of the 1,752, not listed on Left to Solve | 1,678 |
| Of the 1,752, proved in Lean by Left to Solve; our verdict agrees | 74 of 74 |

- **How each is decided:** build the automaton from the entry's name, confirm it reproduces every published term (42,650 terms in all), then check the recurrence on a window of m consecutive lengths. Up to 16,384 states and recurrence order 99. About 6 CPU-minutes for everything.
- **The checker rejects wrong claims** (`hardin_mutation.py`): with one coefficient changed by 1, 292 of 292 sampled entries flip to false; with the claimed starting point moved one step earlier, 214 of 214 flip to false.
- **Status, honestly:** the theorem is Lean-checked; the 1,752 verdicts are exact Python arithmetic, not yet replayed in Lean, and each depends on the automaton matching the entry's English definition, which is tested on the published terms (median 24 per entry) and not proved. The reduction from "recurrence residual" to the theorem is two lines on paper for a start vector and is Lean-checked for the single-start DFA form.
- **Prior art:** I found proofs of specific Hardin conjectures by other methods ("Hardinian arrays", arXiv 2309.00487, seen in search results only) and no bulk proof of these two templates.

### 2.3 What the test showed that the proofs alone do not

| Observation (measured on the 1,590 entries decided by the full window) | Number |
|---|---|
| Median states m against median recurrence order d | 100 against 16 |
| Order as a fraction of states, median (10th to 90th percentile) | 0.19 (0.04 to 0.33) |
| Entries where the order equals the number of states | 0 |
| Entries whose displayed OEIS terms are fewer than 2d (too few even to fit the recurrence) | 1,019 |
| Entries whose displayed terms reach the proof window m + d | 118 |
| Entries whose b-file range reaches the proof window | 933 |

- **For 933 entries the proof was already published.** The b-file has enough terms; what was missing was the number that says how many terms are enough.
- **The recurrences are far shorter than the machine.** Nothing in the theorem explains why the order is a fifth of the state count; symmetry of the strip accounts for part of it at most (problem 3 below).
- **The boundary is sharp inside one family.** All six array-count conjectures still unsolved on Left to Solve have two growing sides or a global count (four n × n; "3n × 6 with column sums n"; "3 × n containing n copies"). No fixed-width machine exists for them, and the general question for two growing sides is undecidable territory (tiling problems).

## 3. The programme: horizons

**Definition.** Fix a class of generators (automata, recurrences, programs) with a size, and a class of claims about what they generate. The *horizon* H(s) is the least N such that any claim of size at most s that holds on all inputs below N holds everywhere. A class *has a horizon* if H is finite, and a *cheap* one if H is polynomial in s.

**First remark (proved on paper, two lines).** When there are finitely many claims of each size and single cases can be checked, a class has a computable horizon exactly when its claims are decidable. Decidability is the yes or no; the horizon is how far you have to look. So "Skolem is decidable" and "non-vanishing of a linear recurrence has a computable horizon" are the same statement, and the open question after it is the size.

**Why this is the right object for this corpus.** "Checked to n = 10⁶" is how every one of these conjectures was born. The horizon is the exact number that turns such a check into a proof, and the corpus splits along it.

| Class of claim | Horizon | Status | Share of corpus |
|---|---|---|---|
| Linear identity for a linear representation (finite-state counts, C-finite sequences, weighted automata) | the dimension m; m + n for two | Lean-checked here; classical | the 5,007 identity-shape conjectures are its territory, 96.7% decided |
| Identity for recurrences with polynomial coefficients | order plus the largest integer root of the leading coefficient | classical, not formalised here | 750 listed, 99.5% decided |
| An LRS is never zero (Skolem) | exists if Skolem is decidable with a bound (announced by Alpöge, proofs to be released) | size unknown | under 10 statements |
| An LRS is positive; an LRS meets squares, factorials, digit sets | unknown; Positivity is open beyond order 5 | open | 68 open statements |
| Residue claims on two-base recursions (Kimberling's gap families) | no bounded case split in general | the other programme's "ghost" is its proof that none exists | 21 conjectures, 11 solved |
| "A prime of this form exists for every n" | none known | open | 3,533 unsolved OEIS conjectures |

### New problems this makes askable

| # | Problem | Grade | Evidence or first step |
|---|---|---|---|
| 1 | **Replay the 1,752 verdicts in the Lean kernel.** A tactic that takes an automaton and a recurrence and checks the window without `native_decide`. | Days for m up to about 100 (half of them); the 16,384-state cases need a compact certificate | `hardin_big.py` already finds a certificate needing d matrix-vector products instead of m for 1,572 of 1,590 |
| 2 | **Finish Hardin.** 3,347 name templates, 11,918 entries, 1,754 done. Prediction: every fixed-width member is decidable this way and almost all are true. | Weeks, mechanical | false rate on the listed ones is 0.9% (11 of 1,175) |
| 3 | **The order-collapse law.** Predict the recurrence order from the constraint without computing it. Is it bounded by the number of symmetry classes of slices? | Open, medium | 1,590 data points in `hardin_results*.jsonl`; a power-law fit explains a third of the variance (order ≈ 1.5·m^0.51, R² 0.34) |
| 4 | **Diagonals.** Two entries in the test claim a constant-coefficient recurrence for n × n arrays (A299589, A303713). When does a local two-dimensional constraint have a finite-state diagonal? | Hard; undecidable in general, so the question is which constraints | the six unsolved array conjectures on Left to Solve are all of this kind |
| 5 | **Skolem's neighbours.** Given a decidable Skolem problem, is there a horizon for "LRS meets perfect powers" or for digit conditions on Fibonacci numbers? | Hard; depends on the announced results | 68 open corpus statements as a test set, listed in `t9/lrs_rows.json` |
| 6 | **Holonomic finite check in Lean.** The same theorem for polynomial-coefficient recurrences, with the integer-root bound. | Medium | would cover the 750-conjecture block (4 unsolved), today proved one differential equation at a time |
| 7 | **Why guesses beat the horizon.** Hardin's recurrences were fitted on far fewer terms than the horizon and all 1,752 are true. Prove a bound on how a recurrence of order d that fits T terms of an m-state count can fail. | Open, medium | false rates by source are measured: 0.9% (Hardin-type), 8.3% (Barker), 27% (Sun), 44% (Plouffe) |
| 8 | **Make the prime hub importable.** State Dickson's conjecture or Schinzel's Hypothesis H once in Lean and measure how many of the 4,857 prime-type open steps are literal instances. | Mechanical to measure, and it tells us whether one hub exists on the unsolved side | 298 open problems name the k-tuples family in text; only 3 have it as a formal open step |

### Real-world use, and the distance to it

- **A test suite that is a proof.** For any linear state machine (shift-register scramblers, CRC circuits and stream generators over GF(2); linear filters and counters over ℚ; weighted and probabilistic automata), `LinRep.eq_of_short` says that agreement with a reference on all inputs shorter than m + n is equivalence. The one-letter case is the Berlekamp–Massey bound from stream-cipher analysis. **Who:** anyone checking a rewritten or AI-written implementation of linear logic against a reference. **Distance:** the theorem is Lean-checked over any field; the tool that extracts m and n from real code is not written; it says nothing about non-linear logic.
- **Triage for proof queues.** Statement shape predicts machine-provability (AUC 0.72 a week ahead) and the horizon says which statements need no language model at all. On Left to Solve's own queue that is 2,061 Lean files and 110 MB for work a decision procedure does in minutes. **Who:** whoever runs or audits AI proving at scale. **Distance:** usable now as a filter; the shape classifier is regular expressions.
- **Calibrating "checked to N".** Problem 7 would give a stated risk for a fitted formula instead of a feeling. **Distance:** a research question, with data.
- **Not claimed:** a cryptographic application. The link to constrained coding (fixed-width two-dimensional constraints are strip codes, and the transfer matrix gives the strip capacity) is real, but capacity needs only the matrix, not these proofs.

## 4. Where this meets `PROGRAMME.md`

- **Same question, two sides.** `PROGRAMME.md` (ghosts) asks when a statement about a recursively defined set has any finite case-split proof, and shows a ghost is the exact obstruction. This file measures how big the finite proof is when it exists (the horizon) for the linear, finite-state side.
- **Meeting point:** both ask for a finite certificate. A ghost there shows no bounded case split exists; a horizon here says how long the check is when one does. Kimberling's 21 gap conjectures are the shared example (11 proved by one lemma, 10 resisted); in the corpus the morphic and position sequences are 11.1% unsolved against 0.5% for array counts.
- **Division of labour:** its candidate 9 ("anchoring length") was set aside there as the known cutoff idea; this file is that idea, measured on the corpus and machine-checked. Its candidate 10 (results proved "assuming GRH") is answered by the hub table: 7 close directly, 81 mention it.

## 5. Records

<details><summary>Prior-art searches run (6) and what each found</summary>

| Search | Found | Read |
|---|---|---|
| Hardin empirical recurrences, transfer matrix, automated proof | Dougherty-Bliss and Kauers, "Hardinian arrays", arXiv 2309.00487; Kauers and Koutschan's guessing survey of the OEIS, arXiv 2303.02793 | search summaries only |
| Ekhad, Sloane, Zeilberger, automated proofs of Pisot recurrences | arXiv 1609.05570, a decision procedure for Pisot sequences | search summary |
| Zeilberger and Hardin, bulk proofs | Ekhad, Yang, Zeilberger, arXiv 1707.04654, automated proofs of R. J. Mathar's conjectured recurrences, proposing the label "provable conjecture" | abstract read |
| | Dougherty-Bliss, Koutschan, Ter-Saakov, Zeilberger, arXiv 2410.07435, counting balanced 0-1 matrices | title and authors read |
| Weighted automata equivalence bound, formalised in Lean, Coq or Isabelle | Kiefer's notes, arXiv 2009.01217 (Schützenberger 1961, Tzeng 1992); no formalisation | search summary |
| Lean 4 weighted automata, rational series | a Zulip thread on weighted DFAs in progress; no equivalence theorem | search summary |
| Corpus-level analysis of Left to Solve or AI-proved OEIS conjectures | none; nearest is the benchmark paper arXiv 2608.11941 (492 OEIS conjectures, 30% resolved by language models) | abstract read |

Also: a text search of the Mathlib checkout in `~/code/conjectures-lean` for weighted automata, recognizable or rational series returned nothing relevant.

</details>

<details><summary>Files (scripts 17, tables, Lean)</summary>

- Report: `frontier/CORPUS.md`
- Lean: `~/code/conjectures-lean/Conj/FiniteCheck.lean`, copy and check log in `frontier/lean/`
- Pipeline: `~/code/conjectures-scratch/corpus/run_all.sh` runs `build_table.py`, `map_stats.py`, `graph.py`, `hubs.py`, `whatif.py`, `named_hubs.py`, `classify.py`, `clusters.py`, `skolem_scan.py`, `lrs_census.py`, `summary.py`; then `predict.py`
- Hardin experiment: `oeis_scan.py`, `hardin_check.py`, `hardin_check_b.py`, `hardin_big.py`, `hardin_mutation.py`; verdicts in `hardin_results.jsonl`, `hardin_results_b.jsonl`, `hardin_big_big.jsonl`, `hardin_results_b_large2.jsonl`
- Tables for 12-09 in `corpus/t9/` (375 MB); for the 12-02 clone in `corpus/`; all headline numbers in `corpus/digest.txt`
- Snapshot of the repository, 3.4 GB, kept for reruns: `corpus/snap/open-math-agents-main/` (remove with `rm -r ~/code/conjectures-scratch/corpus/snap` when not needed; the 800 MB download was already deleted)

</details>

### Not done

- **Lean replay** of the 1,752 verdicts (problem 1); they are computed, not machine-checked end to end.
- **Hardin's other templates:** 10,164 entries untouched.
- **MathOverflow**, half of all whole-problem proofs (16,870), was counted and not analysed.
- **Clustering by argument** used lemma names only; the structural hashes in the table are computed and unused.
- **Hub counts** rest on pattern matches over step text; a schema-level hub for the prime steps (problem 8) was not built.
- **Skolem census** is a keyword scan and a lower bound.
- **formal-conjectures, erdosproblems and the Palomar registry** were used only through Left to Solve's copies.
