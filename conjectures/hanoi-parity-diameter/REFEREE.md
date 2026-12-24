# Referee Report: `hanoi-parity-diameter`

**Claimed result:** For every integer $n \ge 1$, $\operatorname{diam}(\widetilde{H}_4^n) = A_n = a_n$ (E.-M. Mehiri, *The Parity-Constrained Four-Peg Tower of Hanoi Problem and Its State Graph*, arXiv:2510.22361v2 / *Theoret. Comput. Sci.* **1088** (2026) 116283, Conjecture 5, label `conj:diameter_equals_a_n`).
**Division of work:** Upper bound $\operatorname{diam}(\widetilde{H}_4^n) \le a_n$ and equivalence `DiameterConjecture ↔ (∀ n ≥ 1, A n = a n)` are new here (`HanoiParityDiameter.lean`); lower bound $A_n \ge a_n$ is imported from Finnegan Norris's Lean-checked proof of Mehiri's Conjecture 2 (`github.com/12fn/mehiri-parity-hanoi`, commit `7dbba48d`, Apache-2.0) and combined via `Bridge/Hanoi.lean` and `Split/Full.lean`.
**Method:** Independent source audit against the arXiv TeX (`2510.22361v2`), upstream GitHub repo (`12fn/mehiri-parity-hanoi@7dbba48d`), all 211 `.lean` files in `full-source/`, `full-build/`, `PROOF.md`, `RESULT.md`, and prior-work databases/corpora. No Lean build was run.

---

## 1. Faithfulness of Lean Definitions to arXiv:2510.22361v2

Checked directly against `main.tex` of `arXiv:2510.22361v2` (Sections 2, 3, "State Graph", and Conclusion) vs. `HanoiParityDiameter.lean` (identical to `/Users/aadi/code/conjectures-lean/Conj/HanoiParityDiameter.lean`):

| Concept | Paper (`arXiv:2510.22361v2`) | Lean (`HanoiParityDiameter.lean`) | Match |
|---|---|---|---|
| Pegs & disc labels | $P = \{N_1, N_2, E, O\}$ coded $0,3,1,2$; discs $d \in \{1,\dots,n\}$ ($1$ smallest) | `inductive Peg \| N1 \| E \| O \| N2`; disc $d$ indexed by `i : Fin n` with $d = i.\mathrm{val} + 1$ | Exact |
| Vertices $V(\widetilde{H}_4^n)$ | $\{s \in \{0,1,2,3\}^n \mid (d\text{ even} \Rightarrow s_d \neq 2) \wedge (d\text{ odd} \Rightarrow s_d \neq 1)\}$ (Sec. State Graph, eq. 1) | `State n := {s : Fin n → Peg // ∀ i, (Even (i.val + 1) → s i ≠ .O) ∧ (Odd (i.val + 1) → s i ≠ .E)}` | Exact |
| Edges $E(\widetilde{H}_4^n)$ | Differ in one disc $d$, $s_d \neq t_d$ (both allowed), and no smaller disc $k < d$ on $s_d$ or $t_d$ (Sec. State Graph, eq. 2) | `Adj s t`: `∃ d, s.1 d ≠ t.1 d ∧ (∀ k ≠ d, s.1 k = t.1 k) ∧ ∀ k < d, s.1 k ≠ s.1 d ∧ s.1 k ≠ t.1 d`; `graph n : SimpleGraph (State n)` | Exact |
| Perfect states & $A_n$ | Initial $S_0 = ([n],\varnothing,\varnothing,\varnothing)$ ($0^n$), target $(\varnothing,\varnothing,\varnothing,[n])$ ($3^n$); $A_n$ = minimum moves $N_1 \to N_2$ | `tower1 n` (all `.N1`), `tower2 n` (all `.N2`), `A n := (graph n).dist (tower1 n) (tower2 n)` | Exact |
| Recurrence $a_n$ | Prop. 1, eqs. (3)–(6): $h_3^k = 2^k - 1$; $a_0=b_0=c_0=d_0=0$, $a_1=b_1=c_1=d_1=1$; $a_n = 2b_{n-1}+1$; parity-split coupled recurrences for $b_n, c_n, d_n$ | `h3 k := 2 ^ k - 1`, `a`, `b`, `c`, `d` match every branch, floor division `⌊(n-1)/2⌋`/`⌊(n-2)/2⌋`, and base case ($a_1 = 2b_0 + 1 = 1$) | Exact |

**Connectedness / Mathlib `diam` pitfall:** In Mathlib, `SimpleGraph.diam` is `ediam.toNat` (which defaults to `0` on disconnected graphs). Here `graph_connected n` and `ediam_ne_top n` are proved unconditionally for every $n$, ruling out the `⊤`-to-`0` degeneration for both `dist` and `diam`.

---

## 2. Theorem Statement, Hypotheses, and Soundness Audit

- **Paper (`main.tex`, `conj:diameter_equals_a_n`, lines 3199–3204):**
  "For every integer $n \ge 1$, the diameter of the state graph $\widetilde{H}_4^n$ is equal to the optimal number of moves for the full-tower transfer objective: $\mathrm{diam}(\widetilde{H}_4^n) = A_n = a_n$."
- **Lean (`full-build/Split_Full.lean` = `full-source/split/Split/Full.lean`):**
  ```lean
  theorem HanoiParityDiameter.diameter_conjecture :
      ∀ n : ℕ, 1 ≤ n → (graph n).diam = A n ∧ A n = a n
  ```
  Matches verbatim with **no extra hypotheses**. (Note: `HanoiParityDiameter.lean` standalone only proves `diam_le_a`, `conjecture_iff`, and `conjecture_of_optimality` with `A_n = a_n` as hypothesis; `RESULT.md` states this accurately.)
- **Axioms (`full-build/final-axioms.log`, produced by `full-source/split/Split/Audit.lean`):**
  Both `HanoiParityDiameter.diameter_conjecture` and `Mehiri.conjecture2` depend exclusively on `[propext, Classical.choice, Quot.sound]`.
- **Static audit of all 211 `.lean` files in `full-source/`:**
  - Zero occurrences of `axiom`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `@[extern]`, `ofReduceBool`, or `ofReduceNat`.
  - All finite verifications use `decide +kernel` (kernel reduction, no compiler trust).
  - Exactly two files contain `sorry`: `full-source/dry/Dry/Chk.lean` (16 sorries) and `full-source/split/Split/AsmTest.lean` (77 sorries). Tracing the exact transitive import closure of `Split.Full` (120 local modules + `Conj.HanoiParityDiameter` + `Mathlib` + `Mathlib.Tactic.IntervalCases`) confirms **neither file is imported**; the transitive closure of `Split.Full` has **0 sorries**.
- **Minor housekeeping note (non-blocking):** `full-build/build.log` shows an early failed `Forms rc 1` before `fixspec.py` patched `Forms.lean` and does not record the subsequent successful `Forms` build (which is present in the scratch log `blog/Forms.log` with `rc 0` and was required for `RunI1..StepSound`, `Main2`, and `Full` to compile). Also `full-source/` contains unused scratch/test files (`dry/`, `Split/{AsmTest,K4,K8,Probe,T}.lean`, `peer-files/lean2/Mehiri2/RunI5.lean`), and `HanoiParityDiameter.lean:331` emits one benign unused-variable warning (`hj`). None affects soundness.

---

## 3. Audit of `PROOF.md` and the 81-Case Certificate Structure

Every step of `PROOF.md` was checked mathematically and matched against `HanoiParityDiameter.lean`:

1. **Relative peg encoding (`Pos = {L, R, H}`):** Maps $N_1 \mapsto L$, $N_2 \mapsto R$, and each disc's own parity peg $p(d) \mapsto H$. Because opposite-parity discs occupy disjoint physical parity pegs ($E \neq O$), two discs collide iff `x = y ∧ (x ≠ H ∨ same = true)`. Formalized faithfully (`Free`, `dec_eq_iff`, `toState_ofState`, `Step.adj`).
2. **Three-peg block moves:** Among $k$ discs indexed $0,\dots,k-1$, exactly $\lfloor k/2 \rfloor$ share parity with disc $k$ (cost $A = 2^{\lfloor k/2\rfloor}-1$) and $\lfloor (k+1)/2 \rfloor$ have opposite parity (cost $B = 2^{\lfloor (k+1)/2\rfloor}-1$), satisfying $A \le B \le 2A + 1$. When one class sits on $H$, it does not block the other class, which transfers as a standard 3-peg tower (`class_move`). Sound.
3. **Arithmetic of $b_n$:**
   - (i) $b_{k+3} = b_k + 3A + 2B + 4$: verified for both parities of $k$ directly from Mehiri's coupled recurrences (`b_rec`).
   - (ii) $b_k + A + 1 \le b_{k+1}$: step-3 induction from (i) using $B \le 2A+1$ (`b_step`).
   - (iii) $2b_k + 2 \le b_{k+2}$: step-3 induction from (i) (`b_double`).
4. **Lemma 1 (sorting to $S_n(y)$ in $\le b_n$ moves):**
   - Base cases $n \in \{0,1,2\}$ are direct ($b_0=0, b_1=1, b_2=2$).
   - Step $n = k+3$: with discs $k, k+1, k+2$ at $(r,q,t)$ and target $y$, there are $3^4 = 81$ cases. Applying IH at level $k$, $k+1$, or $k+2$ leaves remaining budgets:
     - from $S_k(z)$ (`e0`, 24 cases): $b_{k+3} - b_k = 3A + 2B + 4$ by (i), cap `(3,2,4)`;
     - from $S_{k+1}(z)$ (`e1`, 12 cases): $b_{k+3} - b_{k+1} \ge (2A+2) + (B+1) = 2A + B + 3$ by (ii) twice, cap `(2,1,3)`;
     - from $S_{k+2}(z)$ (`e2`, 45 cases): $b_{k+3} - b_{k+2} \ge 2A + 2$ by (ii), cap `(2,0,2)`.
     Counts $45 + 12 + 24 = 81$ match `plan` in `HanoiParityDiameter.lean`.
   - **Soundness of the finite-state certificate:** After the entry IH, discs $< k$ form two uniform parity blocks $(x, y)$, so states live in the 5-tuple quotient `Node = (x, y, r, q, t)` (`G k u s`). `edge` permits only valid class transfers (requiring the other class at `H`) or legal single moves of discs $k, k+1, k+2$ checking `Free` against all strictly smaller components (`edge_sound`). `chain` sums cost triples `(nA, nB, n1)` (`chain_sound`). `fits c cap` checks a valid sufficient condition for $c_1 A + c_2 B + c_3 \le \mathrm{cap}_1 A + \mathrm{cap}_2 B + \mathrm{cap}_3$ for all $A \le B \le 2A+1$ (`fits_sound`: trading $A \le B$ when $c_2 \le \mathrm{cap}_2$, or $B \le 2A+1$ when $c_2 \ge \mathrm{cap}_2$). All 81 plans are verified by `plan_ok` via `decide +kernel`. Completely sound.
5. **Main upper bound ($\operatorname{dist}(s,t) \le a_n$):**
   - Base cases $n \le 2$ are direct (`reach_all`).
   - Step $n = k+3$, largest disc $k+2$ at $x$ vs. $x'$:
     - $x = x'$: IH on $n-1$ discs plus $a_{n-1} \le a_n$ (`a_mono_step`).
     - $\{x, x'\} = \{L, R\}$: Lemma 1 moves both to $S_{n-1}(H)$ (freeing $L$ and $R$), plus 1 move of disc $n-1$: $2b_{n-1} + 1 = a_n$.
     - $\{x, x'\} = \{p, H\}$ with $p \in \{L, R\}$ (`neutral_home`, symmetric): moving disc $k+2$ between $p$ and $H$ requires $p$ free of all smaller discs and $p(k+2)$ free of disc $k+2$'s parity class. Both meeting states $V$ (disc $k+1$ at $H$, discs $0\dots k$ on $p'$) and $X$ (disc $k+1$, disc $k$, and disc $k$'s smaller class on $p'$; disc $k+1$'s smaller class at $H$) legally allow this move (`mV`, `mX`).
       - Costs to $V$ (`to_V`, when disc $k+1 \in \{H, p\}$): IH on $k+1$ discs ($a_{k+1} = 2b_k + 1$) + at most 1 move of disc $k+1 \le 2b_k + 2$.
       - Costs to $X$: disc $k+1$ at $p'$ gives $b_{k+1}$ via Lemma 1 (`to_X`); at $p$ gives $b_{k+1} + 2A + 2$ via Lemma 1 to $S_{k+1}(H)$ + 4-step node plan (`to_X`); at $H$ gives $b_k + A + 2B + 3$ via Lemma 1 on $k$ discs + 3 explicit node plans by disc $k$'s peg (`home_to_X`).
       - Combining across all 9 pairs of positions of disc $k+1$: if neither is at $p'$, meet at $V$ in $\le 2(2b_k+2)+1 \le 2b_{k+2}+1$ by (iii); if either is at $p'$, meet at $X$ with worst totals $b_{k+1} + (b_k + A + 2B + 3) + 1 \le 2b_{k+1} + 2B + 3 \le 2b_{k+2} + 1$ (by (ii) at $k$ and $k+1$) and $2b_{k+1} + 2A + 3 \le 2b_{k+2} + 1$ (by (ii) at $k+1$ and $A \le B$).
   - Every arithmetic and combinatorial step checks out. (Tiny stylistic note: `PROOF.md` uses `A` both in $A_n$ and as shorthand $A = 2^{\lfloor k/2\rfloor}-1$; unambiguous via subscripts, no error.)

---

## 4. Audit of Imported Theorem (Finnegan Norris, `12fn/mehiri-parity-hanoi`)

- **Provenance & license:** Verified directly against `https://github.com/12fn/mehiri-parity-hanoi` at commit `7dbba48d` (2026-12-23T05:20:32Z, `HEAD` of sole branch `main`), author Finnegan Norris (`12fn`). Code/Lean license is Apache-2.0 (`LICENSE` matches `full-build/LICENSE-norris` byte-for-byte); paper text is CC BY 4.0. All 11 sampled files in `full-source/peer-orig/` (`Defs.lean`, `Main.lean`, `Main2.lean`, `CompStep.lean`, `Forms.lean`, `StepSound.lean`, `Final.lean`, `Run/{I4,I13,S0,S5}.lean`) match GitHub `7dbba48d` byte-for-byte.
- **Scope of Norris's repo:**
  - *Claims:* Kernel-checked Lean 4 proofs of Mehiri's Conjectures 1 (`Mehiri.conjecture1`), 2 (`Mehiri.conjecture2`), and 3 (`Mehiri.conjecture3'`), plus a refutation/correction and computer-assisted (non-Lean) proof of Conjecture 4. README discloses AI-agent production (Claude models directed by F. Norris) with no line-by-line human check.
  - *Explicitly does NOT address:* README states verbatim: *"Mehiri's Conjecture 5 (diameter of the state graph) is not addressed"* and lists *"Mehiri's Conjecture 5 (the diameter of the state graph equals $a_n$)"* under *"What remains open"*. Same scope in `12fn/open-math-progress/research/mehiri-parity-hanoi/README.md`.
- **Used as stated & faithfulness of bridge and split rebuild:**
  - `Mehiri.Defs.lean` is completely unmodified between `peer-orig` and `peer-files`. `Mehiri.Conjecture2` states `∀ n, A n = a n ∧ B n = b n ∧ C n = c n ∧ D n = d n`, where `Mehiri.A n` is the minimum legal move count from `start n` (all `N1`) to `tgtA n` (all `N2`).
  - `Bridge/Hanoi.lean` (`conjecture_of_mehiri`) maps any walk in `HanoiParityDiameter.graph n` to a legal `Mehiri.Reach` path (`adj_step`, `walk_reach`), proving `Mehiri.A n ≤ A n` (`mehiri_A_le`) and `Mehiri.a n = a n` (`a_eq`), then uses `(h n).1` (`Mehiri.A n = Mehiri.a n`) directly to conclude $a_n \le A_n \le \operatorname{diam} \le a_n$.
  - Audited every diff in `norris-7dbba48d.patch` (`peer-orig` vs. `peer-files`):
    1. Two 1-line Mathlib compatibility edits (`convert this using 1; omega` $\to$ `<;> omega`) in `Mehiri/Main.lean` and `Mehiri/Upper.lean`.
    2. Decomposition of `Mehiri2/Forms.lean` (into `FormsA/B/S`, `FormsT0..3`, `FormsK0..4`, plus `IntInst.lean` matching `twLit0..3` proved equal to `twTabRec NN 8 0..3`) with unchanged exported statements (`E2`, `twForm_ok`, `instN_ok`).
    3. Splitting of Norris's 16 heavy `decide +kernel` certificates (`I4..I13`, `S0..S5`) into 77 independent kernel units each (`uR`, `u2`, `u3`, `u4`, `u6`, `u8`, `uA`) assembled via `Mehiri.checkStep_of_split` (`Split/Basic.lean`). Verified programmatically that all 16 theorem statements in `Split/{I4..I13,S0..S5}.lean` are textually identical to `peer-orig/lean2/Mehiri2/Run/*.lean`, and `RunI1..3` are identical to `Run/I1..3`.
    4. `Main2.lean` alters only its import list to pull `RunI1..3` and `Split.{I4..I13,S0..S5}`; the proof and exported `Mehiri.conjecture2` are unchanged.
  - Attribution and Apache-2.0 compliance are properly handled in `RESULT.md`, `PROOF.md`, `Bridge_Hanoi.lean`, `Split_Full.lean`, `LICENSE-norris`, and `norris-7dbba48d.patch`.

---

## 5. Prior-Work Check

- **arXiv & published version:** `arXiv:2510.22361v2` / *Theoret. Comput. Sci.* **1088** (2026) 116283 (`10.1016/j.tcs.2026.116283`) leaves `conj:diameter_equals_a_n` open. arXiv API searches (`all:"parity-constrained" AND all:Hanoi`, `au:Mehiri AND all:Hanoi`) return no follow-up resolving Conjecture 5.
- **Crossref:** `10.1016/j.tcs.2026.116283` reports `is-referenced-by-count: 0`.
- **DataCite (`api.datacite.org/dois`):** Queries for `2510.22361`, `mehiri hanoi`, `parity-constrained hanoi`, `mehiri-parity-hanoi`, and `hanoi parity diameter` return only `10.48550/arxiv.2510.22361` (Mehiri's paper itself).
- **OpenAlex:** API queries from this host returned HTTP 429 (`Too Many Requests`) even with polite `mailto`; cross-checked via Crossref, DataCite, arXiv, Zenodo, GitHub, and web search with 0 hits for any proof of Conjecture 5.
- **GitHub & `12fn`:** Repository search for `2510.22361`, `mehiri hanoi`, `parity-constrained hanoi` returns only `12fn/mehiri-parity-hanoi` (Conjectures 1–4 only). `12fn/open-math-progress` has `research/mehiri-parity-hanoi` (same scope, Conjectures 1–4 only) and `research/cyclic-hanoi-diameter` (different graph: cyclic ring digraph, Berend–Sapir 2006).
- **Local corpora:**
  - `/Users/aadi/code/conjectures-scratch/lean4human-repos.tsv`: 0 hits for `hanoi|mehiri|2510.22361|12fn|norris`.
  - `/Users/aadi/code/conjectures-scratch/peers-shared/`: 0 hits for `2510.22361` or `mehiri`; all `hanoi` hits are unrelated (zero-forcing reconfiguration distance in `FlareZ123_sniper`, cyclic Hanoi in `rainwangphy_aftd` and `oneski_left-to-solve-dossiers`).
  - `/Users/aadi/code/conjectures-scratch/trureturing-mirror/repo`: 0 hits for `2510.22361` or `mehiri` (sole `hanoi` hit is an unrelated trace file under `BalancedDoubleStars`).

No prior proof of $\operatorname{diam}(\widetilde{H}_4^n) \le a_n$ or of Mehiri's Conjecture 5 was found.

---

## Verdict and Assessment

- **Verdict:** **ACCEPT**
- **Rating of OUR half ($\operatorname{diam}(\widetilde{H}_4^n) \le a_n$):** **light**
  - *Justification:* Our half is genuine, clean, non-trivial mathematics—not a trivial corollary of Norris's theorem (which gives no arbitrary-pair diameter bound), and it requires both the strengthened sorting invariant $S_n(y)$ in $b_n$ moves (step-3 induction + 81 finite-state plans) and the genuinely clever two-meeting-state ($V$/$X$) argument for `neutral_home`, plus solid Lean 4 formalization and sound certificate-splitting engineering. Even so, it is a one-page elementary constructive upper bound driven by a 56-line Pareto BFS (`plans.py`), whereas the deep and difficult half of $\operatorname{diam}(\widetilde{H}_4^n) = A_n = a_n$—the optimality lower bound $A_n \ge a_n$—is entirely Norris's theorem. On a binary `substantive` vs. `light` scale, OUR half is **light**.
