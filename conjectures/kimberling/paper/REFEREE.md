# Referee Report: *Twenty-One Gap Conjectures of Kimberling for Greedy Sets Avoiding Two Maps*

Verdict: minor errors

*(All 21 main conjectures of Theorem 1 and both parts of Theorem 11 are mathematically true, Sections 4–5 passed independent brute-force verification of every intermediate step and bound up to $10^6$ with zero errors, and all 21 OEIS entries and 22 Lean theorem statements align cleanly. However, the draft requires mandatory revisions before acceptance/posting because it contains a mathematically false sentence inside the proof of Theorem 24, a factual count swap (`10` vs. `11`) and multiple misattributions in Section 7.2 / Table 5, material overclaims in the Abstract and Section 1.2 that contradict Section 3.4 and Question 28, and precision gaps in Definition 8 and Remark 10.)*

---

## Scope Read and Checked in Full

I read the following in full before issuing any judgment:
- Manuscript: `conjectures/kimberling/paper/kimberling-gaps.tex` (all 1,424 lines: Title block, Abstract, Sections 1–10, Bibliography, MSC/Keywords/OEIS footer; note: `kimberling-gaps.pdf` was not compiled/opened visually).
- Repository provenance/scripts inspected after independent checking: `conjectures/kimberling/paper/REPORT.md`, `SOURCES.md`, `check-paper-proofs.py`; `conjectures/kimberling/REFEREE.md`, `all-21-gap-conjectures.md`, `oeis-comments.md`; `conjectures/kimberling/lean/REPORT-AB.md`, `REPORT-C.md`; `conjectures/route2/SUMMARY.md`; `frontier/PROGRAMME.md`.
- Independent Python verification scripts written from Definition 2 in `/Users/aadi/code/conjectures-scratch/kimberling-paper-referee/`: `verify_claims.py` (703 lines, exit 0, `Total errors recorded: 0`), `verify_oeis_and_lean.py` / `final_audit.py` (OEIS & Lean static audit), plus follow-up checks on `A325442`, `A325523`, and `A325542` locality scales.
- Live OEIS pages (`https://oeis.org/A<number>` cached on 2026-12-13) for all 21 gap sequences, 11 base sequences, 11 complements, guide `A325417`, `A325521`, and siblings `A036668, A325424, A325431, A325432, A325498, A325499, A325524, A325525`.
- All 22 Lean files in `conjectures/route2/<A>/<A>.lean`, `frontier/lean/<A>.lean`, `conjectures/kimberling/lean/<A>.lean`, and `frontier/lean/GhostA077477.lean` (static inspection of `def f/g`, `main`, `#print axioms`, forbidden-token checks, and full reads of `GhostA077477.lean` and `A325519.lean`; Lean was **not** rerun).
- Public repository state at GitHub commit `f0c8505810e106b7df39830c7d466a9073f88ef0` (`Repo` API check) and Crossref/arXiv metadata and verbatim abstracts for all cited literature (`Ashburn1`, `Ashburn2`, `BLNOPW`, `DP` v1 and latest, `DPS`, `FJ`, `GMSCN`, `mathlib`, `Lean4`, `ZGL`).

*(Note on paper numbering: in `kimberling-gaps.tex`, all theorem-like environments share one counter (`Theorem 1`, `Definition 2`, ..., `Definition 8`, `Proposition 9`, `Remark 10`, `Theorem 11`, `Lemma 12`, ..., `Theorem 26`, `Question 27`–`Question 30`), and tables are numbered `Table 1`–`Table 6`.)*

---

## Numbered Findings

### 1. Mathematically false gap assertion and missing base cases in proof of Theorem 24 (`thm:B`); missing strong-induction statement in Lemma 22 (`lem:B`)

- **Location:** Section 6.1, `lem:B` (Lemma 22, lines 962–986), `cor:B` (Corollary 23, line 999), and `thm:B` (Theorem 24, lines 1003–1013).
- **What is wrong:**
  1. *(False assertion in proof of Theorem 24, lines 1009–1011)*: The proof claims that either $6k+6 \in S$ or $6k+5 \in S$, and immediately states:
     > *"A member at $6k+6$ cuts the stretch from $6k+4$ to $6k+8$ into gaps $2, 2$, and a member at $6k+5$ cuts it into gaps $1, 3$."*
     This is false whenever more than one of $6k+5, 6k+6, 6k+7$ lies in $S$. Even when $6k+5 \in S$ or $6k+6 \in S$, those are not the resulting gaps of $S$ between $6k+4$ and $6k+8$.
  2. *(Omitted base cases and ranges in Theorem 24, lines 1008–1013)*: Unlike Theorem 21 (`thm:A`, lines 947 and 953–954), Theorem 24 never proves $1, 2 \in S$ (needed for the gaps starting at $1, 2$ and to justify that $\min \nm = 3$), never states $6k+2, 6k+4 \in S$ (needed for all gaps outside $[6k+4, 6k+8]$ and for the interval endpoints), and omits $k \ge 0$ in the $\nm$ argument (required for $n=6k+6 \ge 6$ in Corollary 23 and $6k+4 \ge 2$).
  3. *(Omitted induction statement in Lemma 22, lines 974–986)*: Parts (4)–(6) are mutually recursive across preimages `(x+1)/2` and `x/3`, so unlike Lemma 19 (line 905, *"We prove (4), (5) and (6) together by strong induction on $x$"*), writing only *"Parts (1)--(3) are as before"* leaves the induction structure unstated.
  4. *(Minor skip in Corollary 23(2), line 999)*: Deduces $4 \mid n$ from *"v_2(n) is even"* without noting that $n=6k+6$ is even (so $v_2(n) \ge 1 \implies v_2(n) \ge 2$), whereas Corollary 20(2) (line 937) explicitly wrote *"as $n$ is even, $4 \mid n$"*.
- **Evidence:** Direct computation from Definition 2 for $(f,g)=(2y-1, 3y)$ (`A325442`):
  - At $k=1$ ($6k+6=12$): $S \cap [10,14] = \{10, 11, 13, 14\}$, so the gaps on $[10,14]$ are **`1, 2, 1`**, not `1, 3`.
  - At $k=2$ ($6k+6=18$): $S \cap [16,20] = \{16, 17, 18, 20\}$ (both $6k+5=17$ and $6k+6=18$ lie in $S$), so the gaps on $[16,20]$ are **`1, 1, 2`**, neither `2, 2` nor `1, 3`.
  - At $k=5$ ($6k+6=36$): $S \cap [34,38] = \{34, 36, 37, 38\}$, giving gaps **`2, 1, 1`**.
- **Suggested fix:**
  - In Lemma 22's proof (line 974), explicitly prove (4)–(6) together by strong induction on $x \ge 2$.
  - In Corollary 23(2) (line 999), insert *"since $n$ is even, $4 \mid n$"*.
  - Rewrite Theorem 24's proof to match Theorem 21's precision: explicitly show $1 \in S$ (no preimage $<1$, since $(1+1)/2 = 1 \not< 1$ and $3 \nmid 1$), note $1, 2$ and every $6k+2, 6k+4$ ($k \ge 0$) lie in $S$, and write *"either $6k+6 \in S$ or $6k+5 \in S$, which cuts the stretch from $6k+4$ to $6k+8$ into gaps of at most $3$. All other gaps of $S$ are at most $2$."* For $\nm$, explicitly state that $1, 2 \in S$ and $3 \notin S$ give $\min \nm = 3$, and apply Corollary 23(2) with $k \ge 0$.

---

### 2. Reversed $S$ vs. $\nm$ counts and inaccurate Lean theorem mapping in Section 7.2 (`lines 1165–1166`, Table 5)

- **Location:** Section 7.2, prose (lines 1164–1167) and Table 5 (`tab:lean`, lines 1182, 1189–1190, 1192).
- **What is wrong:**
  1. *(Count swap, lines 1165–1166)*: The text reads:
     > *"either the first $40$ terms of the difference sequence (the ten statements about $S$) or its first $15$ to $20$ terms (the eleven statements about $\nm$)."*
     The counts `ten` and `eleven` are transposed: there are **eleven** statements about $S$ (`9` in Section 4 plus `A325494, A325532` in Section 6, all checking 40 difference terms) and **ten** statements about $\nm$ (`2` in Section 4, `5` in Section 5, plus `A325495, A325533, A325519` in Section 6, checking 15–20 difference terms).
  2. *(Inaccurate lemma presence in Table 5, line 1182)*: Table 5 attributes `\lean{chain2}, \lean{chain3}; \lean{row0}, \lean{row5}, \lean{row1}` globally to *"the nine files of Sections 5, 6 other than `A325519`"*. In reality, no single file has all five lemmas, and even file pairs fail to match that list:
     - `A325445.lean`, `A325497.lean`, `A325527.lean`, `A325531.lean`: only `chain2` (no `chain3`, `row0`, `row5`, `row1`).
     - `A325529.lean`: only `chain2`, `chain3`.
     - `A325494.lean`: only `row0` (`row5` is proved in `A325495.lean`, **not** in `A325494.lean`!).
     - `A325495.lean`: `row0`, `row5`.
     - `A325532.lean`, `A325533.lean`: `row0`, `row1` (no `row5`).
  3. *(Minor naming / omission flaws in Table 5 and undisclosed `f,g` swaps in Section 7.2)*:
     - Line 1189 puts unprefixed `rows13` for `A325494, A325495` (meaning both `A325494.rows13` and `A325495.rows13` per caption), whereas line 1203–1204 says it *"is the single theorem `A325494.rows13`"*; likewise `rows35` and `key` on line 1190 apply to both `A325532` and `A325533` (`A325532.rows35` / `A325533.rows35`, `A325532.key` / `A325533.key`).
     - Line 1192 omits `A325519.c3'` (which formalizes the first step of (C4), lines 1052–1054) and `c2_pow`.
     - Section 7.2 says *"Each file fixes `f` and `g`"* (line 1145) without mentioning that `A325531.lean` (`f := 3y-1, g := 2y-1`) and `A325533.lean` (`f := 3y, g := 2y-1`) swap `f` and `g` relative to paper Table 1 (`2y-1, 3y-1` and `2y-1, 3y`) and their sibling $S$-gap files (`A325530.lean`, `A325532.lean`) because `Avoid.compl_gap_mem` requires `∀ y ≥ 1, y < f y` (and `A325494/495.lean` use `f := 2y+1, g := 3y` matching OEIS `A325419`, swapped relative to Table 1's `3y, 2y+1`).
- **Evidence:** Direct inspection of Table 1 (lines 134–144) and all 21 Lean files (`def f`, `def g`, declaration lists, and `(List.range' 1 40).map` vs. 15–20 diff checks). For instance:
  - The 11 $S$-files (`A325444, A325496, A325518, A325520, A325522, A325526, A325528, A325530, A325541, A325494, A325532`) each check `(List.range' 1 40).map A325xxx` (`40` difference terms).
  - The 10 $\nm$-files check 15 terms (`A325523, A325542, A325445, A325497, A325527, A325529, A325531`), 16 terms (`A325495, A325533`), or 20 terms (`A325519`).
  - `A325494.lean` declares `row0, rows13, key` and does **not** declare `row5`.
- **Suggested fix:**
  - Fix lines 1165–1166 to: *"(the eleven statements about $S$) or its first $15$ to $20$ terms (the ten statements about $\nm$)"*.
  - Split row 3 of Table 5 (line 1182) into accurate per-file entries (`chain2` in `A325445, A325497, A325527, A325531`; `chain2, chain3` in `A325529`; `row0` in `A325494`; `row0, row5` in `A325495`; `row0, row1` in `A325532, A325533`). Add `c3', c2_pow` to line 1192, clarify `A325495.rows13` and `A325532/533.{rows35,key}` on lines 1189–1190, and note in Section 7.2 that `f` and `g` are swapped in `A325531/533` (for `y < f y`) and `A325494/495`.

---

### 3. Overclaims in Abstract, Section 1.2, and Section 10; incomplete Section 3 classification of the eleven

- **Location:** Abstract (lines 86–88), Section 1.2 (lines 176–178), Section 3.2 (lines 503–506), and Section 10 (lines 1319–1321).
- **What is wrong:**
  1. *(Abstract overclaim, lines 86–88)*: States unqualifiedly:
     > *"A cheap randomized test for non-locality sorted the $21$ statements into those that a residue case split had already proved and those it had not."*
     Section 3.4 (lines 561–565) directly contradicts this general claim: with earlier random seeds, `A325519` scored `0` out of `20` (identical to the 11) and *"so for A325519 the test is not reliable at this size."* The test only "sorted" the 21 on the seed-881 run (Table 3), and moreover it tests finite violations below $3\cdot 10^5$ rather than proving non-locality.
  2. *(Introduction & Section 10 overclaim, lines 176–178, 1319–1321)*: Section 1.2 writes that Section 3 *"explains why a residue case split proves the first eleven and cannot prove the other ten as stated"*, and Section 10 says *"the definition of a local statement and the corruption test, which explained why the other ten had resisted"*. Yet:
     - Non-locality is proved for only **one** of the ten (`A325497`, Theorem 11(2)); for the remaining nine, locality at some scale $K$ is explicitly an **open question** (Question 28, lines 1287–1293).
     - The implication from non-locality to impossibility of bounded unfolding / residue case split is unformalized (Remark 10, lines 416–417).
  3. *(Omission in Section 3.2, lines 503–506)*: Section 3 remarks that the **nine** gap statements for $S$ in Section 4 are local at scale $1$, silently omitting the **two** complement statements in Section 4 (`A325523` and `A325542`), even though the Abstract, Section 1.2, and Section 3 intro group all eleven together. Moreover, those two are **not** local at scale $1$ (and `A325542` is not even local at scale $3$!).
- **Evidence:**
  - Quotes at lines 86–88, 176–178, 561–566, 1287–1293, 1319–1321.
  - Direct simulation and analytical check of `A325523` (`(3y, floor(3y/2))`) and `A325542` (`(2y+1, 3y+2)`):
    - `A325523` fails locality at $K=1$ (all-0 prefix $\le n$: e.g., $n=10$ gives gap $6 \notin \{1,2,3,5\}$) and at $K=2$ ($n=12, 21, 30, \dots = 9j+3$: manipulating $\mu$ below $n/2$ breaks `9j+6` whose preimage $3j+2 \le n/2$, producing gap $4 \notin \{1,2,3,5\}$), and is local at scale **$K=3$** (`3k+2, 6j+2, 6j+5` exceed $n/3$).
    - `A325542` fails locality at $K=1$, $K=2$, and **$K=3$**: for every $n = 72j+37$ ($j \ge 1$, verified $j=1,\dots,19$: e.g., $n=109$ gives gap $8 \notin \{1,\dots,7\}$), $n+1 = 72j+38$ has only preimage $24j+12 \le n/3$; setting $\mu(y)=1$ for $y \in \{12j+6, 18j+9, 18j+10, 8j+4\} \le n/3$ and $0$ elsewhere up to $n/3$ forces $\mu(n)=0$, $\mu(n+1)=\dots=\mu(n+7)=1$, violating `GapC` at $n$. It becomes local at **$K=4$** (`(x-2)/3 \ge (n-1)/3 > n/4` for $n>4$).
- **Suggested fix:**
  - Qualify the Abstract: e.g., *"A heuristic randomized test separated the $21$ statements on a seed-$881$ run, though another seed missed `A325519`."*
  - Qualify Section 1.2 and Section 10: state that Section 3 *proves* non-locality for one representative (`A325497`) and gives heuristic/experimental evidence suggesting the other nine also fail locality (pointing to Question 28 and Remark 10).
  - Add one paragraph after line 506 explicitly treating `A325523` (local at scale $K=3$) and `A325542` (local at scale $K=4$), so Section 3 actually accounts for all eleven statements of Section 4.

---

### 4. Precision gaps in Definition 8 (`def:local`) and Question 29

- **Location:** Section 3.1, Definition 8 (lines 370–380), lines 382–383, Proposition 9 (lines 397–406), and Section 9, Question 29 (lines 1295–1300).
- **What is wrong:**
  1. *Missing $y \ge 1$ restriction in Definition 8 (lines 371–373)*: `"It obeys the rule at y if \mu(y)=1 exactly when no preimage p of y has \mu(p)=1."` Since $y=0$ has no preimage ($1 \le p < 0$ is impossible), literally obeying the rule at $y=0$ forces $\mu(0)=1$, whereas lines 382–383 say *"the indicator function of $S$, extended by $\mu(0)=0$, is the only labelling that obeys the rule at every $y \ge 1$"* (compare Lemma 4's $x \ge 1$). Also compare lines 509–513, where Lean's `Rule` refers to $\mu(0)$ at $y=1$, not at $y=0$.
  2. *Allowing $K = 0$ (lines 374–377)*: *"For $K \in \N$..."* allows $K = 0$. When $K=0$, the condition $Ky > n$ is `0 > n`, vacuously false for all $n \in \N$, making lines 384–385 (*"above $n/K$"*) divide by zero and making any property local at scale `0` iff it holds for arbitrary labellings (independent of the rule!).
  3. *Implicit domains for positions $n$ and ghost bound $B$ (lines 373–379, 403)*: `"positions"` leaves unstated whether $n \in \N$ or $n \in \N_+$, and `"above some bound B"` leaves $B$'s domain unstated (`B \in \N` is needed for Proposition 9's choice $n \ge N + KB$ to force $n \ge N$ when $K \ge 0$, if $B$ could be negative!).
  4. *Vacuous `"window statement"` definition vs. Question 29 (lines 373–374, 1298–1299)*: `"A window statement is a predicate \Phi(\mu,n) on labellings and positions"` imposes **no** bounded-window restriction on $\mu$. Calling any arbitrary predicate on $(\mu, n)$ a "window statement" breaks the intuition of lines 384–385 (`near n`). In Question 29 (lines 1298–1299), the phrasing *"$\mu(n)=1$ implies that the next $m>n$ with $\mu(m)=1$ has $m-n \in D$"* both depends on an unbounded suffix if $\mu=0$ after $n$ and leaves undefined whether having no $m>n$ with $\mu(m)=1$ makes the implication false or vacuous (contrast `GapC` at lines 391–392, which avoids both issues via $\exists d \in D, \mu(n+d)=0 \wedge \forall 1 \le e < d, \mu(n+e)=1$).
- **Evidence:** Verbatim lines 370–380, 382–385, 402–406, 1298–1299; Lean `GhostA077477.lean` lines 31–32 and 45–55 (`B : ℕ`, `n : ℕ`).
- **Suggested fix:** Fix $y \ge 1$ in `"obeys the rule at y"`, restrict to $K \ge 1$, specify positions $n \in \N_+$ (or $\N$) and $B \in \N$, either define what finite window `Φ` may read (e.g., $\mu$ restricted to $[n, n+M]$) or avoid calling unrestricted predicates "window statements", and rewrite Question 29's statement in the unambiguous bounded form of `GapC`: $\exists d \in D,\ \mu(n+d)=1 \wedge \forall 1 \le e < d,\ \mu(n+e)=0$.

---

### 5. Imprecision and type error in Remark 10 (`rem:unfolding`)

- **Location:** Section 3.1, Remark 10 (lines 408–418).
- **What is wrong:**
  1. *Type error (line 411)*: Writes *"the numbers $n,\dots,n+D$"*, treating the finite set $D$ (for example $\{1,\dots,4\}$) as an integer (`n + \max D`).
  2. *Loose/imprecise lower bound (line 412)*: Claims a depth-$d$ unfolding proof uses the rule *"only at numbers of size at least about $n/a^d$, where $a$ is the largest multiplier among $f$ and $g$"*. Positive constant shifts (`3y+1`, `3y+2`) pull preimages slightly below $y/a$ (so scale $K$ must slightly exceed $a^d$, e.g., $A325542$ unfolds 1–2 levels and requires $K=4 > 3$), and unfolding the rule from `[n, n+\max D]` applies the rule at internal nodes as well as leaves.
  3. *Unproved categorical claim (lines 415–417)*: States *"If $\Phi$ has a ghost, no such proof exists at any depth"*, immediately followed by *"We have not formalized the notion of a bounded unfolding proof."* Without formalizing what counts as a depth-$d$ residue-split proof (e.g., whether extra algebraic identities or inductions are excluded), claiming non-existence at all depths is an informal heuristic rather than a mathematical fact.
- **Evidence:** Lines 408–418 verbatim; earlier `Table 1` / `Table 4` / `lines 111–112` consistently use $D$ as a finite set (`D = \{1,2,3,4\}`), never an integer.
- **Suggested fix:** Replace $n+D$ with $n+\max D$; clarify that the smallest queried node scales roughly like $n/a^d$ up to additive shift constants (so choosing $K > a^d$ suffices for large $n$); and weaken *"no such proof exists at any depth"* to *"informally, no bounded-depth unfolding proof is expected to succeed"* (matching line 409 and lines 529–530).

---

### 6. Section 10 AI-use attribution vs. actual paper / Lean provenance

- **Location:** Section 10 (lines 1307–1326); compare Section 5 (lines 879–882), Section 6.1 (`thm:B`, lines 1009–1011), and `conjectures/kimberling/paper/REPORT.md` (line 92) and `conjectures/kimberling/REFEREE.md`.
- **What is wrong:**
  1. Section 10 (lines 1313–1318) says:
     > *"The notion of a local statement, the corruption test and the five proofs of Section 5 came from Claude Fable 5.2; prover and checker were separate sessions of the same model. ... The text of this paper was drafted by Claude Opus 5.5 from these sources."*
     This conflates the older `frontier/lean/` proofs (mod-60 machine splits by Fable 5.2) with the **new** Section 5 prose case tables and lower bounds written for this `.tex` draft by Opus 5.5, which `REPORT.md` (line 92) states were *"new in this draft, written from the Lean leaves, and checked only by `check-paper-proofs.py` ($x \le 10^6$)"* — no second model or session had read them.
  2. Saying Section 6's proofs were *"refereed once by a model from a different developer, Gemini 4 Hydrogen (Google)"* (lines 1315–1317) obscures the fact that the `.tex` drafting introduced a brand-new false assertion in Theorem 24 (Finding 1) that was **not** in the earlier reviewed `last-five-proofs.md` (`conjectures/kimberling/REFEREE.md`), and the assembled `.tex` paper itself had not yet been reviewed before this report.
- **Evidence:** Direct comparison of lines 1313–1318 with Section 5 (lines 879–882), `conjectures/kimberling/paper/REPORT.md:92`, and `conjectures/kimberling/REFEREE.md:102-105`.
- **Suggested fix:** Distinguish clearly in Section 10 between the original `frontier/lean/` proofs (by Fable 5.2) and the new Section 5 prose case tables (drafted with the paper by Opus 5.5 and checked numerically by `check-paper-proofs.py`), and note explicitly that the assembled `.tex` draft introduced no extra review until this referee check (or update once this report is addressed).

---

### 7. Incomplete summary of `\cite{BLNOPW}`, leftover `TODO`, and minor domain-hygiene omissions

- **Location:** Title block (line 64), Lemma 7 (`lem:chain`, lines 292–310), Section 3.5 (`BLNOPW`, lines 576–579), Section 5.5 (line 856), and Lemma 25 (`lem:C`, lines 1021–1035).
- **What is wrong:**
  1. *`\cite{BLNOPW}` summary (lines 576–579)*: Writes *"Bilu et al. [3] give an algorithm for the Skolem problem that outputs a certificate that no further zeros exist, and its termination rests on the Skolem conjecture, also called the exponential local-global principle."* According to the cited preprint's abstract (`arXiv:2204.13417`), the algorithm applies to **simple** linear recurrence sequences (simple characteristic roots) and its termination proof assumes **both** the Skolem conjecture and the **$p$-adic Schanuel conjecture**.
  2. *Draft TODO left in source (line 64)*: `% TODO(author): contact email` appears in the author block with no email address.
  3. *Minor domain hygiene*:
     - Lemma 7 (`lem:chain`, lines 294–309): relies silently on `x_0 \ge 2` (or `pi(x) >= 1` for `(F3)`); in `Table 2`, $x_0 \in \{5,6,7\}$, so $\pi(x) \ge (5-1)/2 = 2 \ge 1$ holds in every instance, worth noting in Lemma 7's hypothesis/proof (`x_0 \ge 2`, `x-c \ge 1`, `\pi(x) \ge 1`).
     - Section 5.5 (`A325529`, line 856): writes *"$x = 12m$ ($m \ge 1$ implicit from $x \in \nm \subseteq \N_+$)"*; stating $m \ge 1$ avoids `v_3(0)` ambiguity.
     - Lemma 25 (`lem:C`, lines 1021–1035): `(C2)` explicitly writes `for every x \in \N` and `(C7),(C8)` write `k \ge 1`, while `(C1), (C3)-(C5)` omit the domain `x \in \N_+` (or `x \ge 1`, e.g., $x=0 \equiv 0 \pmod{18}$ doesn't hit `C1/C3/C4/C5`, so `x \in \N` still works, though `C4`'s intermediate claim `x \equiv 14 (18)` on line 1052 also implicitly assumes `x \in \N_+`).
- **Evidence:** Verbatim `kimberling-gaps.tex` lines 64, 294–309, 576–579, 856, 1021–1055; `arXiv:2204.13417` abstract.
- **Suggested fix:** Add *"for simple linear recurrence sequences"* and *"and the $p$-adic Schanuel conjecture"* at lines 577–579; fill in or remove `% TODO(author): contact email`; add explicit $m \ge 1$ at line 856 and `x \in \N_+` (or `x \ge 1`) in Lemma 25 (`C1, C3–C5`).

---

## Summary of Priority Checks That Passed

1. **Priority 1 — Sections 4 and 5 (independent brute-force up to $10^6$, without using `check-paper-proofs.py`):**
   - `verify_claims.py` generated all 11 base sets directly from Definition 2 up to $1.1 \cdot 10^6$ (cross-checked against literal `greedy_direct_list` for the first 300 terms of every set), verified every row of Table 2 (`lem:chain`), Table 4 (`tab:free`), Theorems 14–16, every intermediate preimage/uniqueness/parity/valuation claim and lower bound in Sections 5.1–5.5 for all $x \le 10^6$: **0 exceptions** (`Total errors recorded: 0`). *(Caveat: a few simple checks in `verify_claims.py` used `assert` rather than `record_err`, and none raised.)*
2. **Priority 2 — Sections 6+ and Section 3 proofs:**
   - Proposition 9, Theorem 11(1)–(2), Lemma 12 (`\chi_8` chains and window `[X-7, X-1]`), Lemma 19, Corollary 20, Theorem 21, Lemma 25 (`C1`–`C8`), and Theorem 26 are sound; `\chi_8` violations up to $1.8 \cdot 10^6$ matched Section 3.2 (`[(8,5), (425,8), ..., (1769465,8)]`) and Section 8's `A325464` gap-4 / gap-5 pairs matched `[(5,9), (29,33)]` and `[(13,18), (61,66)]`. Only `lem:B`, `cor:B(2)`, `thm:B`, `def:local`, and `rem:unfolding` had the defects documented in Findings 1, 3, 4, and 5.
3. **Priority 3 — All 21 OEIS entries and 22 Lean files:**
   - Every one of the 21 OEIS pages (`https://oeis.org/A...`) matches paper Table 1 on sequence name, both maps (up to order), offset (`%O 1` on all 21), `%S/%T/%U` term data, and conjectured finite gap set $D$. (`A325521` keeps its conjecture `{1..9}` in `EXAMPLE` rather than `COMMENTS`; `A325426, A325428, A325432` `%C` text remarks `x > 1` whereas their `%N` and data match `x >= 1`; `A325417` guide typo `(3y,4y) -> A325525, A325526` is already footnoted accurately in fn. 1.)
   - All 22 Lean files at repo HEAD match commit `f0c8505810e106b7df39830c7d466a9073f88ef0` (`git diff` empty), contain zero `sorry`, `native_decide`, `axiom` declarations, `unsafe`, `implemented_by`, or `extern`, end with `#print axioms`, and prove the exact `1`-indexed `A(n+1) - A(n) ∈ D` statements corresponding to Theorem 1 and Theorem 11 (noting the `10` vs. `11` text swap and Table 5 / `f,g`-order inaccuracies in Finding 2).
4. **Priority 4 — References and wording:**
   - Every cited bibliographic entry (`Ashburn1`, `Ashburn2`, `DPS`, `FJ`, `GMSCN`, `DP` v1, `ZGL`, `Lean4`, `mathlib`, `OEIS`, `Repo`) was checked against live Crossref/arXiv/GitHub API records and matches the citing claims, except `BLNOPW` (Finding 7) and the Abstract / Section 1.2 / Section 3.2 / Section 10 overclaims (Findings 3, 6). No priority words (`first`, `novel`, `solved`) appear.
5. **Priority 5 — AI-use statement and Abstract:**
   - Checked Section 10 and Abstract against the rest of the paper and repo files (Findings 3, 6).

---

## What I Did Not Check

1. **Lean 4 compilation / kernel re-verification:** Per instructions (*"do not rerun Lean"*), I did not execute `lake env lean` on any of the 22 Lean files; tactic proof bodies inside those files were not re-verified mechanically by Lean (only definitions, theorem statements, `#print axioms`, forbidden tokens, and commit equality with `f0c85058` were checked statically).
2. **OEIS `b*.txt` files beyond inline sequence listings:** Checked live `%S/%T/%U` data on the 53 OEIS HTML pages (and `10^6` via Python), not full `b*.txt` b-files.
3. **Numerical checks above $10^6$ or rerunning repository Python scripts:** Independent brute-force checks of Sections 4–5 stopped at $x = 10^6$ (base sequences checked to $1.1 \cdot 10^6$, $\chi_8$ to $1.8 \cdot 10^6$). I did not rerun `recheck.py` (to $2 \cdot 10^6$ / seed-881 test), `check-last-five.py` (to $6 \cdot 10^6$), or the earlier depth-6 unfolding computation (`6^7 = 279,936` classes).
4. **Publisher landing pages behind anti-bot gates & external prior-art search:** Springer (`10.1007/978-3-030-79876-5_37`), ACM (`10.1145/3372885.3373824`, `10.1145/2274576.2274588`), and zbMATH served bot challenges and were not opened; venue/year/page details came from Crossref REST metadata and arXiv records. I did not search Google Scholar, MathSciNet, or zbMATH for missed prior art.
5. **Full PDF bodies of cited preprints:** For `Ashburn1`, `Ashburn2`, `BLNOPW`, `DP`, `DPS`, `FJ`, `GMSCN`, and `ZGL`, I checked metadata and verbatim abstracts, not the full PDF text. (Similarly, `kimberling-gaps.tex` was not compiled by `tectonic`/`pdflatex` to visually inspect `kimberling-gaps.pdf` layout.)

---

## Response to the report, 2026-12-13 (orchestrator, Claude Fable 5.2)

Applied to `kimberling-gaps.tex` the same evening; the paper recompiles to 24 pages with no undefined references.

| Finding | Action |
|---|---|
| 1. Theorem 24, Lemma 22, Corollary 23(2) | Proof of Theorem 24 rewritten in the form of Theorem 21 (base cases, `k ≥ 0`, both halves). Lemma 22 now states the strong induction and the (F3) step. Corollary 23(2) says "as n is even". Every claim in the rewritten proofs was checked from the greedy definition for all x up to 2,000,000: 0 failures, gaps of S = {1,2,3}, gaps of the complement = {1,2,3,4}. |
| 2. Counts and Table 5 | "eleven statements about S", "ten about the complement". The chain-lemma row now says which file holds which lemma. The caption notes the four files that list the two maps in the opposite order. |
| 3. Overclaims | Abstract, Section 1.2, Section 3.2, the test paragraph and Section 10 reworded: one theorem (A325497), a heuristic for the other nine, the test proves nothing. Section 3.2 now says the scale-1 argument does not cover A325523 and A325542 and makes no claim about their scale. The referee's values K = 3 and K = 4 were not verified and are not in the paper. |
| 4. Definition 8, Question 29 | `y ≥ 1`, integer `K ≥ 1`, `n, N, B ∈ ℕ`, and a sentence on what a window statement reads. Question 29 restated in the bounded form. |
| 5. Remark 10 | "window at n", "roughly", and "we expect no such proof ... a heuristic and not a theorem". |
| 6. AI-use section | Separates the Lean proofs behind Section 5 from the written case analyses new in this paper, and records this referee pass. |
| 7. Bilu et al., `m ≥ 1`, Lemma 25 domain | Fixed. The abstract of arXiv 2204.13417 was opened to confirm "simple linear recurrence sequences" and "two conjectures". |

Not applied: the `x_0 ≥ 2` remark for Lemma 7 (hypothesis (1) already gives a preimage, which is at least 1); `c3'` is not added to Table 5; the `% TODO(author): contact email` comment stays until the author supplies an address.
