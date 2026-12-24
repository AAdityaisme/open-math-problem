# Referee Report: `lengyel-transfer-period`

Date: 2026-12-23
Reviewed folder: `/Users/aadi/.t3/projects/open-math-problem/conjectures/lengyel-transfer-period`
Primary source: A. Danai, P. Ellis, T. A. Thanatipanonda, *Two Dimensional Subtraction -- Transfer Games*, [arXiv:2602.14325v2](https://arxiv.org/abs/2602.14325v2) (submitted 15 Feb 2026, revised 22 May 2026), Conjecture 8.3 (`\label{conjecture - main2}`).

---

## 1. Fidelity of the Lean Model to arXiv:2602.14325v2

Verified directly against the arXiv TeX source (`main.tex` of `2602.14325v2`):

- **Game rules (`Move`).** Definition 1.1–1.2 of the paper defines $L(b; x_1, y_1; x_2, y_2)$ on $\mathbb{N}^2$ with legal moves adding $(0, -b)$, $(-x_1, y_1)$, $(-x_2, y_2)$ whenever the target remains in $\mathbb{N}^2$, for $b, x_1, x_2 \in \mathbb{N}^+$ and $y_1, y_2 \in \mathbb{N}$. `Move` in `LengyelTransferPeriod.lean` (lines 13–16) transcribes this literally, instantiated at $y_1 = 0$ with hypotheses `0 < b`, `0 < x₁`, `0 < x₂`, `0 < y₂`, `y₂ < 2 * b`, `Nat.gcd x₁ x₂ = 1`, `Nat.gcd b y₂ = 1`.
- **Nim-values (`IsNimValue`).** `IsNimValue` defines $g(p) = \inf \{n \in \mathbb{N} \mid \forall q,\ \mathrm{Move}(p, q) \to g(q) \neq n\}$. Every position has at most $3$ options, so the complement is always nonempty and `sInf` on `ℕ` is literally $\operatorname{mex}$. Existence (`exists_isNimValue`) and uniqueness (`nim_unique`, by strong lexicographic induction on $(x, y)$) are both proved.
- **Meaning of "period" (`IsHorizontalPeriod`, `IsLeast`).** The paper introduces pure periodicity in §1–2, proves *eventual* horizontal periodicity in Lemma 2.5, and then uses "horizontal period" throughout §5, §7, and §8 to mean the **least eventual horizontal period** (with exact vertical period $2b$, i.e. holding for all $y \in \mathbb{N}$). In particular, §5 (*Long preperiods*, Proposition 5.1(ii),(iv)) explicitly exhibits games covered by Conjecture 8.3 ($L(b;1,0;1,b\pm 1)$ for even $b$) having preperiod $b - 2$ and period $4b = g(b, 1, 0, 1, b \pm 1)$, and Theorem 1.7's proof in §7 relies on eventual diagonal periodicity (Proposition 7.2 + Lemma 3.7). Thus `IsHorizontalPeriod g p := 0 < p ∧ ∃ X, ∀ x ≥ X, ∀ y, g (x + p, y) = g (x, y)` together with `IsLeast` matches the paper's intended statement exactly.
- **Exception list (`Excluded`).** Line-by-line comparison against Conjecture 8.3 (`main.tex`, lines 1344–1350):
  1. Corollary 6.2(a), bullet 1 ($x_2 = kx_1$ odd $k$, $y_2 = 0$) $\leftrightarrow$ disjunct 1 (vacuous under $y_2 > 0$, faithfully retained).
  2. Corollary 6.2(a), bullet 2 ($x_2 = kx_1$ even $k$, $y_2 = b$) $\leftrightarrow$ disjunct 2.
  3. Corollary 6.2(b), bullet 1 ($x_1 = kx_2$ odd $k$, $ky_2$ even multiple of $b$) $\leftrightarrow$ disjunct 3.
  4. Corollary 6.2(b), bullet 2 ($x_1 = kx_2$ even $k$, $ky_2$ odd multiple of $b$) $\leftrightarrow$ disjunct 4.
  5. Proposition 5.1(i) ($L(b; 1, 0; 1, b-1)$, $b$ odd) $\leftrightarrow$ disjunct 5.
  6. Proposition 5.1(iii) ($L(b; 1, 0; 1, b+1)$, $b$ odd) $\leftrightarrow$ disjunct 6.
  7. Proposition 7.4 ($x_1 = x_2 = 1$, $|y_1 - y_2| = b$, here $y_2 = b$) $\leftrightarrow$ disjunct 7.
  8. Proposition 8.1 ($b = 1$, $x_1$ odd, $x_2 = x_1 \pm 1$, $y_2 = 1$) $\leftrightarrow$ disjunct 8.
  9. Proposition 8.2(i)–(ii) ($L(2; 2, 0; 3, 1)$ and $L(2; 2, 0; 3, 3)$) $\leftrightarrow$ disjunct 9.
  10. Proposition 8.2(iii)–(iv) ($L(3; 3, 0; 2, 1)$ and $L(3; 3, 0; 2, 5)$) $\leftrightarrow$ disjunct 10.

  The correspondence is exact: neither over-excluding nor under-excluding any case of Conjecture 8.3.
- **Lean integrity.** Inspected `LengyelTransferPeriod.lean` (1,660 lines; identical to `/Users/aadi/code/conjectures-lean/Conj/LengyelTransferPeriod.lean`) and `checks/lean-full.log`. Zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, or `partial` declarations; all three exported theorems depend only on `[propext, Classical.choice, Quot.sound]`. (No Lean build was run during refereeing.)

---

## 2. Step-by-Step Verification of the Proof

Audited both `PROOF.md` and the full Lean implementation in `LengyelTransferPeriod.lean`:

1. **Reduction to three symbols (§1; `Sys`, `nim`, `per`, `enc_nim`, `enc_period`).**
   Collapsing $\{2, 3\} \mapsto 2$ via `st` and default column $D(z) = \mathbf{1}_{z \bmod 2b \ge b}$ gives $f(x, z+b) = f(x, z) \oplus 1$ on $\{0,1\}$ and fixed on $2$, hence vertical period $2b$. Re-expanding $2 \mapsto 2 + D(y)$ (`enc`) satisfies the literal mex equation on $\mathbb{N}^2$ (checked all cases of `st` and $y < b$ vs $y \ge b$), and preserves eventual horizontal periods since $D(y)$ is independent of $x$. Valid.
2. **Diagonal persistence and $2$-strip (§2; `persist`, `mono`, `strip`, `persist_all`).**
   `persist`, `mono` (every $2$ at $(x+N, z-c)$ comes from a $2$ at $(x, z)$), the $2$-strip rule ($f(x, z) = 2 \implies x \bmod N \ge M = \max(x_1, x_2)$), and `persist_all` (cells with a child outside the strip persist forever along $(+N, -c)$) are clean and verified.
3. **Eventual diagonal periodicity (§3; `stable`, `chain_end`, `nowrap`, `D_moves`, `diag_ne`, `closed`, `diag11`).**
   - By `mono` and finiteness of $\mathbb{Z}/N\mathbb{Z} \times \mathbb{Z}/2b\mathbb{Z}$, after some $X$ every $2$ is `Forever`.
   - For $x_1 \neq x_2$: `nowrap` forces the residue mod $N$ along a chain of bad pairs to strictly increase by $w = |x_1 - x_2|$ without wrapping around past $M$, so chains terminate; at the terminal link (`chain_end`), the non-$2$ sibling persists constantly along the diagonal while its partner equals $D(z - c - nc)$, contradicting `D_moves` (which holds for $\gcd(b, c) = 1$ whenever $b \ge 2$ or $c = 1$, covering all $0 < c < 2b$).
   - For $x_1 = x_2 = 1$, $c \neq b$: reflection `refl` ($z \mapsto b - 1 - z$, $c \mapsto 2b - c$) reduces to $0 < c < b$. With $e = b - c$, the closed form `closed`
     $$f(2n, Y - nc) = \min\bigl(n,\ \lfloor Y/e \rfloor,\ \lfloor (b-1-Y)/e \rfloor\bigr) \bmod 2 \qquad (0 \le Y < b)$$
     was checked directly via `step2` and `ev_nim` in both branches ($n+1 \le h(Y)$ using `D_down`, and $h(Y) \le n$ with wraparound at $Y < e$ or $b - 1 - Y < e$). Taking $n \ge b$ yields eventual diagonal periodicity on even columns and hence all columns (`diag11`). Valid.
4. **Survival of $2$s outside the exceptions (§4; `alive1`–`alive5`, `vert_exact`).**
   Assuming no $2$s for $x \ge X$:
   - **4a ($x_2 < x_1 < 2x_2$, `alive1`) & 4b ($x_1 < x_2 < 2x_1$, `alive2`):** `line1`/`line2` plus persistence of low ($j < w$) and mid ($m + j$) columns yields $kc \equiv b \pmod{2b}$ (resp. $(1-k)c \equiv b \pmod{2b}$). For $w \ge 2$, coprimality $w \nmid \max(x_1, x_2)$ gives two consecutive $k$'s, forcing $2b \mid c$ (`twoMult`), impossible. For $w = 1$, $b = 1$ forces $x_1$ odd (Proposition 8.1); $b \ge 2, \min(x_1, x_2) = 2$ forces $b \mid 3$ (resp. $b \mid 2$), giving Proposition 8.2; and for $b \ge 2, \min(x_1, x_2) \ge 3$, persistence of column $\min(x_1, x_2) + 2$ (`both_low` + `persist_all`) forces $D(z - c) = D(z)$ (resp. $D(z + 2c) = D(z)$) whenever $D(z) = D(z+c)$, which fails at explicit witnesses ($z = 0$ or $b-1$; resp. $z = b-1-c$ or $2b-c$). Every arithmetic inequality and boundary check holds.
   - **4c ($x_1 \ge 2x_2$, `alive3`) & 4d ($x_2 \ge 2x_1$, `alive4`):** Any $2$ in the first block is isolated and persists forever (`iso`, `iso_all`), so the first block is $2$-free. Explicit formulas `cols1`/`cols2` force $2b \mid q(c+b) + c$ (resp. $2b \mid c - qb$). For $\min(x_1, x_2) \ge 2$, two consecutive $q$'s exist by coprimality and give a contradiction ($c = b \implies b = c = 1$, parity mismatch in 4c; $2b \mid b$ in 4d). For $\min(x_1, x_2) = 1$, the single congruence reduces cleanly to Corollary 6.2(b) (in 4c) and Corollary 6.2(a) bullet 2 (in 4d).
   - **4e ($x_1 = x_2 = 1$, $0 < c < b$, `alive5` + `vert_exact`):** Absence of $2$s makes $c$ an eventual vertical period. In `vert_exact`, setting $F(Y) = f(2n, Y - nc)$ for $n \ge \max(X, b)$ and $d = \gcd(t, 2b)$ with $2b = dr$: even $r$ contradicts $F(Y+b) = 1 - F(Y)$; odd $r = 2r' + 1 \ge 3$ writes $d = 2\beta$, $b = \beta(2r'+1) \ge 3\beta$, giving $F(\beta) = 1$ and $F(\beta-1) = 0$. Since $\beta \le b - 1 - \beta$, the closed form forces $\lfloor \beta/e \rfloor \neq \lfloor (\beta-1)/e \rfloor$, hence $e \mid \beta \mid b$ and $e \mid c$, so $e = 1$ ($c = b - 1$) and $\beta$ odd, hence $b$ odd (Proposition 5.1(i)/(iii)). Thus $2b \mid t$, contradicting $0 < c < b$ for $t = c$. Valid.
5. **Divisibility $N \mid p$ and exact characterization (§5–6; `N_dvd`, `period_iff`, `isHorizontalPeriod_iff`, `horizontal_period`).**
   - If $d = \gcd(p, N) < N$, then $d \le N/2 \le M$; starting from a late $2$ at column $x$, choosing $k \ge 0$ with $kp \equiv d(N/d - 1)\lfloor x/d \rfloor \pmod N$ puts $(x + kp) \bmod N = x \bmod d < d \le M$, contradicting `strip`. Thus $N \mid p$.
   - Writing $p = Nk$, eventual diagonal periodicity gives $f(x + Nk, z) = f(x, z + kc)$. Exact vertical period $2b$ follows from column $0$ persistence (`pers_low` + `D_exact`) when $x_1 \neq x_2$ and from `vert_exact` when $x_1 = x_2 = 1$. Hence $p$ is an eventual horizontal period iff $p > 0$ and $2b \mid kc$, i.e. $\frac{2b(x_1+x_2)}{\gcd(2b, y_2)} \mid p$.

No mathematical gaps or errors were found in either `PROOF.md` or `LengyelTransferPeriod.lean`.

---

## 3. Independent Numeric Spot Check

Ran an independent Python script computing the literal 2D Sprague–Grundy table on $\mathbb{N}^2$ directly from the three moves $(0, -b), (-x_1, 0), (-x_2, y_2)$ (using exact triangular column heights, without assuming vertical period $2b$ or using `st`), verifying $\mathcal{SG}(x, y+b) = \mathcal{SG}(x, y) \oplus 1$ on $4b$ rows and finding the exact least eventual horizontal period and preperiod.

- **32 non-excluded rulesets** across all five proof regimes ($x_1 = x_2 = 1$ with $c < b$ and $c > b$, including long preperiods; $x_2 < x_1 < 2x_2$ with $w = 1$ and $w \ge 2$; $x_1 < x_2 < 2x_1$ with $w = 1$ and $w \ge 2$; $x_1 \ge 2x_2$ with $x_2 = 1$ and $x_2 \ge 2$; $x_2 \ge 2x_1$ with $x_1 = 1$ and $x_1 \ge 2$; up to $b = 7$): **32/32 matched** $g(b, x_1, 0, x_2, y_2) = 2b(x_1+x_2)/\gcd(2b, y_2)$ as the least eventual horizontal period.
  Selected witnesses (confirming nonzero preperiods in covered cases):
  - `L(4; 1,0; 1,3)`: $g = 16$, least $p = 16$, preperiod $2$
  - `L(6; 1,0; 1,5)`: $g = 24$, least $p = 24$, preperiod $4$
  - `L(1; 4,0; 3,1)`: $g = 14$, least $p = 14$, preperiod $7$
  - `L(4; 3,0; 2,1)`: $g = 40$, least $p = 40$, preperiod $5$
  - `L(3; 2,0; 3,1)`: $g = 30$, least $p = 30$, preperiod $15$
  - `L(2; 3,0; 5,1)`: $g = 32$, least $p = 32$, preperiod $16$
  - `L(3; 4,0; 1,2)`: $g = 15$, least $p = 15$, preperiod $0$
  - `L(7; 5,0; 3,4)`: $g = 56$, least $p = 56$, preperiod $0$
- **16 excluded rulesets** covering every nonempty disjunct of `Excluded` (disjuncts 2–10): **16/16 had least period strictly smaller than $g$** (confirming sharpness of the exception list), e.g. `L(1;1,0;2,1)` ($p=2 < 6$), `L(3;3,0;1,2)` ($p=6 < 12$), `L(2;2,0;1,1)` ($p=4 < 12$), `L(5;1,0;1,4)` ($p=2 < 10$, preperiod $4$), `L(1;3,0;2,1)` ($p=2 < 10$, preperiod $5$), `L(2;2,0;3,1)` ($p=4 < 20$, preperiod $10$), `L(3;3,0;2,1)` ($p=6 < 30$, preperiod $5$).

---

## 4. Prior Work & Openness Verification

Checked independently on 2026-12-23:

- **arXiv (`2602.14325`):** v2 (22 May 2026) remains the latest version; Conjecture 8.3 is open there.
- **OpenAlex:** Querying `ids.arxiv:2602.14325` returned `W7129350668` with `cited_by_count = 1`. The single citing paper is `W7162311448`, *Generalizing OOOOOOB* by the same authors (Discrete Mathematics Letters 18 (2026), 129–136, DOI `10.47443/dml.2026.142`, arXiv:2605.23213). Checking the TeX source of `2605.23213` confirms it only cites `2602.14325` in passing for vector games generally and does not address Conjecture 8.3. (Note: `RESULT.md` reports OpenAlex citation lookups failed / found 0 citing papers; this minor log inaccuracy does not affect novelty.)
- **Authors' later work (arXiv API & Crossref):** Thanatipanonda's and Danai/Ellis's 2026 works after May 2026 (`2605.23213` *Generalizing OOOOOOB*, Makruk tablebases, dice-sum hitting times, pattern-avoiding permutations, card guessing) are all on unrelated topics.
- **DataCite:** Searching `Two Dimensional Subtraction Transfer Games` returns only `10.48550/arxiv.2602.14325` plus unrelated Zenodo items; `query=2602.14325` returns 0.
- **Web / Google Scholar / Hexagon:** Web search found one additional citing preprint, `hexagon:2611.01142` (*Nim-values of two-move and symmetric three-move vector subtraction games, with machine-checked proofs*, S. H. Chakrawar, 27 Nov 2026), which studies Larsson–Saha–Yokoo's symmetric three-move subtraction game $T(a,b)$ and only cites `2602.14325v2` for background. No published or posted proof of Conjecture 8.3 was found.
- **`trureturing` mirror (`/Users/aadi/code/conjectures-scratch/trureturing-mirror/repo`) & GitHub API:** Confirmed that all `lengyel` hits in the mirror are either Tamás Lengyel's 1995 Fibonacci $p$-adic valuation theorem (`lengyel1995fibonacciorder` and citations in `Library/notes/*`, `Problems/oeis-a074724*`, `Problems/oeis-a319197*`, `Problems/bala-a007820.md`) or `flengyel/FailureOfComposition` in license notices; the `Ellis`/`Thanatipanonda` hits are for their 2022 `cut` paper (`arXiv:2203.02457`) and 2014 Zudilin paper (`arXiv:1403.4962`). GitHub search on `the-omega-institute/trureturing` confirms `2602.14325` appears only in closed screening PR #8954 (2026-09-20), with no subsequent issue, PR, or formalization.
- **`lean4human-repos.tsv`:** Confirmed zero hits on `2602.14325` or Lengyel transfer games (the `EllisThanatipanonda` hits are `CutFamilyA`/`B`/`C` from their 2022 paper).
- **`peers-shared/`:** Checked all repositories, including `ArtificialZeng_AI-Has-Taste` (no hits), `FlareZ123_sniper` (only `danai-ellis-thanatipanonda-oooooob` for `2605.23213` and Lengyel 2017 Franel valuations), and `blakestone-x_math` (`Danai-Ellis-Thanatipanonda-Q5-Odd-Even-Diagonal-Transfer-Family-0241`, which explicitly addresses §10 Question 5 and states it does not resolve Conjecture 8.3).

---

## 5. Verdict and Rating

**Verdict: ACCEPT**

**Rating: Substantive** — The paper already proved that the horizontal period divides $g(b, x_1, 0, x_2, y_2)$, but its authors explicitly identified characterizing non-extinction of $2$s ("eventual vector elimination") as the open obstruction to Conjecture 8.3. The proof resolves that obstruction uniformly across all four unbounded parameters via five genuinely distinct structural arguments (line-propagation congruences and a column-$(\min(x_1,x_2)+2)$ persistence obstruction for $w=1$, isolated-$2$ permanence and exact initial-block formulas when one step is at least twice the other, and an exact nested-stripe closed form with parity-jump vertical minimality when $x_1 = x_2 = 1$), paired with a clean, axiom-clean 1,660-line Lean 4 formalization faithful to the source. It is elementary rather than deep, but clearly neither a finite check nor a direct consequence of a known periodicity theorem.
