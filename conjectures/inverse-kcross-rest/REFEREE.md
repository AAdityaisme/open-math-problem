# Referee Report: `inverse-kcross-rest`

**VERDICT: FIX** (Lean proof, statements, counterexample, and priority all **PASS**; minor writeup fixes needed in `PROOF.md` only — see end.)  
**PRIORITY: OPEN**

---

## 1. Source Paper Statements vs. Lean Statements

Source: Kai Liang and Muxi Li, *A Weak Solution of Inverse Treblecross*, [arXiv:2604.16759v2](https://arxiv.org/abs/2604.16759) (v1: 18 Apr 2026; v2: 16 Oct 2026; v3 returns HTTP 404 as of 2026-12-23). Checked directly against the arXiv TeX source (`note.tex`, `reduce.tex`, `mainthm.tex`, `openprob_new.tex`) and DeepMind's `google-deepmind/formal-papers-2026` (`arxiv/2604.16759/Papers/arxiv_2604_16759/OpenProblems.lean`).

### 1.1 Game Definition and Position Encoding
- `InverseKcrossRest.lean` imports `Conj.InverseKcrossOdd` (already accepted in `../inverse-kcross-odd/REFEREE.md`), where `sg 3 n S` is the normal-play Sprague–Grundy value on a strip `range n` with occupied set `S : Finset ℕ` and forbidden-run predicate `NoRun 3 S`.
- `Board := List Bool` (`true` = `X`, `false` = empty cell `.`), `e n := List.replicate n false`, `occ L := (Finset.range L.length).filter (fun i => L[i]? = some true)`, `Legal L := NoRun 3 (occ L)`, and `G L := sg 3 L.length (occ L)`.
- `g_eq_sg` proves `g L = sg 3 L.length (occ L)` for every `L` satisfying `NoRun 3 (occ L)`, via `legal_iff` (`NoRun 3 (occ (p ++ true :: q)) ↔ trail p + lead q ≤ 1` whenever `NoRun 3 (occ (p ++ false :: q))`).
- Single-piece encoding: `[a X b]` is `e a ++ true :: e b` of length `a + b + 1` with occupied set `{a}` (`g_single`). Matches the paper (`note.tex`) and DeepMind's `singleX a b` literally.

### 1.2 Conjecture `conj:cover` (`openprob_new.tex:14-27`, `mainthm.tex:89-108`)
- **Paper verbatim**:
  > For all single-piece boards $[a X b]$ with $a,b\ge 2$, the regular set $R$ contains every state with $\mathcal{G}\le 1$, except the isolated states $[1 X 1]$, $[1 X 4]$, and $[4 X 4]$ (up to left--right reflection), which have value $1$ and lie outside $R$.
- **Paper's internal slip**: the statement writes $a, b \ge 2$ yet lists $[1 X 1]$ and $[1 X 4]$ ($a = 1$) as exceptions; the Remark also says $[1 X 0] = [1 X]$ lies outside $R$, whereas by Definition `def:regular_states` (`mainthm.tex:89-108`), $[X \bar 1], [\bar 1 X] \in R_{-1}^* \subset R$ and $[X \bar 6], [\bar 6 X] \in R_1^* \subset R$ (it lies outside $R^{(1)}$, not $R$).
- **Regular set `InR` and `chi2`**:
  - `chi2 n := [1, 0, -1, 1, 0, -1, 0, 1, -1, 0].getD (n % 10) 0` matches `Table 1` (`note.tex:44`) entry-for-entry.
  - `InR a b` matches the single-piece members of $R = R_1^{(1)} \cup R_{-1}^{(1)} \cup R_1^* \cup R_{-1}^*$ literally: `chi2 a * chi2 b = ±1` or `(a = 0 ∧ b % 10 ∈ {1, 6})` or `(b = 0 ∧ a % 10 ∈ {1, 6})`.
- **Lean statements**:
  - `conj_cover` proves the full biconditional for **all** `a, b : ℕ` (`a, b ≥ 0`) with exceptions `{(1, 1), (1, 4), (4, 1), (4, 4)}`, and explicitly proves those four satisfy `sg 3 (a + b + 1) {a} = 1 ∧ ¬ InR a b`.
  - `conj_cover_two` restricts to `2 ≤ a`, `2 ≤ b`, leaving only `(4, 4)`.
  - Compared with DeepMind's `OpenProblems.lean`: `ConjCover` quantifies over all boards with `w.count true ≤ 1` (adding empty boards `[n]`, all of which belong to $R^{(0)} \subset R$ since $\chi_1(n) \in \{1, -1\}$), and `ConjCoverGeTwo` is the `2 ≤ a`, `2 ≤ b` version. `conj_cover` strictly covers every reading of `conj:cover` (all `a, b ≥ 0`, `a, b ≥ 1`, `a, b ≥ 2`, and DeepMind's `ConjCover` / `ConjCoverGeTwo`).

### 1.3 Open Splitting Rule and Observed Simplifications (`openprob_new.tex:72-83`)
- **Paper verbatim**:
  > computational data supports the following structural simplifications for arbitrary segments $u$ and $v$:
  > $$\mathcal{G}([u X (5i+4) X v]) = \mathcal{G}([u X 2]) \oplus \mathcal{G}([2 X v]) \oplus (i \bmod 2),$$
  > $$\mathcal{G}([10 u]) = \mathcal{G}([5 u]) \oplus 1, \quad \mathcal{G}([8 X u]) = \mathcal{G}([2 X u]), \quad \mathcal{G}([X 7 X u]) = \mathcal{G}([2 X u]) \oplus 1.$$
  > We have proved the base case $i=0$ of the central splitting rule (this is Lemma~\ref{redrule3}(3)); proving the general cases and finding a unified algebraic framework for these prefix reductions remains open.
- **Lean statements**:
  - `splitting_rule`: `∀ (i : ℕ) (u v : Board), Legal (u ++ true :: (e (5 * i + 4) ++ true :: v)) → G (...) = G (u ++ true :: e 2) ^^^ G (e 2 ++ true :: v) ^^^ (i % 2)`. Exact match for all `i ≥ 0` and all legal segments `u, v`.
  - `absorb_eight` and `absorb_seven`: exact matches for `[8 X u]` and `[X 7 X u]`.
  - `ten_five_false`: disproves the literal universally quantified `∀ u : Board, Legal u → G (e 10 ++ u) = G (e 5 ++ u) ^^^ 1` via `ceU = .X...X........X`. Note on notation: the paper deliberately omits `X` in `[10 u]` (unlike `[8 X u]` and `[X 7 X u]`), so allowing `u` to start with empty cells is the literal reading. Under the narrower reading where `u` must start with `X` (so `10` is the full leading gap), the identity *does* hold and is proved in `half_period_end` (with `n = 5`; and for empty `u`, `G([10]) = 0 = G([5]) ⊕ 1`). Both readings are settled.
  - `preperiod_partial`: proves `sg 3 (a + (b + 5) + 1) {a} = sg 3 (a + b + 1) {a} ^^^ 1` for `¬ Bad a` (`a % 10 ∉ {1, 4, 6, 9}`) and `1 ≤ b` (`b > 0`), accurately labeled partial in `RESULT.md`, `PROOF.md`, and the Lean docstring.

### 1.4 Lean Soundness Audit (No Build Run)
- **File match**: `InverseKcrossRest.lean` is byte-identical to `/Users/aadi/code/conjectures-lean/Conj/InverseKcrossRest.lean` (`sha256: 51980c078653a4bc417145d165b60b260be05954e453f90c8f664345a6c89356`), matching the `lean.log` build timestamp (`15:11:05`, `seconds 62`, `exit 0`).
- **Risky constructs**: zero occurrences of `sorry`, `admit`, `axiom` (outside `#print axioms`), `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, or `opaque`.
- **Axioms (`lean.log`)**: all seven exported theorems depend only on `[propext, Classical.choice, Quot.sound]`. The two finite tables `smallT` (11 entries) and `ceT` (61 entries) use `decide +kernel`, which evaluates in the Lean kernel with no extra axioms, and `Tr.sound` was audited line-by-line (strong induction on `bl L`, exact move generation `mem_ops'`, dead-cell splitting `spl_sound`, reversal `g_rev`).

---

## 2. Step-by-Step Mathematical Audit of `PROOF.md`

The underlying mathematics and induction structure are **completely sound** (and formally verified in `InverseKcrossRest.lean`). Every case of the seven gap laws (M2, M3, M5, B, S, N, Q), both value rows (V2, V0), and `conj:cover` was checked symbolically and against exact values. However, `PROOF.md` contains **five localized writeup defects** that should be corrected:

1. **Section 2 table, column `Q`, row `c ≡ 4 (mod 5)` (illegal reply at `d = 0`)**:
   - The table puts `R2 (ends: direct)` in row `c ≡ 0` and plain `R1` in row `c ≡ 4`.
   - For `[X n X]` with `n ≡ 0 (mod 5)`, the left end `c = 0` lies in row `c ≡ 0`, whereas the right end `d = 0` (`c = n - 1 ≡ 4 mod 5`) lies in row `c ≡ 4` (unlike `N`, where `n ≡ 1 (mod 5)` puts both `c = 0` and `d = 0` in row `c ≡ 0`). At `d = 0`, `R1` is illegal (there is no empty cell to the right of the played `X`). The `d = 0` case reduces directly (`[X(n-1)XX] = [X(n-2)]`, symmetric to `c = 0`).
2. **Section 2, item 4 ("Removing `t = 1`") omits laws `N` and `Q`**:
   - Item 4 lists the value-`B ⊕ C` cuts for `M2`, `B`, `M3`, `M5`, and `S`, but omits the cuts showing `0` is an option of `[X n]` (for `N` when `n ≡ 1 mod 10`: `[X 1] → [XX] = 0`, and for `n ≥ 11`, `c = 2` giving `[X 2 X (n-3)] = 0` by `B` and `M3`) and of `[X n X]` (for `Q` when `n ≡ 5 mod 10`: `c = 2` giving `[X 2 X (n-3) X] = 0` by `B` twice).
   - Also worth noting briefly: the trivial base cases `n = 1` (`N`), `n = 0` (`Q`), and the boundary forms of `R1`/`R2` when `c = 1, P = []` (in `M3`, `M5`) or `d = 1, R = []` (in `N`, `V2`) where the empty side drops out instead of producing a negative gap.
3. **Section 3, line 75 ("moves next to the X give 0 and 1") and omitted `2`-gap moves**:
   - For `[2 X b]`, the two moves adjacent to the `X` indeed give `0` and `1`. For `[X b]` (`b ≡ 4 mod 5`), there is only **one** cell adjacent to the `X` (`[XX(b-1)] = [b-2]`, giving `⌊b/5⌋ mod 2`); the second bit comes from playing **one cell away** (`[X 1 X (b-2)] = [X(b-2)]`).
   - Section 3 also omits mentioning the two moves inside the `2`-gap of `[2 X b]` (`[1XXb] = [b-1] ≤ 1` and `[X1Xb] = [Xb]`), the second of which evaluates to `V0(b)` at the *same* `b` when `b ≡ 4 (mod 5)` — so in the joint induction, `V0(b)` must be proved before `V2(b)` (as `InverseKcrossRest.lean` does in `rows`).
4. **Section 4, bullet 1 ("If a gap is 0, use N, M2, M3, M5 directly")**:
   - Bullet 1 assumes `a, b` are both not bad (`a, b % 5 ∈ {0, 2, 3}`), so law `N` (`b ≡ 1 mod 5`, which is bad) does not apply here; the `a = 0` or `b = 0` subcase uses `[X] = 0` and `M2, M3, M5` (reversed). (`N` is used in bullet 3.)
5. **Section 5, line 104 (table size count)**:
   - States "a table of 63 boards certifies both values", whereas `ceT` in `InverseKcrossRest.lean` contains **61** entries (`(s _)` nodes).

Everything else in `PROOF.md` checks out cleanly: all 35 cells of the Section 2 table (modulo the `Q, d = 0` placement above), all parity computations in `M2, M3, M5, B, S, N, Q`, all 10 cells of the Section 3 table (including `G([X3X]) = 2`, `G([2X3X]) = 3`, and the `c ≡ 3, d > 0` / `d = 0` split), the 5-case partition of `ℕ × ℕ` in Section 4 (including `b = 1` in bullet 4, where `[a XX] = [a-1]` still gives `⌊a/5⌋ + ⌊b/5⌋`), and Section 6 (`preperiod_partial`).

---

## 3. Independent Verification of the Counterexample

Implemented an independent Python solver from scratch directly from the game rules (no gap laws, no code from `checks/`):

1. **Sanity checks**:
   - Verified dead-cell splitting matches zero-splitting brute-force `mex` on all **2,030** legal boards of length ≤ 11.
   - Verified exact agreement on all **192** entries of Table 2 (`tab:single_piece`, $0 \le a \le 11$, $0 \le b \le 15$) of `arXiv:2604.16759v2`.
   - Verified the five small boards used in Lean: `G([X3X]) = 2`, `G([2X3X]) = 3`, `G([1X1]) = 1`, `G([1X4]) = 1`, `G([4X4]) = 1`.
2. **Claimed counterexample `u = .X...X........X` (15 cells, legal)**:
   - `G([5u]) = G('......X...X........X') = 0`
   - `G([10u]) = G('...........X...X........X') = 0`
   - Predicted by `G([10u]) = G([5u]) ⊕ 1`: `0 ⊕ 1 = 1 ≠ 0`. **Counterexample confirmed.**
3. **Claimed shortest counterexample `u = ....X........X` (14 cells, legal)**:
   - `G([5u]) = G('.........X........X') = 6`
   - `G([10u]) = G('..............X........X') = 5`
   - Predicted: `6 ⊕ 1 = 7 ≠ 5`. Exhaustive independent check over all legal `u` of length ≤ 13 found **zero** counterexamples, confirming 14 is indeed minimal.

---

## 4. Literature and Prior-Art Check (2026-12-23)

- **arXiv `2604.16759`**: v2 (16 Oct 2026) is the latest version (`v3` returns HTTP 404); arXiv API query `all:treblecross` returns only `2604.16759v2`.
- **Citing papers (OpenAlex)**: `2604.16759` (`W7155088971`) has 1 citing paper, Kai Liang's *A Finite Automaton Approach to Combinatorial Games* ([arXiv:2608.13273](https://arxiv.org/abs/2608.13273)). Inspected its TeX source (`article_en.tex:239-250`): it cites `2604.16759` only for the empty-board weak solution and explicitly remarks that its automaton algorithm fails to find an outcome DFA for all positions of Inverse Treblecross. (The two papers citing `2608.13273` — `2611.29198` on quaternary games and `2612.33204` on partizan octal games — do not concern Inverse Treblecross.) OpenAlex's only other matching entry (`W7248384888`) is Google DeepMind's Lean formalization record.
- **DeepMind `google-deepmind/formal-papers-2026`**: inspected `arxiv/2604.16759/Papers/arxiv_2604_16759/OpenProblems.lean` (last commit `74af66e0`, 2026-12-07). `ConjCover` and `ConjCoverGeTwo` are stated (with only the four finite exceptions and backward direction proved); `conj:cover` is not proved, and the general splitting rule (`i > 0`) is not proved.
- **Google Scholar / Web / CrossRef / GitHub**: searches for `"Inverse Treblecross"`, `"A Weak Solution of Inverse Treblecross"`, `"2604.16759"`, and `"conj:cover"` / `"ConjCover"` returned no proof of `conj:cover` or the general splitting rule. Checked `lefttosolve2/open-math-agents` (tree and issues) — no hits.
- **`cdev9/oeis-proof-notes`**: `https://github.com/cdev9/oeis-proof-notes` and the GitHub user `cdev9` both return HTTP 404; GitHub search for `oeis-proof-notes` returned unrelated OEIS sequence proof repos (and no OEIS sequence is linked to `conj:cover`).

No prior proof of `conj:cover` or the general splitting rule was found.

---

## 5. Verdict and Required Fixes

**VERDICT: FIX**

`InverseKcrossRest.lean`, `RESULT.md`, the counterexample, and novelty require no changes. Apply the following five small editorial fixes to `PROOF.md`:

1. **Section 2 table (`Q`, row `c ≡ 4`)**: note `(d = 0: direct)` in cell `(Q, c ≡ 4)` (and change `(Q, c ≡ 0)` from `(ends: direct)` to `(c = 0: direct)`).
2. **Section 2, item 4**: add the `t = 1` witnessing cuts for `N` (`n = 1`: `[X1] → [XX] = 0`; `n ≥ 11`: `c = 2`, by `B` and `M3`) and `Q` (`c = 2`, by `B`).
3. **Section 3**: clarify that for `[Xb]` the `0` and `1` options come from the adjacent move `[XX(b-1)]` and the distance-1 move `[X1X(b-2)]` (not two moves next to `X`), and note that the two moves in the `2`-gap of `[2Xb]` (`[1XXb]` and `[X1Xb] = [Xb]`) require proving `V0(b)` before `V2(b)` in the induction step.
4. **Section 4, bullet 1**: remove `N` from "use N, M2, M3, M5 directly" (replace with `[X] = 0` and `M2, M3, M5`).
5. **Section 5**: change "63 boards" to "61 boards" to match `ceT` in `InverseKcrossRest.lean`.
