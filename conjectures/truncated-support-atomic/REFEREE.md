# Referee Report: `truncated-support-atomic`

**Date:** 2026-12-23  
**Reviewed files:** `RESULT.md`, `PROOF.md`, `TruncatedSupportAtomic.lean`, `lean.log`  
**Source:** Ankita Dargad, Urban Larsson, *Partizan Subtraction with Full and Truncated Support*, arXiv:2607.27989v1 (`main.tex`, Section *Open Problems*, Conjecture `con: AW of TS for all k<b-a`).

---

## Summary

The claimed mathematical result is **correct**: the printed conjecture in arXiv:2607.27989v1 is false, the unique smallest counterexample is $\mathrm{TS}_1(6; 1, 3) = \downarrow$ (atomic weight $-1$ vs. conjectured $0$), and for all $1 \le a < b$, $1 \le \tau < b - a$, and $n \ge R_{\widehat\beta}$ the true atomic weight is $-\lfloor(n - R_{\widehat\beta})/a\rfloor$ unless $a = 1$ and $(b - 1 - \tau) \mid (b - 1)$, in which case it is $-\lfloor(n - R_{\widehat\beta})/a\rfloor - 1$.

The Lean 4 formalization (`TruncatedSupportAtomic.lean`) is **sound, faithful to the paper, and complete** (SHA-256 matches `lean.log`, zero `sorry`/`admit`/`native_decide`/custom axioms). However, `PROOF.md` contains a **mathematical error in its Section 1 justification** of $G(6) = \downarrow$ (reversing the direction of Right domination and omitting reversibility) plus a minor notation typo in Section 5. Because `PROOF.md` is part of the deliverable, I recommend **FIX** (prose-only edits to `PROOF.md`; no Lean changes needed).

---

## 1. Fidelity of the Lean Model and Theorems

Checked directly against `main.tex` of arXiv:2607.27989v1:

- **Game model & normal play:** `PG` models finite partizan game trees (`Fin m → PG`, `Fin n → PG`); `wins` and `outcome` implement normal-play outcome classes; `add`, `neg`, `zero`, `star`, `up`, `down`, and `mulUp` match Section 7 (*Basic CGT*) verbatim.
- **Birthday & far-star equivalence:** `main.tex` (Section 7.3) defines birthday as literal game-tree height and $G \sim_{\star} H$ as $o(G + X + \star) = o(H + X + \star)$ for every short game $X$, where $\star$ is a nimber of birthday larger than that of the games added to it. Lean's `birthday` (`birthday_star` gives `birthday (star n) = n`) and `FarEq` (`∀ X N, birthday (add G X) < birthday (star N) → birthday (add H X) < birthday (star N) → outcome (add (add G X) (star N)) = outcome (add (add H X) (star N))`) match this literally. Because `far` proves all nimbers above `birthday Y` induce identical outcomes on `Y`, universal quantification over valid `N` is non-vacuous and equivalent to the paper's convention.
- **Atomic weight:** `HasAtomicWeight G w := FarEq G (mulUp w)` restricts `w : ℤ`, whereas the paper allows game weights in general. As noted in `RESULT.md`, this is faithful to the conjecture (which asserts an integer weight), and for `not_conjecture` only `¬ FarEq (ts 1 3 1 6) zero` is required.
- **Truncated Support rules & threshold:** `main.tex` (Section 5, Def. *Truncated Support*) defines $\mathrm{TS}_\tau(n; a, b)$ for positive integers $a < b$, $1 \le \tau < b$, with $S_L = [a]$ and $S_R = \{\tau+1, \dots, b\}$. Lean's `ts a b t n` (characterized by `isL_ts` and `isR_ts`) matches this exactly. `R a b t := (b - a) / (b - a - t) * (a + t + 1)` matches $R_{\widehat\beta} = \lfloor(b-a)/(b-a-\tau)\rfloor(a+\tau+1)$.
- **Printed conjecture & correction:** `AtomicWeightConjecture` matches `con: AW of TS for all k<b-a` verbatim (with the definition's `1 ≤ a`, `a < b`, `1 ≤ t`, `t < b - a`, `R a b t ≤ n`). The corrected theorems (`formula_iff`, `conjecture_of_two_le`, `atomicWeight_ts`, `atomicWeight_ts_exceptional`, `counterexample`, `not_conjecture`, `atomicWeight_unique`) match the claimed correction.
- **Build & axiom audit:** SHA-256 of `TruncatedSupportAtomic.lean` is `051789fd68d5cc68c53e73b1886724f6e9040442cbfa4b489cfa08905d8f911a`, matching `lean.log` (exit 0). No `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe` appears in the file; `lean.log` reports only `[propext, Classical.choice, Quot.sound]`.

---

## 2. Independent Verification of the Counterexample

For $a = 1, b = 3, \tau = 1$ ($S_L = \{1\}$, $S_R = \{2, 3\}$):
- Parameters satisfy $1 \le a < b$ and $1 \le \tau = (b-a)/2 < b-a$. Here $c = 1$, $\widehat\beta = \lfloor 2/1 \rfloor = 2$, $R_{\widehat\beta} = 2(1+1+1) = 6$, so the conjecture predicts $\mathrm{aw}(G(6)) = 0$.
- Hand calculation:
  - $G(0) = 0$, $G(1) = 1$, $G(2) = \{1 \mid 0\}$ ($\mathcal{N}$-position).
  - $G(3) = \{G(2) \mid 1, 0\} = \{\{1 \mid 0\} \mid 0\} < 0$ ($\mathcal{R}$-position: Right moves to $0$; if Left moves to $\{1 \mid 0\}$, Right replies to $0$).
  - $G(4) = \{G(3) \mid G(2), 1\} = 0$ ($\mathcal{P}$-position: Left's move $G(3) < 0$ loses; Right's moves $G(2), 1$ allow Left to reach $1 > 0$).
  - $G(5) = \{0 \mid G(3), G(2)\} = *$ (check $G(5) + * \in \mathcal{P}$: on $G(3) + *$ Left moves to $\{1 \mid 0\} + *$ and wins against both $0 + *$ and $\{1 \mid 0\}$).
  - $G(6) = \{* \mid 0, G(3)\} = \downarrow$: directly verifying $G(6) + \uparrow = 0$, Left's moves to $* + \uparrow$ and $G(6)$ are answered by $\uparrow \to *$ and $G(6) \to G(4) = 0$, while Right's moves to $G(6) + *$, $0 + \uparrow$, and $G(3) + \uparrow$ are answered by $G(6) \to *$, winning immediately, and $G(3) \to G(2) = \{1 \mid 0\}$ (leaving $\{1 \mid 0\} + \uparrow > 0$).
- Independent Python check on raw (uncanonicalized) game trees using direct Conway $\le$ confirms $G(6) = \downarrow$, literal birthday $6$, and with $X = 0, N = 8 > 6$: $o(G(6) + *8) = \mathcal{R} \ne \mathcal{N} = o(0 + *8)$, while $o(\downarrow + *8) = \mathcal{R}$.
- **Minimality:** For any exceptional triple ($a = 1$, $c \mid \tau$, $c, \tau \ge 1$), $R = (\tau/c + 1)(\tau + 2) \ge 2 \cdot 3 = 6$ with equality uniquely at $(a, b, \tau) = (1, 3, 1)$. Exhaustive independent Python check over all $1 \le a < b$, $1 \le \tau < b-a$, $R \le n \le 6$ confirms $(1, 3, 1, 6)$ is the unique counterexample with $n \le 6$.

### Issue found in `PROOF.md` (Section 1)

`PROOF.md` states:
> `G(6) has Left option G(5) = * and Right options G(4) = 0 and G(3) = {G(2) | 0}, which 0 dominates. So G(6) = {* | 0} = ↓, with atomic weight −1.`

This reverses Right domination: since $G(3) < 0 = G(4)$, **$G(3)$ dominates $0$ for Right** (smaller options are better for Right), not the other way around. The reduction to $\{* \mid 0\}$ happens because $G(3) = \{G(2) \mid 0\}$ is **reversible** for Right through $G(2) = \{1 \mid 0\} \ge G(6)$ (since $G(2) + \uparrow > 0$), replacing $G(3)$ by $G(2)^R = \{0\}$. (The Lean proof does not use this canonical-form argument and is unaffected.)

---

## 3. Step-by-Step Verification of the Corrected Theorem's Proof

Every step in `TruncatedSupportAtomic.lean` and `PROOF.md` (Sections 2–6) was checked by hand, and an independent Python minimax check across 17 parameter triples (including $a=1$ exceptional, $a=1$ non-exceptional in the conjecture range such as $(1,6,3)$, and $a \ge 2$ with $c \mid (b-a)$ and $c \nmid (b-a)$) produced 0 failures:

- **Blocks (`Blk`, `out`):** With $c = b-a-\tau \ge 1$, $A = a+\tau+1$, $B = b+1 = A+c$, $X = qA$, $Y = qc$ ($0 \le q \le \lfloor\tau/c\rfloor = \widehat\beta - 1$), the outcome table holds by strong induction on $n$. In the last block ($Y + c > \tau$), the $\mathcal{L}$-segment is empty iff $Y = \tau \iff c \mid \tau \iff c \mid (b-a)$. Notably, when $\tau < (b-a)/2$, $1 < (b-a)/c < 2$ so $c \nmid (b-a)$, explaining why the paper's Theorem `thm: AW of TS` had no $a = 1$ exception.
- **Base heap $R - 1$ (`posL`, `posE`, `emptyR`, `emptyA`, `emptyB`, `emptyC`):**
  - `posL`: $\mathcal{L}$-heaps absorb every $*j$ ($j \ge 0$), using that any previous block has $Y' = Y - c < \tau$ so its top $\mathcal{L}$-heap $X' + \tau$ exists.
  - `posE`: When $Y < \tau$, $G(X+a+\tau) + *j \ge 0$ for all $j \ge 1$; Right moves into the previous block's $\mathcal{R}$-segment land $\le X + a - 1 = X' + 2a + \tau$, within $a$ of $X' + a + \tau$.
  - `emptyA`/`emptyB`/`emptyC`: When $Y = \tau$ and $a \ge 2$, `emptyR` covers heap moves landing $\le X + Y$. `emptyB` ($G(X+\tau+2) + *j \ge 0$ for $j \ge 1$) crucially uses $\tau \ge 1$ so that every Right heap move from $X+\tau+2$ lands $\le X + 1 \le X + \tau = X + Y$. `emptyC` then yields $G(X+a+\tau) + *j \ge 0$ for $j \ge 2$.
  - When $Y = \tau$ and $a = 1$, $R - 1 = X + \tau + 1$ satisfies both $G(R-1) + *1 \ge 0$ (`emptyA`) and $G(R-1) + *1 \le 0$ (Left's moves go to $G(X+\tau)+*1 = *$ and the $\mathcal{N}$-position $G(X+\tau+1)$), so $G(R-1) = *$ exactly; hence $G(R-1) + *N \not\ge 0$ for $N \ge 2$, while $G(R-1) + \uparrow + *N \ge 0$ for $N \ge 2$.
- **Lower bound (`lower`):** Strong induction on $n$ across blocks with parameter $e \in \{0, 1\}$. The nimber move $*N \to *i$ ($i < N$) is cleanly dominated by $\uparrow \to *1$ because $i \oplus (1 \oplus N) \ne 1 \implies \uparrow + *(i \oplus (1 \oplus N)) \ge 0$. When Right jumps from block $q$ into the previous block's $\mathcal{R}$-segment, Left's reply of $a$ combines with Right's move $\ge \tau + 1$ to drop at least $a + \tau + 1 = A = X - X'$, preserving the $\uparrow$-budget while resetting $e$ to $0$ (since $Y' < \tau$).
- **Upper bound (`upper2`, `upper`, `upper_down`):** The two-tier structure is sound: `upper2` holds for *all* nimbers $*i$ when two tempi ahead; `upper` drops into `upper2` whenever Left plays on $*N \to *i'$, and at $k = 0$ handles the exceptional boundary $m = X + 1 + \tau$ using $G(R-1) = *$. `upper_down` handles $w = 0, e = 0$ cleanly. (Minor typo in `PROOF.md` Section 5, line 57: `G(*)` should be `G(R−1)` or `*`.)
- **Far-star equivalence (`far`, `combine`, `transfer`, `farEq_of_bounds`, `atomicWeight_unique`):** Proved completely from scratch in Lean without assuming *Lessons in Play* Theorem 9.30; every induction and XOR inequality (`xor_le_add`, `le_xor_add`, `Pos.sum`) checks out.

---

## 4. Prior Work Check

- **arXiv:** `2607.27989v2` returns HTTP 404 (only v1, 2026-07-30). arXiv API queries for `au:Dargad` and `au:Larsson AND cat:math.CO` show `2607.27989v1` is the latest preprint by either author; no follow-up or erratum found.
- **DataCite (`api.datacite.org`):** Querying by title (`Partizan Subtraction with Full and Truncated Support`), ID (`2607.27989`), and authors (`Dargad Larsson`) returns only the arXiv v1 DOI `10.48550/arxiv.2607.27989` with `citationCount: 0` and `versionCount: 0` (plus their earlier unrelated papers *Temperatures of Robin Hood* and *Ferry Cover with Connectivity Constraints*).
- **OpenAlex (`api.openalex.org`):** Returned `daily_budget` rate-limit exhaustion on the shared network IP (`$0.0002` remaining), so citing papers could not be queried via OpenAlex today (same limitation noted in `RESULT.md`).
- **Crossref & Web / Google Scholar search:** No citing papers, follow-ups, or corrections to `2607.27989` found.
- **Local peer lists & repos:**
  - `/Users/aadi/code/conjectures-scratch/lean4human-repos.tsv`: no match (only an unrelated Larsson–Manabe paper).
  - `/Users/aadi/code/conjectures-scratch/peers-shared/` (all 69 repos, including `FlareZ123_sniper` and `ArtificialZeng_AI-Has-Taste`): no match for `2607.27989`, Dargad, or Truncated Support (the subtraction-game entries in `sniper` and `AI-Has-Taste` are impartial 3-move/periodicity problems; DeepMind's `2606.29015` is an unrelated escalation game).

---

## Verdict and Rating

**Verdict:** **FIX**
1. **`PROOF.md`, Section 1 (line 13):** Fix the reversed domination claim (`Right options G(4) = 0 and G(3) = {G(2) | 0}, which 0 dominates`). State accurately that $G(3) < 0$ dominates $0$ for Right and then reverses through $G(2) = \{1 \mid 0\} \ge G(6)$ to $G(2)^R = \{0\}$ (or give the direct verification $G(6) + \uparrow = 0$).
2. **`PROOF.md`, Section 5 (line 57):** Fix the typo `G(*) + ☆` to `G(R−1) + ☆` (or `* + ☆`).

*(No changes needed in `TruncatedSupportAtomic.lean` or `RESULT.md`.)*

**Rating:** **substantive** (the one-heap disproof alone is light, but the corrected theorem resolves the entire open range $(b-a)/2 \le \tau < b - a$ across arbitrarily many blocks, identifies and proves the exact divisibility criterion for the $-1$ shift, handles the empty-$\mathcal{L}$-segment bifurcation between $a = 1$ and $a \ge 2$, and proves the far-star atomic-weight criterion from first principles in Lean 4).
