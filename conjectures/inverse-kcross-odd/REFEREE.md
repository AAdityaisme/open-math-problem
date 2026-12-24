# Referee Report: `inverse-kcross-odd`

**VERDICT: ACCEPT**  
**PRIORITY: OPEN**

---

## 1. Source Paper Rules & Conjecture vs. Lean Statement

Source: Kai Liang and Muxi Li, *A Weak Solution of Inverse Treblecross*, [arXiv:2604.16759v2](https://arxiv.org/abs/2604.16759) (v1: 18 Apr 2026; v2: 16 Oct 2026, latest version as of 2026-12-23).

### Verbatim rules (`intro.tex:16-20`, `note.tex:3-10`, `openprob_new.tex:93-95`)
- **Play convention**: normal play (not misère).
  > "In *Inverse Treblecross*, completing a line of three is prohibited: a move is legal only if it does not create three consecutive X's. Under the normal play convention a player loses when they face a position with no legal move."
  > "We assume the reader is familiar with the basics of impartial combinatorial game theory under normal play: the Sprague--Grundy (SG) function, its value of a disjunctive sum as the nim-sum ($\oplus$, the bitwise XOR) of the values of the summands... A game position with no legal move is *terminal* and has value $0$. A board is a $1\times n$ strip of cells."
  > "A natural extension is Inverse $k$-cross, where placing a piece is prohibited if it completes a run of $k$ pieces."
- **Meaning of $\mathcal{G}$**: Sprague–Grundy value ($\mathbb{N}$), with $\oplus$ bitwise XOR (nim-sum).

### Verbatim conjecture (`openprob_new.tex:150-158`, Section 5.3, `\label{conj:k_odd}`)
> **Conjecture (`conj:k_odd`).** For Inverse $k$-cross with $k=2m+1$ ($m\ge 1$), the SG value of the empty board $[a]$ satisfies $\mathcal{G}([a])\le 1$. Furthermore,
> $$\mathcal{G}([2+3m+a]) = \mathcal{G}([a]) \oplus (m \bmod 2), \qquad \mathcal{G}([2+5m-a]) = \mathcal{G}([a]) \oplus (m \bmod 2).$$
>
> "Our main theorem establishes this conjecture for $m=1$ ($k=3$). If proven globally, the recurrence determines the SG values of the empty board for all odd $k>2$, since the base cases $a<k$ are given by parity ($\mathcal{G}([a])=a\bmod 2$)."

### Faithfulness of `InverseKcrossOdd.lean`
- **Game definition matches literally**:
  - Board of length `a`: cells `range a`, occupied set `S : Finset ℕ`, empty board `∅`.
  - `NoRun k S := ∀ t, ∃ i < k, t + i ∉ S`. For `S ⊆ range a` and `k ≥ 1`, any window `[t, t+k)` extending past `a` automatically contains `t + (k - 1) ≥ a ∉ S`, so `NoRun k S` holds iff `S` contains no `k` consecutive cells of `[0, a)`.
  - `moves k a S := (range a).filter fun c => c ∉ S ∧ NoRun k (insert c S)` preserves `S ⊆ range a` from `∅` and matches legal moves literally.
  - `mex A := sInf {n | n ∉ A}` and `sg k a S := mex ((moves k a S).attach.image fun c => sg k a (insert c.1 S))` (terminating on `(range a \ S).card`) define the exact normal-play Sprague–Grundy value (`sg_terminal` gives `0` when no moves exist).
- **Statement fidelity**:
  - `inverse_kcross_odd (m : ℕ) (_hm : 1 ≤ m)` states all three clauses of `conj:k_odd` for every `m ≥ 1` and every `a : ℕ`, using `^^^` (`Nat.xor`) for $\oplus$ and the necessary natural-number domain guard `a ≤ 2 + 5 * m` on `2 + 5 * m - a`. No extra hypotheses.
  - `sg_empty (m a : ℕ)` proves the stronger closed form `sg (2 * m + 1) a ∅ = (a + dead m a) % 2` for all `m, a : ℕ` (equivalent to `(a - dead m a) % 2` since `dead m a ≤ a` and `a + d ≡ a - d (mod 2)`).

---

## 2. Comparison with DeepMind's `google-deepmind/formal-papers-2026`

Checked `arxiv/2604.16759/Papers/arxiv_2604_16759/{Defs.lean,OpenProblems.lean}` and `README.md` directly.

| Aspect | DeepMind (`Defs.lean` / `OpenProblems.lean`) | Ours (`InverseKcrossOdd.lean`) | Match? |
|---|---|---|---|
| Board carrier | `Board := List Bool`, `emptyBoard a := List.replicate a false` | `(a : ℕ)` and `S : Finset ℕ`, empty `∅` | Equivalent via `c ∈ S ↔ w[c]? = some true` |
| Forbidden run | `HasKInARow k w := ∃ i, i + k ≤ w.length ∧ ∀ j < k, w[i+j]? = some true` | `NoRun k S := ∀ t, ∃ i < k, t + i ∉ S` | Exact equivalence `NoRun k S ↔ ¬ HasKInARow k w` for all `k : ℕ` when `S ⊆ range w.length` (even at `k = 0`, both are `False`) |
| Legal move | `LegalKMove k w := { i : Fin w.length // w[i] = false ∧ ¬ HasKInARow k (w.set i true) }` | `moves k a S := (range a).filter (c ∉ S ∧ NoRun k (insert c S))` | Exact 1-to-1 bijection preserving board correspondence |
| SG value | `kCrossSgValue k w : ℕ`, cast to `Ordinal.{0}` equals `(inverseKCrossGame k w).grundy` (short impartial `PGame`) | `sg k a S` via `mex` (`sInf`) on finite image of options | Exact mathematical equality `sg k a ∅ = kCrossSgValue k (emptyBoard a)` by well-founded induction on empty cells |
| Conjecture | `ConjKOdd m`: `1 ≤ m → (∀ a, ... ≤ 1) ∧ (∀ a, ... (2+3*m+a) = ... ^^^ (m%2)) ∧ (∀ a ≤ 2+5*m, ... (2+5*m-a) = ... ^^^ (m%2))` | `inverse_kcross_odd`: identical three clauses, identical `1 ≤ m` and `a ≤ 2 + 5 * m` bounds | **Exact agreement** |

**Status in DeepMind's repo**: DeepMind proves only `conjKOdd_one : ConjKOdd 1` ($m = 1$) and `kCrossSgValue_emptyBoard_lt` ($a < k$).  
**Minor non-blocking note**: `InverseKcrossOdd.lean` is standalone and does not import DeepMind's module or formalize the bridge lemma `sg k a ∅ = kCrossSgValue k (emptyBoard a)`. No semantic mismatch exists.

---

## 3. Lean Soundness Audit

- **SHA-256**: `InverseKcrossOdd.lean` matches `lean.log` (`e8e98c620b51a62de59d8bcb4f6bc5232d9ddb0fa0ae2be2eb7c12901c20d5e4`).
- **Forbidden / risky constructs**: zero occurrences of `sorry`, `admit`, `axiom` (outside `#print axioms`), `native_decide`, `decide`, `unsafe`, `implemented_by`, `extern`, `partial`, or `opaque`.
- **Axioms (`lean.log`)**: both `InverseKcrossOdd.inverse_kcross_odd` and `InverseKcrossOdd.sg_empty` depend only on `[propext, Classical.choice, Quot.sound]`.
- **Termination**: `sg` terminates structurally by `(range a \ S).card` with a complete proof.

---

## 4. Mathematical Audit of `PROOF.md`

Every step and edge case was checked by hand:

1. **Corollary from Theorem**: $d(a+P) = d(a)+2$ with $P = 3m+2 \equiv m \pmod 2$ immediately gives $\mathcal{G}([2+3m+a]) = \mathcal{G}([a]) \oplus (m \bmod 2)$. On $[0, 5m+2]$, $d$ takes values $0, 1, 2$ on $[0, 2m], [2m+1, 3m+1], [3m+2, 5m+2]$; $a \mapsto 5m+2-a$ swaps the first and third intervals and fixes the middle, so $d(a) + d(5m+2-a) = 2$ and $\mathcal{G}([2+5m-a]) = \mathcal{G}([a]) \oplus (m \bmod 2)$. Exact.
2. **Zone placement & wall boundaries**:
   - $a \le 2m$: 0 zones, no window of $2m+1$ fits, 0 empty cells $= d(a)$.
   - $r \le 2m, q \ge 1$: $q$ zones starting at $s = \max(r, m) + 1 \in [m+1, 2m+1]$. Cells after last zone: $r + 2m + 2 - s$, which equals $r+m+1 \in [m+1, 2m+1]$ if $r \le m$ and $2m+1$ if $m < r \le 2m$. Exact.
   - $r \ge 2m+1$: $q+1$ zones starting at $s = 0$ (0 cells before first zone). Cells after last zone: $r - m \in [m+1, 2m+1]$. Exact.
3. **Step 1 (forced empty count at terminal full-zone states)**:
   - Inter-zone gap ($2m+2$ cells between $[u, u+m-1]$ and $[u+3m+2, u+4m+1]$): windows $[u, u+2m]$ and $[u+2m+1, u+4m+1]$ force empty cells in disjoint intervals $[u+m, u+2m]$ and $[u+2m+1, u+3m+1]$ ($\ge 2$); three empty cells $e < f < g$ would force $f$'s dead window strictly between $e$ and $g$, requiring $g - e \ge 2m+2 > 2m+1$ ($\le 2$). Exact.
   - Zone-to-wall gap ($b \in [m+1, 2m+1]$ cells): the $2m+1$ cells of zone plus adjacent $m+1$ cells force $\ge 1$ empty cell; if two empty cells existed, the dead window of the one nearer the wall stays inside the strip and avoids the inner empty cell, requiring $b \ge 2m+2$, contradiction. (Minor stylistic remark: `PROOF.md` also mentions the window of the inner empty cell, which is redundant but harmlessly true.)
   - Total empty cells: $0$, $1 + 2(q-1) + 1 = 2q$, and $0 + 2q + 1 = 2q+1$, matching $d(a)$ in every case.
4. **Step 2 (balance-preserving strategy & legality, including edge cases)**:
   - Disjointness: right $O$ of zone $j$ is $[u_j+m, u_j+2m]$; left $O$ of zone $j+1$ is $[u_j+2m+1, u_j+3m+1]$ — strictly disjoint.
   - Legality when $x \in Z$ is empty and $\#X \text{ in } O \le \#X \text{ in } Z + 1 \le m$: a blocking window $W$ of $2m+1$ cells inside $[0, a-1]$ containing $x$ cannot stick out of $Z \cup O$ on any side where $Z \cup O$ does not already touch the wall (doing so would cover all $m+1$ occupied cells of $O$ on that side, contradicting $\#X \text{ in } O \le m$), and cannot stick out past a wall (e.g., left of $u=0$ in Case 3) because $W \subseteq [0, a-1]$. Thus $W \subseteq Z \cup O$ requires $2m$ occupied cells in $Z \cup O$, contradicting $(m-1) + m = 2m - 1$. Completely airtight, including at $s = 0$ and at the right wall.
   - Opponent moving in $Z$, in $O$ of a full zone, or outside all $Z \cup O$ all preserve the invariant; moving first from a balanced state also works cleanly.
5. **Step 3 (Grundy value induction)**:
   - Sound strong induction on $a - |S|$ showing $\mathcal{G}(S) = (a - d(a) - |S|) \bmod 2$ for every balanced legal position $S$ (and $|S| \le a - d(a)$ holds since $S$ can be extended to a terminal full-zone position of size $a - d(a)$).
   - Verified spot-checks against Table `tab:k_cross` of `openprob_new.tex` ($k = 3, 5, 7$).

---

## 5. Novelty & Priority Check (2026-12-23)

- **arXiv `2604.16759`**: v2 (16 Oct 2026) is the latest version; `conj:k_odd` remains open there.
- **Citing papers**: OpenAlex lists 1 citing work, Kai Liang's *A Finite Automaton Approach to Combinatorial Games* ([arXiv:2608.13273v2](https://arxiv.org/abs/2608.13273)). Its TeX source (`article_en.tex:239-240`) cites `2604.16759` only for the $k=3$ result and contains nothing on general odd $k$.
- **DeepMind `google-deepmind/formal-papers-2026`**: `arxiv/2604.16759` states `ConjKOdd` and proves only $m = 1$ and $a < k$.
- **Other venues**: Checked `the-omega-institute/trureturing`, `lefttosolve2/open-math-agents`, Left to Solve API, `google-deepmind/formal-conjectures`, GitHub search, Zenodo API, arXiv API, and web searches for Inverse Treblecross / Inverse $k$-cross / avoidance $k$-in-a-row on strips — no prior proof of `conj:k_odd` found.

---

## 6. Substance Assessment

**Real content.** Although the finished proof is short (~1 page) and elementary, it resolves an explicit published open conjecture for all odd $k = 2m+1 \ge 3$ and simultaneously replaces the source paper's lengthy $k=3$ sign-table/regular-state case analysis with a clean conceptual invariant (forcing the exact terminal dead-cell count $d(a)$ via spaced $m$-cell zones and local balance $\#X \text{ in } O \le \#X \text{ in } Z$). Scope is appropriately honest: empty strips for odd $k$ only (no claim on even $k$, partially filled boards, or circular boards).
