no error found

# Adversarial Referee Report: Nathanson's Partition Problem, Order 3

Reviewed document: [RESULT.md](file:///Users/aadi/.t3/projects/open-math-problem/conjectures/nathanson-partition-order-3/RESULT.md) (minimal direction: Sections 1–2, 3.1, 3.3–3.6).

## Summary

Line-by-line verification of Sections 1–2, 3.1, and 3.3–3.6 and two independent C++ verification runs found **no mathematical errors or gaps** in the claimed theorem or its minimal-direction proof. Every carry lemma (`F1`–`F4`, Lemma T, Lemma O), relational classification (Lemma R, Lemma W), uniqueness/forcing construction (Propositions C, D1–D4, E), and case assembly (Section 3.6) holds under the stated hypotheses, including position-0 boundary cases, $a = 1$, $a = 2$, multi-digit $a \in A$, and the requirement that all three classes be infinite. Two minor exposition/phrasing notes are recorded below; neither invalidates the theorem or Section 3.

## Findings

### 1. Ambiguous phrasing in Consequence 3
- **Section:** Section 2, Consequence 3 ([RESULT.md](file:///Users/aadi/.t3/projects/open-math-problem/conjectures/nathanson-partition-order-3/RESULT.md#L36))
- **Severity:** minor
- **Exact sentence at fault:** `"New minimal examples: any colouring that starts with x and is a concatenation of blocks \"x y\" and \"z z\", both used infinitely often (the only relation is y ◁ x and it has no witness)."`
- **Why:** If read as prepending `x` before a concatenation of `"x y"` and `"z z"`, this would allow `x (x y) (z z) (x y) (z z)…` (`0|0122`), where $0, 1 \in W_x$ creates witness $p = 0$ for $y \triangleleft x$ and $a = 2$ is removable (confirmed computationally: $E_2 \subseteq [0, 8]$). Similarly, a concatenation starting with `"z z"` followed periodically by `"x y"` (`|2201`) has $x \triangleleft z$ with witness $p = 0$. The intended meaning—a concatenation of `"x y"` and `"z z"` (both used infinitely often) whose first position is `x` (i.e., starting with block `"x y"`), matching the immediately following `"The simplest is period x y z z"`—is minimal as claimed (`|0122` verified minimal). Writing `"starts with block \"x y\""` removes the ambiguity.

### 2. Implicit $\mu \ge 1$ shorthand in Proposition D3, case 5
- **Section:** Section 3.4, Proposition D3, case 5 ([RESULT.md](file:///Users/aadi/.t3/projects/open-math-problem/conjectures/nathanson-partition-order-3/RESULT.md#L167))
- **Severity:** minor
- **Exact sentence at fault:** `"5. {y, y, y}: by (S3) and (O3) the digit μ of n needs μ − 1 ∈ W_y, but μ < b_y = min W_y."`
- **Why:** When $0 \in W_x$, $\mu = \min W_x = 0$, so $\mu - 1 \notin \mathbb{N}$. Lemma (O3) concludes both $b \ge 1$ and $b - 1 \in W_c$, so $\mu = 0$ is already excluded by (O3)'s $\mu \ge 1$ conclusion before forming $\mu - 1$. The proof step is valid, though writing `"needs μ ≥ 1 and μ − 1 ∈ W_y, contradicting μ < b_y = min W_y"` avoids referring to $\mu - 1$ when $\mu = 0$.

## Detailed Proof Audit

1. **Digits and carries (Section 3.1: Fact 0, F1–F4, Lemma T, Lemma O):**
   - Re-derived `c_0 = 0`, `c_{b+1} = ⌊(d_b + c_b)/2⌋`, and `n_b ≡ d_b + c_b (mod 2)` (`F1`–`F4`). Fact 0 holds for all $n \ge 3$ (noting $2^b = 2^{b-1} + 2^{b-1}$ uses that every $b-1 \in \mathbb{N}$ lies in some class).
   - Checked position-0 and index-underflow safety in `(T1)` ($c_0 = 0 \implies b \ge 1$), `(T3)` ($c_{q^*} = 1 \implies q^* \ge 1$, handling empty runs $q^* = b$ and runs reaching $q^* = 0$), `(O1)` ($c_0 = 0 \implies b \ge 1$), `(O2)` (explicit $b \ge 1$), and `(O3)` ($c_m = 2 \implies m \ge 1$ and $c_{m-1} \ge 1 \implies m - 1 \ge 1$, so $m - 2 \ge 0$). Neither Lemma T nor Lemma O assumes classes are infinite.

2. **Relational classification and Lemma W (Sections 3.1, 3.4):**
   - Lemma R uses $W_c \neq \emptyset$ (guaranteed by infiniteness of all three classes) to rule out two right-hand targets for one $Y$ and 2-cycles, making empty / single relation / fork / chain exhaustive.
   - Lemma W (`S1`–`S4`) holds directly from the no-witness definition; in particular `(S4)` forces `supp(a) = {0}` (`a = 1`, `0 ∈ W_x`, `1 ∈ W_z`) when $a \in A_x$ has no digit $p$ with $p+1 \in W_y$.

3. **Nine-type exclusion and infinitude of $E_a$ (Sections 3.3–3.5):**
   - **Proposition C:** $R$ is finite, $R \cap W_i = \emptyset$, and $b_1 \in R \cap W_j$, $b_2 \in R \cap W_k$ ensure both intersections are nonempty; infiniteness of $W_j, W_k$ gives infinitely many distinct $n = a + u + v$ (disjoint supports). Multi-digit $a$ and $b_r = 0$ work across all 9 non-canonical types; in `{i,i,k}/{i,k,k}` ($b_1 \ge 1$), $b_1 - 1 \notin W_i$ and $\chi(b_1-1) \neq j$ force $b_1 - 1 \in W_k$; in `{j,j,j}`, $b_3 - 1 \in W_k$ is in $R$ (contradicting $n_{b_3-1}=0$), forcing $b_3 - 1 \in W_i$ and $b_3 - 1 \ge 1$ from $c_{b_3-1} = 2$.
   - **Proposition D1:** $R \cap W_x = \emptyset$, $p+1 \in R \cap W_y$, $b_e, b_p \in R \cap W_z$. Both $p = 0$ and multi-digit $a$ ($b_0 \le p$) work: `{x,x,z}/{x,z,z}` forces $c_p = 1 \implies p \ge 1$, and `{z,z,z}` applies `(O2)` at $p + 1 \ge 1$.
   - **Proposition D2:** Uses infinite $W_z$ ($r \ge 2$ in $W_z$) and $n = 1 + 2 + 2^r$. Both $d_0 = 3$ and $d_0 = 1$ ($f, e_3 \neq 0 \implies s < r$) exclude representations without $1$.
   - **Proposition D3:** $R \cap W_z = \emptyset$, $b_y - 1 \in R \cap W_x$, $b_y \in R \cap W_y$. Handles $b_y = 1$ ($0 \in W_x$, immediate $c_0 = 1$ in `{x,x,z}/{x,z,z}`), $b_e = 0$, and multi-digit $a$ with $1 \in \text{supp}(a)$ and $0 \in W_x$ (any digit $b \ge 2$ fails `{x,x,x}` via $b - 1 \in W_x \implies b \in W_y$).
   - **Proposition D4:** Uses infinite $W_z$ and infinite $\mathbb{N} \setminus W_z = W_x \cup W_y$ for infinitely many $r \ge 2$ with $r \in W_z, r-1 \notin W_z$. Covers $f_i = 0$ (not all zero) when $d_0 = 3$, and $g \neq 0 \implies g + e_3 \ge 2 \cdot 2^r$ (if $s \ge r$) and $f = 0 \implies g + e_3 = 2^r$ (impossible carry $c_r = 1$ out of $r - 1 \notin W_z$ for two summands) when $d_0 = 1$.
   - **Proposition E:** $R = \{b_0-2, b_0-1, b_0+1, b_0+2\} \cap \mathbb{N}$ always contains both non-$\chi(b_0)$ residues mod 3 (including $\{1, 2\}$ when $b_0 = 0$), and infiniteness of the classes yields infinitely many $n$.

4. **Exhaustiveness of Assembly (Section 3.6):**
   - Covers every no-witness partition with three infinite classes and every $a \in A$: `Fork` proved impossible ($0 \in W_x \implies 1 \notin W_x \implies 2 \in W_x \implies 3 \in W_y \cap W_z$, contradiction); `Chain` proved by induction to be residue classes mod 3 (Prop E); `No relation` (Prop C); `One relation y ◁ x` split across $A_y$ (Prop C), $A_x$ (Prop D1 or, by S4, $a = 1$ via Prop D2), and $A_z$ (Prop D3 or $a = 2, 0 \in W_x$ via Prop D4).

## Independent Computational Checks

All scripts were written independently without reading `checks/` and run in `/Users/aadi/code/conjectures-scratch/nathanson-referee/` under 2 GB RSS:

1. **Exhaustive & stressed brute-force convolution scan** ([stress_edge.cpp](file:///Users/aadi/code/conjectures-scratch/nathanson-referee/stress_edge.cpp)):
   - Exact NTT modulo $M_1 = 469762049$ ($7 \cdot 2^{26} + 1$) verified against naive $O(|A|^3)$ enumeration at $N = 256$ (`SELF_TEST_OK`) and cross-checked with a 60-bit bit-by-bit DP (`exact_dp`) on every $E_a$ hit.
   - Evaluated $A \cap [1, 2^{18}]$ and $E_a$ for all $a \in A$ with $a < 256$, comparing growth between $2^{15}$ and $2^{18}$ and escalating any flat minimal cases up to $N = 2^{22}$ / $2^{24}$ to handle exponentially sparse $E_a$.
   - **Coverage (11,297 colourings):** all 7,704 canonical eventually periodic colourings with preperiod $0 \le L_0 \le 4$, period $3 \le M \le 7$, $L_0 + M \le 9$; all 107 additional single-relation no-witness colourings with $L_0 + M \in \{10, 11\}$ (261 total across all $L_0 \le 4, M \le 7$); all 1,370 additional monochrome-preperiod colourings with $L_0 \ge 1, L_0 + M \in \{10, 11\}$ (3,315 total); 2,108 random samples with $L_0 \in \{1..4\}, M \in \{3..7\}$; and 10 explicit edge/example colourings (`|0122`, `0|0122`, `022|0122`, `|2201`, `|0201`, `02|012`, `202|012`, `22|012`, `0|1222220`, `0000|1111120`).
   - **Result:** `minimal=6556, non_minimal=4741, escalated=409, max_L=22, disagree=0` (416s). Every minimal colouring grew by $2^{22}$ and every non-minimal witness $p$ satisfied $E_{2^{p+1}} \subseteq [0, 2^{p+3}]$.

2. **Direct construction + exact 60-bit DP verifier** ([verify_constructions.cpp](file:///Users/aadi/code/conjectures-scratch/nathanson-referee/verify_constructions.cpp)):
   - Self-tested bit-DP against naive enumeration for all $n \le 200, a < 64$ (`DP_SELF_TEST_OK`).
   - Implemented the literal `R` sets and `3 + 2^r` constructions of Propositions C, D1–D4, and E across **17,268 minimal colourings** (all minimal colourings with $L_0 \le 4, M \le 7, L_0+M \le 10$; all $L_0+M=11$ single-relation or sparse-preperiod; plus 200 random non-periodic `"x y"`/`"z z"` colourings) for all $a \in A$ with $a < 1024$.
   - **Result:** `2,013,843` DP representation checks passed (`0` failures in 170s), confirming $R \cap W_i = \emptyset$, nonempty $R \cap W_j, R \cap W_k$, exact unique representation (`total_ordered == 6, without_a == 0`) for C/D1/D3/E, and forced $a$ (`total_ordered >= 6, without_a == 0`) for D2/D4.

## What Was Not Checked

- **Non-minimal direction / Lean formalization:** Section 3.2 (Theorem N) and `/Users/aadi/.t3/projects/open-math-problem/conjectures/nathanson-partition-order-3/lean/NathansonOrder3.lean` were excluded from review per instructions.
- **Author's check scripts:** `checks/` in the project folder was intentionally not read.
- **External literature & prior-art claims:** Section 1 citations (`arXiv:2610.23152`, `arXiv:2301.11148`, Chen–Chen 2011, Nathanson 1988), the counting-condition comparison in Consequence 3, and Section 7 prior-art / unread-paper claims were not checked.
