# Referee Report: Lower-Order Extension of Guillabert–Camelo for Erdős Problem #881

**Subject:** Audit of [lower-orders-notes.md](lower-orders-notes.md) against `paper/erdos-881-paper.tex` (`max-otc/crx-erdos-881`).  
**Scope:** Hard referee audit of claims (A)–(E), the exponent counts, and the target claim $k \ge 6$ ($w = k - 1 \ge 5$). All line references to the base paper refer to `paper/erdos-881-paper.tex` (709 lines).

---

## Executive Summary

The core idea of [lower-orders-notes.md](lower-orders-notes.md)—replacing the global $B_5$ invariant with $B_2$ plus shifted 4-term relations for coverage and lacunary fresh heads for `(R4)`—**can be repaired to work for every $k \ge 6$ ($w \ge 5$)**, **but the current sketch in `lower-orders-notes.md` fails at multiple critical points**. Most fatally:
1. **Type 1 with $-c \equiv b \pmod Q$ (`use h = b`) collapses completely** into a 3-vs-3 equation $f_1 + f_2 + f_3 = 2b + c$ inside a $B_2$ set, which has explicit counterexamples. (A repair exists using two heads and a group of size $w - 2$, which itself forces $w \ge 5$.)
2. **A fresh head $h_r$ can collide with $b^+ \pmod{Q^+}$** because $h_r > Q^+$, breaking state invariant `(S4)` for the next stage unless $h_r \not\equiv b^+ \pmod{Q^+}$ is enforced by CRT.
3. **Modification (C)'s lacunary-cancellation cases** fail if new multiples $Qz$ are interleaved *between* heads or if all heads cancel without a size separation ($Qz > 2v$) and explicit restriction of the extra $T$-filter $F$ to non-trivial head equations.
4. **The counting example at $w = 5$ fails `(N5)`/`(N6)` at $\gamma = 45$** ($2 \cdot 45 = 90 < 92 = 9\beta + 2$), and `(N1)` fails at $\gamma = 4\theta + 1$ unless the shift set satisfies $|\Delta| \le \nu / C_1$ (not merely $\le \nu$).

---

## Detailed Question-by-Question Audit

### Question 1: Uses of $B_5$ and Lemma `lem:b5`(a)/(b)/(c) in `paper/erdos-881-paper.tex`

**Verdict: `holds`** (with the clarification that `prop:plant`'s event $P_2$ also depends on the parameter $5$ via $14 > 10$, and the $B_5$ invariant is threaded through every construction lemma).

**Reasoning (verified by full read and grep of `erdos-881-paper.tex`):**
The claim in `lower-orders-notes.md` (lines 55–63) that $B_5$ is used substantively only in (i) the coverage lemma and (ii) verifying `(R4)` for the planting proposition is accurate. Every occurrence of $B_5$ or `lem:b5` in the paper falls into one of three categories:

1. **Definition and toolkit (`sec:intro`, `sec:tools`):**
   - Line 129: Definition of $B_5$ set ($s, t$ multisets of $\le 5$ nonzero elements).
   - Lines 226–239 (`lem:b5`): `(a)` membership/cancellation for $\le 5$ elements (zeros allowed); `(b)` lacunary insertion $x > 5y$ preserves $B_5$; `(c)` codes criterion $S \cup \mathrm{val}(\Lab)$ is $B_5$.
   - Lines 241–248 (`lem:tr`): constructs $\Tr$ preserving $B_5$ via `lem:b5`(b) ($5 \max(S'\cup\{0\})$).

2. **Maintenance of the $B_5$ invariant (`sec:phase`, `sec:plant`, `sec:stage`, `sec:assembly`):**
   - `prop:phase` (lines 268, 272, 297–298, 322): takes $\Old$ $B_5$, excludes $B_1$ (pairs of $5$-tuples in $(\Old \sqcup \Lab \sqcup \{\varnothing\})^5$), concludes $\Old \cup QV$ is $B_5$ via `lem:b5`(c). Note that `B_2`, `B_3`, and `B_4` ($P_m, P_h, P_t$) inside `prop:phase` never invoke the $B_5$ property of $\Old$.
   - `prop:lev` (lines 328, 333) and `prop:low` (lines 339–340, 344): thread $B_5$ across phases and levels.
   - `prop:plant` (lines 354, 358, 372–375, 386): takes $O \cup Q X_s$ $B_5$, excludes $P_2$ (pairs of $5$-tuples, using group size $14 > 10$ at line 374 so planted counts cannot be constant on a whole group), concludes $O \cup Q(X_s \cup P)$ is $B_5$ via `lem:b5`(c).
   - `def:state` (S2) (line 397), stage propagation (lines 436, 438, 462, 466, 468, 495), and initial state `s_0` (lines 513–516): thread $B_5$ from `{0, 1}` through `s_0` and each stage.

3. **Substantive (non-maintenance) uses of $B_5$ (`lem:b5`(a)):**
   - **Stage verification of `(R4)` (line 460):** Applies `lem:b5`(a) in $S_2$ to $f_1 + \dots + f_4 = b + c + y + y'$ (4 vs 4) and $f_1 + \dots + f_4 + b = c_1 + c_2 + y + y'$ (5 vs 4) to force $b \in \{f_1,\dots,f_4\}$ or $b \in \{c_1,c_2,y,y'\}$. (The 5-element LHS in type 2 is the exact place needing $B_5$ rather than $B_4$.)
   - **Coverage lemma `lem:cover` (line 488):** Applies `lem:b5`(a) in $O$ to $c_1 + c_2 + c' = c_3 + c_4 + c$ (3 vs 3) to conclude $c \in \{c_1,c_2,c'\}$ (when $c \ne 0$) or $c' \in \{c_3,c_4,c\}$ (when $c = 0$). (This uses only $B_3$.)

No other lemma (`lem:trap`, `prop:stage` residue/size arguments, `thm:main`, `cor:main`) uses $B_5$.

---

### Question 2: Modification (B) — $P_3$ and $P_2$ in `prop:plant` for general $w \ge 5$ with $B_2$ and group size $w - 1$

**Verdict: `holds` (with a tight fix to $P_2$'s inequality and $w$-dependent $J$ and $D$).**

**Reasoning:**
1. **Re-derivation of $P_3$ for general $w$ (one head, group size $w - 1$):**
   In order $k = w + 1$, private targets are excluded from $(w+2)$-fold sums (replacing $18$ by $w+2$, $16$ by $w$, $15$ by $w-1$, and group size $14$ by $w-1$). Suppose $n_b \in (w+2)\bigl((O_{\text{ext}} \cup Q(X_s \cup P_z)) \setminus \{b\}\bigr)$ where $O_{\text{ext}} = O \cup \text{Heads}$ still has $b$ alone in its residue class modulo $Q$ (which requires adding heads only in classes $r \not\equiv b \pmod Q$, as in (A)).
   Sort the $w+2$ terms into $n_1$ terms in $O_{\text{ext}}$, $n_2$ terms in $Q X_s \setminus O_{\text{ext}}$, and $n_3$ remaining planted terms in $Q P_z$, with $n_1 + n_2 + n_3 = w + 2$.
   - Since $n_b \notin (w+2)((O_{\text{ext}} \cup Q X_s) \setminus \{b\})$, we have $n_3 \ge 1$.
   - Every term outside $O_{\text{ext}}$ is $\equiv 0 \pmod Q$, so the $n_1$ terms in $O_{\text{ext}} \setminus \{b\}$ sum to $n_b \equiv b \pmod Q$. Since $0 < b < Q$, $n_1 \ne 0$; since $b$ is alone in its class mod $Q$ in $O_{\text{ext}}$ and excluded, $n_1 \ne 1$. Thus $n_1 \ge 2$.
   - Hence $n_2 + n_3 \le w$, so $n_2 \le w - 1$ and $n_3 \le w$.
   - If the planted multiplicity function $M$ is constant $= m_\kappa$ on every group $\kappa \in \Kc$ of size $w - 1$, then $1 \le n_3 = (w - 1)\sum_\kappa m_\kappa \le w$.
   - For $2(w - 1) > w$, we need **$w \ge 3$** (note: at $w = 2$, two groups of size $1$ sum to $2 \le w$, so $w = 2$ fails). For all $w \ge 3$, $\sum_\kappa m_\kappa = 1$, leaving **exactly one full group** $\kappa_0$ (of sum $Q\kappa_0$) and $(w+2) - (w-1) = 3$ other terms $f_1, f_2, f_3 \in (O_{\text{ext}} \cup Q X_s) \setminus \{b\}$ with $f_1 + f_2 + f_3 + Q\kappa_0 = n_b$.
   - Note also $P_1$ (last value allowed, line 370) needs $w - 2 \ge 1$ free labels per group, i.e., $w \ge 3$.
   - **Minor parameter adjustment required for general $w$:** In the paper (lines 362–365, 430, 437), $n_b = Q \cdot 64 L + b$ and $J \subseteq (4L, 4.5L]$ were tuned to $w = 16$. For general $w \ge 5$, take $n_b = Q \cdot D L + b$ with $D = \max(64, 2w + 4)$ (so $y \in T \implies y > w L$ in line 437) and $J = \text{allowed in } \bigl(\frac{D}{w-1} L - \frac{1}{4(w-1)}L,\ \frac{D}{w-1}L\bigr]$ (so free sums of $w-2$ labels leave the last label in $(L, D L)$, $|J| \ge \frac{L}{8(w-1)}$, and $Q P_z < n_b$).

2. **Does event $P_2$ survive with $B_2$ and group size $4$ ($w = 5$)?**
   **Yes, provided the crude inequality $\sum c + \sum c' > 2r$ in line 374 is replaced by the signed bound $\max(\sum c, \sum c') > r$.**
   In the paper (lines 373–374), $p, p' \in (S \sqcup \Lab \sqcup \{\varnothing\})^5$ have $\sum c + \sum c' \le 10$, and constant $d = e \ne 0$ on a group of size $14$ gives $\sum c + \sum c' \ge 14 > 10$.
   Under $B_2$, $p, p' \in (S \sqcup \Lab \sqcup \{\varnothing\})^2$ satisfy $\sum c \le 2$ and $\sum c' \le 2$, so $\sum c + \sum c' \le 4$. At $w = 5$ (group size $4$), literally writing $\sum c + \sum c' \ge 4 > 4$ **fails**!
   However, if $d(\kappa, j) = e \ne 0$ on all $g_\kappa$ labels of group $\kappa$:
   - If $e \ge 1$, then $c(\kappa, j) = c'(\kappa, j) + e \ge 1$ for all $j$, so $\sum c \ge g_\kappa$;
   - If $e \le -1$, then $c'(\kappa, j) = c(\kappa, j) + |e| \ge 1$ for all $j$, so $\sum c' \ge g_\kappa$.
   Thus $\max(\sum c, \sum c') \ge g_\kappa$. For $g_\kappa = 4$ (and even $g_\kappa = 3$, which we need below to repair Q3!), $g_\kappa \ge 3 > 2$, contradiction.
   (If shifted relations from (D) were also checked in $P_2$, each side still has $\le 2$ terms, so the same signed bound gives $\ge 3 > 2$; in fact, as shown in Q5, `P` does not even need shifted relations.)

---

### Question 3: Modifications (A) and (C) — Fresh heads and deriving `(R4)` from $B_2$ + lacunarity

**Verdict: `fails` as written in `lower-orders-notes.md` (repairable at $k \ge 6$ / $w \ge 5$, but the repair itself fails at $w = 4$).**

**Reasoning and edge-case audit:**

1. **FATAL FAILURE — Type 1 when $-c \equiv b \pmod Q$ (`use h = b`, line 76):**
   In `lem:cover` (line 488), $c$ comes from $Q y + c_1 + c_2 = n_b$ with $g \equiv c_1 \pmod Q$, $g \not\equiv b \pmod Q$, so $-c_2 \equiv g - b \pmod Q$. Whenever $g \equiv 2b \pmod Q$ (which is $\not\equiv b \pmod Q$ since $0 < b < Q$), we genuinely have $-c \equiv b \pmod Q$.
   Setting $h = b$ as instructed on line 76 makes the Type 1 `(R4)` equation:
   $$f_1 + f_2 + f_3 = 2b + c \qquad (f_1, f_2, f_3 \in S_2 \setminus \{b\}).$$
   There is **no fresh head** on the RHS! If $c \in O'$ and $f_1, f_2, f_3 \in O \setminus \{b\}$, lacunary cancellation does nothing, leaving a 3-vs-3 equation in the $B_2$ set $O$. $B_2$ **does not exclude** solutions to $f_1 + f_2 + f_3 = 2b + c$ with $b \notin \{f_1, f_2, f_3\}$:
   - *Explicit counterexample:* $O = \{0, 1, 2, 5, 11, 19\}$ is a $B_2$ set (positive pairwise sums $\{2, 3, 4, 6, 7, 10, 12, 13, 16, 20, 21, 22, 24, 30, 38\}$ and singletons $\{1, 2, 5, 11, 19\}$ are all distinct). Take $Q = 16$, $b = 5$, $c = 11 \equiv -5 \pmod{16}$; then $0 + 2 + 19 = 21 = 2(5) + 11$ with $0, 2, 19 \in O \setminus \{5\}$. Even without zero: take $Q = 21, b = 2, c = 19 \equiv -2 \pmod{21}$; then $1 + 11 + 11 = 23 = 2(2) + 19$ with $1, 11 \in O \setminus \{2\}$.
   - *Why naive replacement $h + h'$ without $b$ fails:* Replacing $b + h$ by $h + h'$ ($h + h' \equiv 2b$) gives $f_1 + f_2 + f_3 = c + h + h'$, which is trivially satisfied by $(f_1, f_2, f_3) = (c, h, h')$ (since $n_b - c = h + h' + Q\kappa \implies n_b = c + h + h' + Q\kappa$ avoids $b$).
   - **Repair (works for $w \ge 5$, costs nothing above $k = 6$, fails at $k = 5$):** When $-c \equiv b \pmod Q$, represent $n_b - c$ using **$b$ plus two fresh heads $h_1 \ne h_2$ ($h_1 + h_2 \equiv b \pmod Q$) plus a planted group of size $w - 2$**:
     $$n_b - c = b + h_1 + h_2 + Q\kappa_1'(c) \qquad (1 + 2 + (w-2) = k \text{ terms}).$$
     Check impact on `prop:plant`:
     - In $P_1$: $w - 3 \ge 2 \ge 1$ free labels per $(w-2)$-group (needs $w \ge 4$).
     - In $P_2$: $\max(\sum c, \sum c') \ge w - 2 > 2$ holds iff **$w \ge 5$**.
     - In $P_3$: $\sum_\kappa g_\kappa m_\kappa = n_3 \le w$ with $g_\kappa \in \{w-1, w-2\}$ allows $\sum m_\kappa \ge 2$ only if $2(w-2) \le w$; hence $2(w-2) > w \iff$ **$w \ge 5$** still forces a unique full group! If it is a $(w-2)$-group, the remaining $4$ terms give the new Type 1' `(R4)` condition:
       $$f_1 + f_2 + f_3 + f_4 = b + c + h_1 + h_2 \qquad (f_1,\dots,f_4 \in S_2 \setminus \{b\}).$$
       Since $b + c + h_1 + h_2 \equiv b \pmod Q$, at least $2$ of $f_1,\dots,f_4$ lie in $O_{\text{ext}} \setminus \{b\}$, so **at most $2$** lie in $Q(X_1 \cup X_2)$. With all heads cancelled by lacunarity, the old-type case reduces to $f_1 + f_2 = b + c$ ($B_2$ contradiction) or $f_1 = b$ (contradiction). (And when $1$ or $2$ of $f_1,\dots,f_4$ are multiples $Qz_1, Qz_2$ after the heads, see items 3–4 below: putting $(b+c+h_1+h_2-f_1-f_2)/Q$ into the $T$-type filter $F$ forbids both $z_1 \in F$ and 2-fold sums $z_1 + z_2 \in F$!)

2. **SERIOUS GAP — "New multiples of $Q$ created between heads" (Bullet 2 of (C), line 91):**
   Line 91 claims: *"One new multiple $Qz$ created before the largest head: same cancellation, ending at a 4-term relation in $A$; $B_2$ again"*.
   This is **false** if $Qz$ is created *between* heads ($h^{(1)} < \dots < h^{(s)} < Qz < h^{(s+1)} < \dots < h^{(Q-1)}$, as `lower-orders-notes.md` line 142 contemplates by "interleaved with filler levels"): if the head $h$ in $f_1 + f_2 + Qz = b + c + h$ is $h^{(1)} < Qz$, then $Qz$ is larger than every head in the equation, so lacunary cancellation does **not** remove $h^{(1)}$!
   - **Repair:** Do **not** interleave heads with filler levels. Run `prop:low` first on levels $i_a, \dots, m_0$ (building $X_1^{\le m_0}$), then add **all** $Q - 1$ heads in one batch above $6 w Q \hi(m_0)$ (each $> 6 \times$ the previous one), and then run `prop:lev` on levels $m_0 + 1, \dots, m$ (with $T = F$) and level $m + 1$ (with $T = T_{\text{stage}} \cup F$). Then every $Qz \in Q X_1^{\le m_0}$ is $< \frac{1}{6} h^{(1)}$ (before *all* heads), and every $Qz \in Q(X_1^{> m_0} \cup X_2)$ is created *after* all heads.

3. **MISSED SUBCASE — $Qz$ created after heads when all heads cancel (Bullet 3 of (C), lines 93–95):**
   In $f_1 + f_2 + Qz = b + c + h$ (with $z \in X_1^{> m_0} \cup X_2$ created after the heads), if $f_2 = h$ (and $c \in O'$), then $h$ cancels and leaves $f_1 + Qz = b + c$, where $z = (b + c - f_1)/Q$ can be tiny (even $< (w-1)\hi(m_0)$), which would violate $\FF(\emptyset, F, X_1^{\le m_0})$ at level $m_0 + 1$ if blindly placed into $F$!
   - **Repair:** Require $m_0 \ge i_a + 2$ so that $Qz > Q \lo(m_0 + 1)/64 > 2v \ge b + c$ (using `(S7)`), which makes *every* all-heads-cancelled residual equation ($f_1 + Qz = b + c$, $Qz + b = c_1 + c_2$, $Qz = b$) impossible by size alone! Only put into $F$ those quotients $z$ arising when at least one uncancelled head remains on the RHS; since $h^{(1)} > 6 w Q \hi(m_0)$, every such $z$ satisfies $Qz \ge h^{(1)} - 3 \cdot \frac{1}{6} h^{(1)} = \frac{1}{2} h^{(1)} > 3 w Q \hi(m_0)$, so $z > (w-1)\hi(m_0)$ and $\FF(\emptyset, F, X_1^{\le m_0})$ holds automatically!

4. **Check of all remaining edge cases asked in Question 3:**
   - **$f_j$ equal to each other / $f_j = 0$ / $c = 0$:**
     - If $f_1 = f_2$ after cancelling heads: $2 f_1 = b + c$ in $O$. Since $B_2$ applies to *multisets*, if $c \ne 0$ this gives $\{f_1, f_1\} = \{b, c\} \implies b = f_1 = c$, contradiction; if $c = 0$, $\{f_1, f_1\} = \{b\}$ (or $\{f_1\} = \{b\}$ if $f_1=0$), impossible since $b > 0$.
     - If $f_1 = 0$ (and $c \ne 0$): $f_2 = b + c \in O$ contradicts $B_2$ ($b, c > 0$); if $f_1 = f_2 = 0$, $0 = b + c > 0$, impossible.
     - If $c = 0$ (Type 1): $h = h_0$ ($0 \not\equiv b \pmod Q$). Cancelling $h_0$ gives $f_1 + f_2 = b$ (all old) or $f_1 + Qz = b$ ($Qz \in X_1^{\le m_0}$), impossible by $B_2$ and $Qz \not\equiv b \pmod Q$.
     - Type 2 with $f_3 = 0$: $0 + b = c_1 + c_2$ with $c_1, c_2 \in O'$; if $c_1, c_2 > 0$, contradicts $B_2$; if one is $0$, the other is $b$, impossible.
   - **$c$ or $c_1, c_2$ being translators or heads:**
     - Translators lie in $O$, so they behave identically to any element of $O'$.
     - If $c \in \text{Heads}$ in Type 1 ($-c \not\equiv b$): RHS is $b + h_r + h_{-r}$ (with $h_r = h_{-r}$ possible if $2r \equiv 0 \pmod Q$, in which case $h_r$ has multiplicity $2$ on RHS). By lacunarity, both heads cancel against $\{f_1, f_2, f_3\}$, leaving $f_1 = b$ (contradiction) or $Qz = b$ (impossible mod $Q$).
     - If one of $c_1, c_2$ is a head in Type 2: RHS has $3$ heads ($h_r, h, h'$, even if two or three coincide); LHS has $b$ (smaller than all heads) plus at most $3$ heads among $\{f_1, f_2, f_3\}$. Cancelling all $3$ heads leaves $b = c_2$ (contradiction). Note that one of $f_1, f_2, f_3$ cannot be $Qz \in Q X_1^{\le m_0}$ here because $b, Qz < h_{\min}$ would leave at most $2$ heads on LHS against $3$ on RHS, impossible by lacunarity.
     - If both $c_1, c_2$ are heads in Type 2: RHS has $4$ heads; LHS has $b$ (not a head) and at most $3$ heads (or $\le 2$ if one term is $Qz$), impossible by lacunarity!
   - **Note on $h_0 \equiv 0 \pmod Q$:** Line 69 of `lower-orders-notes.md` says heads are "non-multiples of $Q$"; this is false for $r = 0$ ($h_0 \equiv 0 \pmod Q$), though harmless because $O$ already contains multiples of $Q$ ($0$ and class-$0$ translators) and "old-type" simply means membership in $O_{\text{ext}}$.
   - **Planted elements and $X_2$:** Planted elements from the *current* stage are not in $S_2$ (so cannot appear in `(R4)`), and planted elements from *previous* stages are just elements of $O$. Elements $Qz \in Q X_2$ are created after all heads and lie in $X_2 \subseteq X_1^{> m_0} \cup X_2$, so they are handled by the filter $F$ at level $m + 1$ (and in fact $Qz > Q L / 64 > 2 h_{\max}$ anyway once $m$ is chosen with $128 h_{\max} \le Q L$).
   - **Size of $F$:** For fixed $(h_1, h_2)$ in Repair 2 and fixed $(h, h')$ in Type 2, $|F| \le |O_{\text{ext}}|^3 + |O_{\text{ext}}|^3 + |O_{\text{ext}}|^4 \le 3|O_{\text{ext}}|^4 \le |O_{\text{ext}}|^5$ (for $|O_{\text{ext}}| \ge 3$). Also, under Repair 2, if two terms $f_3 = Q z_1, f_4 = Q z_2$ lie in $Q(X_1 \cup X_2)$ with $z_1 \in X_1^{\le m_0}$ and $z_2 \in X_1^{> m_0} \cup X_2$, the sum $z_1 + z_2$ equals $(b + c + h_1 + h_2 - f_1 - f_2)/Q \in F$, which is forbidden by $\FF(\emptyset, F, X_1 \cup X_2)$ because $2 < w$ and $X_1^{\le m_0} \subseteq G$ at levels $> m_0$!

---

### Question 4: Does adding the heads break anything else in the stage?

**Verdict: `fails` as written in `lower-orders-notes.md` (missing $h_r \not\equiv b^+ \pmod{Q^+}$ congruence and missing $m_0$ specification), `repairable` with no increase in $k$.**

**Checklist of every stage component:**
1. **FATAL OMISSION — Next-stage `(S4)` ($b^+$ alone mod $Q^+$):**
   In the paper (line 497), `(S4)` for the next stage holds because $O \subseteq [0, v]$ and $Q^+ = vQ + 1 > v \ge b^+$ (line 425), so no element of $O$ other than $b^+$ can be $\equiv b^+ \pmod{Q^+}$.
   In the modified stage, the fresh heads $h_r$ satisfy $h_r > 6 w Q \hi(m_0) \gg v Q + 1 = Q^+$, yet they remain in $O^+$. Nothing in Modification (A) prevents $h_r \equiv b^+ \pmod{Q^+}$, which breaks `(S4)`!
   - **Repair:** Since $\gcd(Q, Q^+) = 1$, choose each $h_r$ by CRT to satisfy both $h_r \equiv r \pmod Q$ and $h_r \not\equiv b^+ \pmod{Q^+}$ (e.g. $h_r \equiv b^+ + 1 \pmod{Q^+}$).

2. **Definitions and sizes of $H$ and $T$, and `lem:trap`:**
   With $O_{\text{ext}} = O \cup \text{Heads}$, `(S5)` gives $2(Q-1) \le |O|$, so $|O_{\text{ext}}| \le \frac{3}{2}|O|$.
   Thus $|H| \le |O_{\text{ext}}|^2 \le \frac{9}{4}|O|^2$ and $|T_{\text{stage}}| \le |O_{\text{ext}}|^{w+2}$. Choosing $m \ge m_0 + 1$ after $O_{\text{ext}}$ is fixed (so $8 h_{\max} \le Q L$ and $C_1(|T_{\text{stage}} \cup F| + 1) \le 2^{m+1}$) preserves $y \in T_{\text{stage}} \implies y > w L$ (so $\FF(H, T_{\text{stage}}, X_1)$ holds by size) and `lem:trap` (since $b$ remains alone mod $Q$ in $O_{\text{ext}}$ and $(w+2) h_{\max} < n_b$).
   *(Note: if $h_0$ happened to equal $Qz$ for some $z \in X_1 \cup X_2$, `lem:trap` treats $h_0$ as type 1 in $O_{\text{ext}}$, which still maps into $H$ or $T_{\text{stage}}$; and `lem:b2`(c) treats values already in $\Old$ without issue.)*

3. **Hypotheses of `prop:phase` and `prop:lev`:**
   - At levels $i_a, \dots, m_0$: $H = T = \emptyset$, $\Old = O$ (or $O \cup Q X_1^{< j}$), holds by `(S8)`.
   - At levels $m_0 + 1, \dots, m$ (after adding all $Q-1$ heads): $H = \emptyset$, $T = F$, $G = X_1^{< j}$. Choosing $m_0 \ge i_a + 2$ with $2^{m_0+1} \ge C_1(|F| + 1)$ gives $C_1(|T| + 1) \le \nu_j$; $|\Old| \le \frac{3}{2}|O| + |X_1^{< j}| \le 2^{\theta j}/2$ by `(S8)` and $\theta \ge \beta + 1$; and $\FF(\emptyset, F, X_1^{\le m_0})$ holds because $h^{(1)} > 6 w Q \hi(m_0)$ makes every value in $F$ exceed $(w-1)\hi(m_0)$ (see Q3).
   - At level $m+1$: $H = H_{\text{stage}}$, $T = T_{\text{stage}} \cup F$, $G = X_1$. Since $\FF(H, T_{\text{stage}}, X_1)$ holds by size and $\FF(\emptyset, F, X_1)$ holds from level $m$, $\FF(H, T_{\text{stage}} \cup F, X_1)$ holds; and $C_1(\sigma + 1) \le 2^{m+1}$ holds by choice of $m$.
   - Notice `prop:phase` depends only on $|\Old|$, never on $\max(\Old)$ (so $h_{\max} \gg \hi(m_0+1)$ does not break `prop:phase` at level $m_0 + 1$).

4. **`prop:plant` hypothesis $64|\Kc| \le Q^+$ (line 354, 462):**
   $|\Kc| \le |O_{\text{ext}}| + |O_{\text{ext}}|^2 \le \frac{9}{4}(|O| + |O|^2)$. By `(St2)`, $64(|O| + |O|^2) \le \lo(i_a)$, while `(S6)` and `(S7)` give $Q^+ = v Q + 1 \ge 1024 v \ge 1024 \lo(i_a)$. Hence $64|\Kc| \le \frac{9}{4}\lo(i_a) < Q^+$ still holds.

5. **State invariants `(S1)`–`(S9)` and `(a)`–`(e)` of `prop:stage`:**
   - `(S1)`: $h_{\max} < Q L < n_b < v^+$.
   - `(S2)` (now $B_2$ + `(D)`): preserved by `lem:b2`(b) ($6 > 2$), `prop:low`, `prop:lev`, `prop:plant`, `lem:tr`, and `X_3` (see Q5).
   - `(S3)`: `lem:cover` still uses small translators $c, c' \in O$ with $4c, 4c' \le v$ (NOT heads!) for `(F2)`, so $y \in [\lo(i_a), \hi(i_2)]$ still holds.
   - `(S4)`: fixed once $h_r \not\equiv b^+ \pmod{Q^+}$ is enforced.
   - `(S5)`: two small translators in every class $\ne b^+$ mod $Q^+$ come from $\Tr$ (below $i_2/4 < v^+/4$).
   - `(S6)`–`(S9)` and `(a)`–`(e)`: unchanged (in `(e)`, $O^+ \cap [0, n_b] \subseteq S_3$ still holds since $\Tr, Q X_3 > n_b$; in `(c)`, $x \in \text{Heads}$ satisfies $x > v < \cst x$).

6. **Are heads themselves later servable as $b$?**
   **Yes.** A head $h_r$ added in stage $s$ lies in $O^+ = S_{s+1}$, so in `sec:assembly` (lines 529–530), at stage $j = \pi(h_r, s+1) \ge s + 1$ the recursion picks $b^+ = h_r \in S_j$. In stage $j$, $Q^{++} = v_j Q_j + 1 > v_j \ge h_r > 0$, and $X_1, X_2, P, X_3, \Tr$, and stage $j$'s heads all avoid $h_r \bmod Q^{++}$, so stage $j + 1$ serves $b = h_r$ with $0 < b < Q^{++}$ and $b$ alone mod $Q^{++}$ in $S_{j+1}$, assigning it a private target $n_{h_r}$.

---

### Question 5: Modification (D) — Shifted-relation invariant for Coverage, and maintenance

**Verdict: `holds`** (with the necessary clarification that the shifted relations need only be tracked for the *current* stage's translator pairs during `X_3`, not across all past stages).

**Reasoning:**
1. **Sufficiency for `lem:cover`:**
   For $g \in (v, v^+]$ with $g \not\equiv b \pmod Q$, `(S5)` gives distinct $c, c' \in O$ with $4c, 4c' \le v$ and $c \equiv c' \equiv g \pmod Q$ (note $c, c' > 0$ since translators from `lem:tr` exceed $M \ge 1$). If both $y = (g-c)/Q$ and $y' = (g-c')/Q$ lie in $H$, then $c_1 + c_2 + c' = c_3 + c_4 + c$ for some $c_1, c_2, c_3, c_4 \in O_{\text{ext}}'$.
   Define a solution in $O_{\text{ext}}'$ to be *trivial* if $\{c_1, c_2, c'\} = \{c_3, c_4, c\}$ as multisets. Because $c \ne c'$, multiset equality forces $c \in \{c_1, c_2\}$ (say $c = c_1$, whence $Q y + c + c_2 = n_b \implies g + c_2 = n_b$, triggering `(F4)`) and $c' \in \{c_3, c_4\}$.
   Could adding $\text{Heads}$ in the stage create a *new* non-trivial solution in $O_{\text{ext}}'$ when the invariant only held for $O$?
   **No:** if any head appears in $\{c_1, c_2, c_3, c_4\}$, the largest head $h_{\max} > 6 \max(\text{everything before it})$ (and $> 6v \ge 6c, 6c'$) cannot differ in multiplicity across the two sides (else the difference is $\ge h_{\max} - 3 \cdot \frac{1}{6} h_{\max} = \frac{1}{2} h_{\max} > 0$). Cancelling all heads leaves:
   - $2$ cancelled: $c' = c$, impossible;
   - $1$ cancelled (say $c_1 = c_3 = h$): $c_2 + c' = c_4 + c$ in $O$. Since $c, c' > 0$, $B_2$ of $O$ forbids $c_2 = 0$ (since $c' = c_4 + c$ and $c' \ne c \implies c_4 > 0$, contradicting $B_2$) and $c_4 = 0$, and forces $\{c_2, c'\} = \{c_4, c\}$, hence $c_2 = c, c_4 = c'$, which makes $\{c_1, c_2, c'\} = \{h, c, c'\} = \{h, c', c\} = \{c_3, c_4, c\}$ **trivial**!
   - $0$ cancelled: reduces to `(D)` in $O$, trivial.

2. **Maintainability by a 4-bulk-term first-moment count:**
   Because `lem:cover` in stage $s + 1$ only uses translators $\Tr_s$ built in stage $s$ and elements of $O_{s+1} \cup \text{Heads}_{s+1}$ (never $X_1, X_2, P$ of stage $s + 1$), the shifted-relation invariant needs to be tracked **only** for the set $\mathcal{P}_s$ of translator pairs $\{c, c'\}$ of $\Tr_s$ ($|\mathcal{P}_s| \le Q^+ - 1$) during `Tr_s` and `X_3` of stage $s$ (plus `Tr_0` and `X` of `s_0`).
   - In `lem:tr`: each element is $> 5 \max(S' \cup \{0\})$ (note: `lem:tr` already uses $5$, not $2$, in line 247!). Any element $> c'$ cancels equally from $\{c_1, c_2\}$ and $\{c_3, c_4\}$, and then $c' > 5 \max(\text{older})$ forces $c' \in \{c_3, c_4\}$, reducing to $c_1 + c_2 = c_4 + c$ in a $B_2$ set, which forces triviality!
   - In `prop:phase` for `X_3` (levels $i \ge m + 2$, and `s_0` at $i \ge i_0$): add to $B_1$ the bad event $B_{1,\text{shift}}$ that there exist $(p, p') \in (\Old \sqcup \Lab)^2 \times (\Old \sqcup \Lab)^2$ and $(c, c') \in \mathcal{P}_s$ ($c < c'$) with $\mathrm{val}(p) - \mathrm{val}(p') = c' - c$ and either $d \ne 0$ (where $d_l$ is the difference in counts of label $l$ between $p$ and $p'$) or $d = 0$ non-trivially.
     - Note $0 \in \Old$, so $(\Old \sqcup \Lab)^2$ already covers $0$ without $\varnothing$.
     - If $d_l \ne 0$ for some $l$: $\mathrm{val}(p) - \mathrm{val}(p') = c' - c$ has nonzero coefficient $Q d_l$ at $z_l$, hence probability $\le 1/E$. There are at most $(|\Old| + w K)^4 \cdot |\mathcal{P}_s|$ such tuples.
     - If $d = 0$ (i.e., $p, p'$ have the exact same multiset of labels):
       - 2 labels in each: $\mathrm{val}(p) - \mathrm{val}(p') = 0 \ne c' - c$.
       - 1 label $l$ and 1 old element ($p = (l, a)$, $p' = (l, a')$): $a - a' = c' - c \implies a + c' = a' + c$ in $\Old$. By $B_2$ of $\Old$ (and $c, c' > 0, c \ne c'$), this forces $a = c$ and $a' = c'$ (as above, $a = 0$ or $a' = 0$ contradicts $B_2$), which makes $\{Q z_l, c, c'\} = \{Q z_l, c', c\}$ **trivial**!
       - 0 labels: already ruled out by induction on $\Old$.
     - Also $B_1$ (the $B_2$ test) prevents $\mathrm{val}(l) = \mathrm{val}(l')$ for $l \ne l'$ and $\mathrm{val}(l) \in \Old$, so non-trivial value solutions in $\Old \cup QV$ cannot map to trivial code solutions.
     - Finally, for `X_3`, $i \ge m + 2$, and \eqref{eq:m} already ensures $2^{m+1} \ge 2Q^+ \implies Q^+ \le \nu$ (and choosing $2^{m+1} \ge C_1 Q^+$ gives $|\mathcal{P}_s| \le \sigma$ with $C_1(\sigma + 1) \le \nu$, see Q6).

---

### Question 6: Counting and the "six inequalities"

**Verdict: `fails` on the notes' explicit $\gamma = 45$ value and the unscaled $|\Delta| \le \nu$ bound in `(N1)`, while closure at $w = 5$ ($k = 6$) `holds` once $\gamma \in \{46, 47, 48\}$ (or $\beta = 8, \theta = 9, \gamma = 38$) and $C_1(|\Delta|+1) \le \nu$ (or $\gamma \ge 4\theta + 2$) are used.**

**Analysis:**
1. **The six inequalities in Remark `rem:k13` and Appendix `rem:const`:**
   With level $i$ covering $[2^{\gamma i}, 2^{\gamma(i+1)}]$, rows $K = 2^{\beta i}$, $|\Old| \le 2^{\theta i}$, and $\sigma \le 2^i / C_1$, Appendix `rem:const` (lines 645–658) produces the following exponent inequalities (setting aside `(N3)`, which requires only $Q^+ \ge 1024$ and $\beta, \gamma \ge 1$):

   | Appendix Condition | Base Paper ($B_5$) | Modified ($B_2$ + shift $|\Delta|$) | Notes' status |
   |---|---|---|---|
   | **(St1)** (`prop:low`/`lev`) | $\theta \ge \beta + 1$ | $\theta \ge \beta + 1$ | Exact |
   | **(N1)** ($B_1$ test) | $\gamma \ge 10\theta + 1$ | $\gamma \ge 4\theta + 1$ (if $C_1(|\Delta|+1) \le \nu$); **$\gamma \ge 4\theta + 2$** (if only $|\Delta| \le \nu$) | Subtle gap (see below) |
   | **(N4)** ($P_m$) | $w\beta \ge \gamma + 2$ | $w\beta \ge \gamma + 2$ | Exact |
   | **(N5)/(N6)** ($P_h, P_t$) | $2\gamma \ge (2w - 1)\beta + 2$ | $2\gamma \ge (2w - 1)\beta + 2$ | **Omitted from notes!** |
   | **(N2)/(N8)** ($\mathrm{coll}, P_3$) | $\gamma \ge (w - 1)\beta + 1$ | $\gamma \ge (w - 1)\beta + 1$ | Omitted (subsumed at $w=5$) |
   | **(St2)** ($64(|O|+|O|^2)\le\lo(i_a)$) | $\gamma \ge 2\theta + 1$ | $\gamma \ge 2\theta + 1$ | Omitted (subsumed) |
   | *(Also (N7), (St3))* | $\gamma \ge 10\beta + 1$, $\gamma \ge \theta$ | $\gamma \ge 4\beta + 1$, $\gamma \ge \theta$ | Subsumed |

   Notice also `step (b)` (line 656) needs $2^\gamma \ge \frac{D_E}{2}(D + 1)$ and `step (c)` (line 657) needs $4 \cdot 1024 \le 3 \cdot 2^\gamma$, i.e. $\gamma \ge 13$.

2. **Why `(N1)` has a subtle gap as written in `lower-orders-notes.md` (line 101 & 110–112):**
   In `prop:phase`, $E = \lo(i)/D_E = 2^{\gamma i}/D_E$, and `(N1)` requires $8(|\Old| + wK + 1)^4(1 + |\Delta|) \le E$. Since $|\Old| \le 2^{\theta i}$ and $K = 2^{\beta i}$ with $\theta \ge \beta + 1$, the LHS is $\le 8 \cdot (2 \cdot 2^{\theta i})^4 \cdot (1 + |\Delta|) = 128 \cdot 2^{4\theta i} (1 + |\Delta|)$.
   - If one only enforces $|\Delta| \le Q^+ \le \nu = 2^i$ (as line 101 writes), then LHS $\le 256 \cdot 2^{(4\theta + 1)i}$ cannot be $\le 2^{\gamma i}/D_E$ at $\gamma = 4\theta + 1$ (since $256 D_E > 1$); one needs **$\gamma \ge 4\theta + 2$** so the extra $2^i \ge C_1$ absorbs $256 D_E$.
   - Conversely, if \eqref{eq:m} enforces $2^{m+1} \ge C_1 Q^+$ (so $1 + |\Delta| \le Q^+ \le \nu / C_1$), then $C_1 \ge 128 D_E$ absorbs the constant and **$\gamma \ge 4\theta + 1$** suffices.

3. **Failure of $\gamma = 45$ in `lower-orders-notes.md` line 113, and explicit working exponents at $w = 5$:**
   At $w = 5$, $\beta = 10, \theta = 11$, line 113 claims $45 \le \gamma \le 48$. However, **(N5)/(N6)** requires:
   $$2\gamma \ge (2w - 1)\beta + 2 = 9(10) + 2 = 92 \implies \gamma \ge 46.$$
   Thus **$\gamma = 45$ fails `(N5)`/`(N6)`** ($90 < 92$).
   With $\gamma \in \{46, 47, 48\}$, **all six inequalities close at $w = 5$** (even with $\gamma \ge 4\theta + 2 = 46$!):
   - $\theta = 11 \ge 10 + 1$;
   - $\gamma \ge 46 \ge 4(11) + 2$ (`(N1)`);
   - $5(10) = 50 \ge \gamma + 2$ (`(N4)`);
   - $2\gamma \ge 92 = 9(10) + 2$ (`(N5)`/`(N6)`);
   - $\gamma \ge 46 > 4(10) + 1 = 41$ (`(N2)`/`(N8)`/`(N7)`);
   - $\gamma \ge 46 > 2(11) + 1 = 23$ (`(St2)`).

   **Explicit general-w parameterization (valid for ALL $w \ge 5$, $k \ge 6$):**
   Take $\beta = 8$, $\theta = 9$, $\gamma = 8w - 2$ (at $w = 5$, this gives the minimal even-tight tuple **$\beta = 8, \theta = 9, \gamma = 38$**, or if $C_1(|\Delta|+1) \le \nu$ is used, **$\beta = 7, \theta = 8, \gamma = 33$**):
   - $\theta = 9 \ge \beta + 1 = 9$ (`(St1)`);
   - $\gamma = 8w - 2 \ge 38 = 4(9) + 2$ for all $w \ge 5$ (`(N1)`);
   - $w\beta = 8w = \gamma + 2$ (`(N4)`);
   - $2\gamma = 16w - 4 > (2w - 1)8 + 2 = 16w - 6$ (`(N5)`/`(N6)`);
   - $\gamma = 8w - 2 \ge 8w - 7 = (w-1)8 + 1$ (`(N2)`/`(N8)`);
   - $\gamma = 8w - 2 \ge 38 > 19 = 2(9) + 1$ (`(St2)`).

---

### Question 7: Other obstructions, silent $B_3$ dependencies, and the "Why 3 and 4 are different" argument

**Verdict: `fails` on two additional points (the $B_3$ residue in Type 1 when $-c \equiv b$, and the necessity of Sidonness in the "Why 3 and 4 are different" section); `holds` that no other step silently requires $B_3$.**

**Findings:**
1. **Silent $B_3$ dependency in the notes' Type 1 (`-c \equiv b`):**
   As shown in Q3, using $h = b$ when $-c \equiv b \pmod Q$ turns `(R4)` into $f_1 + f_2 + f_3 = 2b + c$, which silently requires a $B_3$-type property ($2b + c \notin 3(O \setminus \{b\})$). Repairing this with $b + h_1 + h_2 + Q\cdot(w-2\text{ planted})$ eliminates that $B_3$ need and returns everything to $B_2$ + `(D)`, **specifically for $w \ge 5$** (note that at $w = 4$, Repair 2 fails because $2(w-2) = 4 \le w$ in $P_3$ and $w-2 = 2$ in $P_2$, so $k = 5$ cannot use this repair!).

2. **No other step silently uses $B_3$ or stronger:**
   Checked across `prop:phase`, `prop:lev`, `prop:low`, `prop:plant`, `lem:trap`, `lem:cover`, `lem:tr`, and `sec:assembly` (including the initial state `s_0`, where $\{0, 1\}$ is $B_2$, `lem:tr` uses $5\max$ to establish `(D)` on $\Tr_0$, and `prop:low` starts at $i_0 \ge \max(256, \lceil\log_2 C_1\rceil + 12)$ with $\Delta_0 = \Tr_0\text{-pairs}$). No hidden $B_3$ usage remains once Repair 2 is applied.

3. **Audit of "Why 3 and 4 are different" (lines 121–129 of `lower-orders-notes.md`):**
   - *Verified claim:* If for a given $b \in A \setminus \{0\}$ and $c \in A \setminus \{b\}$, the forced representation of $n_b - c$ in $kA$ uses $b$ **exactly once** ($n_b - c = b + a_2 + \dots + a_k$ with $a_j \in A \setminus \{b\}$), then $b + c \notin 2(A \setminus \{b\})$ (otherwise $b + c = x + y \implies n_b = x + y + a_2 + \dots + a_k \in (k+1)(A \setminus \{b\})$).
   - *Flaw in the deduction "So apart from near-pairs $A$ is a Sidon set":* The residue-trap condition $kA \supseteq [t_0, \infty)$ and $n_b \notin (k+1)(A \setminus \{b\})$ only forces $n_b - c$ (when $\ge t_0$) to use $b$ **at least once**, NOT **at most once**! If $n_b - c$ uses $b$ two or more times (e.g., $n_b - c = 2b + a_3 + \dots + a_k$), then $b + c \in 2(A \setminus \{b\})$ is *not* prevented (only $2b + c \in 3(A \setminus \{b\})$ is prevented). Indeed, in the notes' own $-c \equiv b$ construction, $b$ is used twice! Thus the notes' claim that *every* residue-trap set is Sidon (apart from near-pairs) is **unproved / false as stated**; it is a property of this specific "one translator + $w$ multiples of $Q$" design when each $n_b - c$ uses $b$ once, not a general necessary condition for all residue-trap sets.
   - *(Note: The references to Kiss–Rozgonyi–Sándor and Pilatte arXiv:2303.09659 in lines 118 and 128 were not externally fetched/verified in this audit; mathematically, Erdős–Turán's bound $|X \cap [0,M]| \le (1+o(1))\sqrt{M}$ indeed implies $|2X| \le (\frac{1}{2}+o(1))M$, blocking $2X \supseteq [M/64, M]$ at $w = 2$.)*

---

## Overall Verdict and Rigor Roadmap

* **Smallest $k$ for which the modified construction can be made rigorous:** **$k = 6$ ($w = 5$)**.
* **Confidence:** **High** (85–90%) that the repaired construction goes through completely to a rigorous proof (and Lean formalization) at $k = 6$ (and every $k \ge 6$). Every combinatorial and probabilistic ingredient is explicit, elementary, and verified except for writing out the exact $w$-dependent constants ($C_1, D, D_E, \Lambda, \cst$) and verifying the finite base-case numerical inequalities (`(N1)`–`(N8)`, `(St1)`–`(St3)`).
* *(Note on $k = 5$: Pushing to $k = 5$ faces not just the failure of the $B_2$ first moment $w - 4 = 0$, but also the failure of Repair 2 at $w = 4$, since $2(w-2) = 4 \le w$.)*

### Numbered List of Gaps a Full Write-Up Must Close

1. **Fix Type 1 when $-c \equiv b \pmod Q$:** Replace `h = b` with $n_b - c = b + h_1 + h_2 + Q\kappa_1'(c)$ using two distinct fresh heads ($h_1 + h_2 \equiv b \pmod Q$) and a planted group of size $w - 2$; generalize `prop:plant` to mixed group sizes $\{w-1, w-2\}$ with $D = \max(64, 2w+4)$ and $J \subseteq (\frac{D}{w-1}L - \frac{1}{4(w-1)}L, \frac{D}{w-1}L]$, and replace $\sum c + \sum c' > 4$ in $P_2$ by $\max(\sum c, \sum c') \ge w - 2 > 2$.
2. **Enforce $h_r \not\equiv b^+ \pmod{Q^+}$ on fresh heads:** Use CRT ($\gcd(Q, Q^+) = 1$) when constructing $\text{Heads}$ so `(S4)` holds at the next stage.
3. **Specify head placement vs filler levels cleanly:** Run `prop:low` on $i_a, \dots, m_0$ (with $m_0 \ge i_a + 2$ and $2^{m_0+1} \ge C_1(|F|+1)$), add all $Q - 1$ heads in one batch starting above $6 w Q \hi(m_0)$ (each $> 6 \times$ the previous one), then run `prop:low` generalized to accept a $T$-avoidance set $F$ on levels $m_0 + 1, \dots, m$, and `prop:lev` with $T_{\text{stage}} \cup F$ on level $m + 1$. Restrict $F$ to equations where at least one uncancelled head remains on the RHS (so $z > (w-1)\hi(m_0)$ gives $\FF(\emptyset, F, X_1^{\le m_0})$ while all-heads-cancelled equations fail by size $Qz > 2v$). Handle 2-term $Q(X_1 \cup X_2)$ sums under Repair 2 via $z_1 + z_2 \in F$. Drop the misleading "non-multiples of $Q$" phrasing for $h_0$ and the "interleaved with filler levels" formulation.
4. **Scope the shifted-relation invariant `(D)` precisely:** State `(D)` inside `(S2)` only for the current state's `(S5)` translator pairs $\mathcal{P}$, prove a codes lemma `lem:shift_codes` for `X_3` (where $|\mathcal{P}| \le Q^+ - 1$), and prove that lacunary insertion in `lem:tr` ($> 5\max$) and $\text{Heads}$ ($> 6\max$) preserves `(D)`.
5. **Fix the exponents and `(N1)`/`(N5)` inequalities:** Require $2^{m+1} \ge C_1 Q^+$ in \eqref{eq:m} so $|\mathcal{P}| \le \sigma$ with $C_1(\sigma + 1) \le \nu$ (justifying $\gamma \ge 4\theta + 1$), or use $\gamma \ge 4\theta + 2$; drop $\gamma = 45$ at $\beta = 10, \theta = 11$ (use $\gamma \in \{46, 47, 48\}$, or $\beta = 8, \theta = 9, \gamma = 8w - 2$ for general $w \ge 5$); and explicitly write out `(N1)`–`(N8)`, `(St1)`–`(St3)`, and steps `(a)`–`(d)` with $w$-dependent constants $C_1, D_E, D, \Lambda, \cst$.
6. **Correct the "Why 3 and 4 are different" remark:** Clarify that $b + c \notin 2(A \setminus \{b\})$ holds only under the additional assumption that $n_b - c$ uses $b$ at most once (which holds in this construction's design except when repaired, not for arbitrary residue-trap sets).
