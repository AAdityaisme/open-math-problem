# Referee Report: `order5-proof.tex` (Erdős Problem #881 at Order $k = 5$)

**Target document:** `conjectures/erdos-881-order-5/order5-proof.tex` (1,015 lines)  
**Comparison baseline:** `erdos-881/lower-orders-proof.tex` (985 lines) and `erdos-881/lean-lower/Erdos881Low/` (16 Lean files, Lean-verified for $w = k - 1 \ge 5$)

---

## Executive Verdict

**No `FATAL` or `MAJOR` flaws found.** The adaptation of the residue-trap + $B_2$ proof from $w \ge 5$ to $w = 4$ ($k = 5$) is mathematically sound. Every change required by $w = 4$—namely the defect-filter alteration in Proposition `prop:phase`, the deterministic + size-based $P_2$/$P_3$ arguments in Proposition `prop:plant`, the stage verification of `(R5)` in Lemma `lem:R5`, and the updated constants $(\beta, \theta, \gamma) = (10, 11, 38)$ in Appendix `rem:const`—is completely rigorous.

Three **`MINOR`** expositional/typographical slips were found; none affect the proof of Theorem `thm:main` or Corollary `cor:main`.

---

## 1. Findings

- **FATAL:** None.
- **MAJOR:** None.

### MINOR-1: Wrong sub-event count in Proposition `prop:phase`
- **Location:** `order5-proof.tex:386` (referring to lines 387–396)
- **Quote:** `For each $u \in U$ and $z \in \Omega$, define three sub-events:` followed by four bulleted items: $P_m(u, z)$, $P_h(u, z)$, $P_t(u, z)$, and $P_c(u, z)$.
- **Issue:** Leftover phrasing from `lower-orders-proof.tex` (which had three sub-events in $B_4$ because $B_1$ was separate); adding $P_c(u, z)$ brings the count to four. Note that the later union bound on line 424 correctly sums all four probabilities ($\frac{1}{16\nu} + \frac{1}{32\nu} + \frac{1}{32\nu} + \frac{1}{32\nu} = \frac{5}{32\nu}$).
- **Fix:** Replace `three sub-events:` with `four sub-events:`.

### MINOR-2: Imprecise informal wording for `(R5)` in Section 7
- **Location:** `order5-proof.tex:887`
- **Quote:** `Condition~\eqref{eq:R5} holds in the stage because $\kappa \in T_{\mathrm{stage}} - $ (one or two quotients), and the stage avoids $T_{\mathrm{stage}}$ with sums of fewer than $w$ quotients (Lemma~\ref{lem:R5}).`
- **Issue:** By lines 675 and 703 (with $0 \in O_{\mathrm{ext}}$), $Q\kappa = n_b - (b + c + h_1^* + h_2^*)$ with $b + c + h_1^* + h_2^* \in 4 O_{\mathrm{ext}} \subseteq (w + 2) O_{\mathrm{ext}}$, so $\kappa$ *itself* lies in $T_{\mathrm{stage}}$ rather than $\kappa \in T_{\mathrm{stage}} - (\text{one or two quotients})$. What Lemma `lem:R5` (lines 757–761) actually shows is that assuming $Q\kappa = s + s'$ ($s, s' \in S_2$) forces either $s, s' \in O_{\mathrm{ext}}$ (ruled out by size) or $z \in T_{\mathrm{stage}}$ / $z + z' \in T_{\mathrm{stage}}$, placing a sum of $1$ or $2$ quotients into $T_{\mathrm{stage}}$ and contradicting $\FF$.
- **Fix:** Rewrite the sentence as:
  `Condition~\eqref{eq:R5} holds in the stage because $Q\kappa = n_b - t_0$ with $t_0 \in 4 O_{\mathrm{ext}}$ (leaving two spare slots in $(w + 2) O_{\mathrm{ext}}$ since $0 \in O_{\mathrm{ext}}$), so an equality $Q\kappa = s + s'$ in $S_2$ fails by size when $s, s' \in O_{\mathrm{ext}}$ and otherwise places a sum of $1$ or $2 < w$ quotients into $T_{\mathrm{stage}}$, contradicting $\FF$ (Lemma~\ref{lem:R5}).`

### MINOR-3: Missing $(1 + \sigma)$ factor in Section 7's informal recap of $k \ge 6$
- **Location:** `order5-proof.tex:885`
- **Quote:** `with $E \approx 2^{\gamma i}$, $K = 2^{\beta i}$ and $|\Old| \le 2^{\theta i}$, $\theta = \beta + 1$, this needs $(|\Old| + wK)^4 \ll E$ together with $K^w \gg \nu \hi(i)$, hence $(w - 4)\beta \ge 7$.`
- **Issue:** Without the $(1 + \sigma)$ factor (where $\sigma \le \nu / C_1$), $(|\Old| + wK)^4 \ll E$ with $\theta = \beta + 1$ and $w\beta \ge \gamma + 2$ only enforces $4\theta \le \gamma \le w\beta - 2$, i.e.\ $(w - 4)\beta \ge 6$. In `lower-orders-proof.tex:348` and `:852` (inequality `(N1)`), the extra $|\Pc| \le \sigma \le \nu$ factor in $(|\Old| + wK + 1)^4(\sigma + 1) \ll E$ supplies the additional power of $\nu$, giving $4\theta + 1 = 4\beta + 5 \le w\beta - 2$, i.e.\ $(w - 4)\beta \ge 7$. (Note the $k = 5$ sentence immediately following on line 885 *does* include $(1 + \sigma)\nu$.)
- **Fix:** Replace `(|\Old| + wK)^4 \ll E` with `(|\Old| + wK + 1)^4 (\sigma + 1) \ll E`.

---

## 2. Detailed Audit (Checks 1–5)

### Check 1: Modified phase lemma (`lem:filter`, `prop:phase`, `prop:lev`) at $w = 4$

1. **Defect filter (`def:defect`, `lem:filter`, lines 230–250):**
   - For $B_2$ defects $(s, t)$ (multisets of $\le 2$ nonzero elements of $\Old \cup Y^\circ$ with $\Sigma s = \Sigma t$ and $s \ne t$), removing the multiset intersection leaves nonempty disjoint remainders $s^\circ, t^\circ$ supported in $\Old$ (if support misses $Y^\circ$), contradicting that $\Old$ is a $B_2$ set. Repeated elements in $s$ or $t$ (e.g. $\{x, x\}$ vs $\{y, z\}$ or $\{x, x\}$ vs $\{w, x\}$) are handled properly because "support" is defined by differing multiplicities and cancellation removes the multiset intersection.
   - For shifted defects $(c_1, c_2, c_3, c_4, \{c, c'\})$ of $(\Old \cup Y^\circ, \Pc)$, both multisets $\{c_1, c_2, c'\}$ and $\{c_3, c_4, c\}$ have cardinality $3$. After cancelling their multiset intersection, $|s^\circ| = |t^\circ| = r \in \{1, 2, 3\}$ with $s^\circ \cap t^\circ = \emptyset$:
     - $r = 1$: equal sums force $s^\circ = t^\circ = \{x\}$, contradicting disjointness.
     - $r = 2$: $s^\circ, t^\circ$ are disjoint $2$-element multisets in $\Old$ (zeros allowed) with equal sums. Since $0 \in \Old$ and $\Old$ is $B_2$, Lemma `lem:b2`(a) deletes zeros from both and yields equal multisets; disjointness forces both to become empty, hence $s^\circ = t^\circ = \{0, 0\}$, contradicting disjointness.
     - $r = 3$: nothing cancelled, so $c_1, c_2, c_3, c_4$ lie in the support $\subseteq \Old$, contradicting $\Bsh(\Old, \Pc)$.
   - Subset closure (`\Old \subseteq S \subseteq \Old \cup Y^\circ`, line 249): valid since pairs of $\Pc$ lie in $\Old \subseteq S$.

2. **Label space, ranges, and probability space (`prop:phase`, lines 330–340):**
   - With $D_E = 32$, $M_Q = 16$, $E = 2^{38i - 5} \ge 2^{3795} > 512$, and $\gcd(Q, Q^+) = 1$, $Q^+ \ge 1024$:
     - $J_s = \{z \in (2E, 4E] : z \text{ allowed}\}$ has $|J_s| \ge E$ and at most $c = 2E/1024 + 1$ points per residue class $\bmod\, Q^+$ by `lem:allowed`(a)–(b).
     - $J_b = \{z \in (4w E, \hi(i)] : z \text{ allowed}\}$ has interval length $\hi(i) - 16 E = (2^{38} - 1/2)\lo(i) \ge 4$ and $|J_b| \ge \frac{1}{2}(\hi(i) - 16 E) > E$.
   - $\Omega = \prod_{l \in \Lab} J_l$ is nonempty; all coordinates $(z_l)_{l \in \Lab}$ are mutually independent uniform random variables on their respective ranges $J_l$.
   - For $u \in U \subseteq [\lo(i), \hi(i)] \setminus H$ and any selection $\rho$, $y_z(\rho) \in (6E, 12E]$ while $u \ge \lo(i) = 32 E$, so $20E \le u - y_z(\rho) < u \le \hi(i)$, lying in $(4w E, \hi(i)] = (16 E, \hi(i)]$. Thus $u - y_z(\rho) \notin J_b$ iff $Q(u - y_z(\rho)) \equiv b^+ \pmod{Q^+}$.
   - For every representation $(\rho, a)$, its label set $R(\rho, a)$ picks one label from each of the $w - 1 = 3$ disjoint small rows and one from the big row, so $|R(\rho, a)| = w = 4$ always.

3. **Elementary bounds `(C1)–(C5)` and bad events `B_2, B_3, B_4` (lines 341–425):**
   - `(C1)`–`(C3)` condition on all other coordinates of the product space $\Omega$; in `(C2)`, $\alpha_l \beta_{l'} - \alpha_{l'} \beta_l \ne 0$ for $l \ne l'$ uniquely determines $(z_l, z_{l'}) \in \mathbb{Q}^2$ once $z_m$ ($m \notin \{l, l'\}$) are fixed, giving conditional probability $\le 1/(|J_l||J_{l'}|) \le 1/E^2$. `(C4)` uses $(x + y)^{K+1} \ge (K+1) x^K y \ge K x^K y$ over integers; `(C5)` is Markov's inequality.
   - `B_2` (`4\,\mathrm{coll}(z) \ge N`) and `B_3` (`16\,\mathrm{cong}(z) \ge N^2`): identical to baseline; `Q^+ \mid y_z(\rho) - y_z(\rho')` uses $\gcd(Q, Q^+) = 1$. Off-diagonal pairs in `B_3` are $\le N^2$ (actually $N(N-1)$), diagonal pairs $= N$, giving $\mathbf{E}[\mathrm{cong}] \le N + N^2 c / E$. For $z \notin B_2 \cup B_3$, $e^2 \le \mathrm{cong}(z) < N^2/16 \implies e < N/4$ and $(N - e) - |\Cand(u, z)| = \sum_{x \in \Cand(u, z)} (m_x - 1) \le \mathrm{coll}(z) < N/4$, so $|\Cand(u, z)| > N/2$.
   - `P_m(u, \cdot)`: conditioning on $(z_{(r, a)})$ outside $B_2 \cup B_3$ uses independence of big labels from small labels; `(C4)` with $|C| > N/2$ and `(N4)` gives $\PP(P_m(u, \cdot)) \le \frac{2|J_b|}{K N} \le \frac{2\hi(i)}{K^w} \le \frac{1}{16\nu}$.
   - `P_h(u, \cdot)` and `P_t(u, \cdot)`: unchanged, verified with `(N5)`/`(N6)` to $\le \frac{1}{32\nu}$ each.
   - `P_c(u, \cdot)` (lines 391–396, 413–422, 429):
     - Witness count: $w K^w$ choices of $(\rho, a, o)$. Given $(\rho, a, o)$, `(c1)` has $\le |\Old|$ choices; `(c2)` has $\le 4(|\Old| + w K)^3$ choices (require $o$ to occur in at least one of the $4$ slots of $(p, p')$ because its multiplicities in $p$ and $p'$ differ); `(c3)` has $\le 4(|\Old| + w K)^3 |\Pc|$ choices (ordered sign `(c3)`: $\val_z(p) - \val_z(p') = c - c'$ with canonical $\{c, c'\} \in \Pc$, $c < c'$). Since $|\Old| \ge 1$ (from $0 \in \Old$) and $|\Pc| \le \sigma$,
       $$|\Old| + 4(|\Old| + wK)^3(1 + |\Pc|) \le 5(|\Old| + wK)^3(1 + \sigma).$$
     - Linear independence check for `P_c`: $\alpha = \mathbf{1}_R$ ($|R| = w = 4$), and $\beta_o \ne 0$ in all three kinds (`Q` in `(c1)`, `Q(mult(o,p)-mult(o,p'))` in `(c2)`/`(c3)`). Positive entries of $\beta$ sum to $\le 2Q$ and negative entries to $\ge -2Q$, and every entry is an integer multiple of $Q$. If $\beta$ is supported on $R$ and constant ($= t \cdot \mathbf{1}_R$), then $|w t| \ge 4Q > 2Q$ (using $Q \ge 1$ and $w > 2$), impossible. Hence `(C2)` applies in every case, giving probability $\le 1/E^2$ per tuple, and `(N1)` bounds $\PP(P_c(u, \cdot)) \le \frac{1}{32\nu}$.
   - Total bound: each $u \in U$ is bad with probability $\le \frac{5}{32\nu}$; if $U = \emptyset$, $B_4 = \emptyset$, and if $U \ne \emptyset$, Markov with $M = \lfloor |U|/\nu \rfloor + 1 > |U|/\nu$ gives $\PP(B_4) < \frac{5}{32}$, so $\PP(B_2 \cup B_3 \cup B_4) \le \frac{1}{8} + \frac{1}{8} + \frac{5}{32} = \frac{13}{32} < 1$.

4. **Filtering and target coverage after discarding (lines 427–432):**
   - Pick $z \in \Omega \setminus (B_2 \cup B_3 \cup B_4)$, set $Z = \{z_l : l \in \Lab\}$, discard $Z_{\mathrm{bad}} = \{x \in Z : Q x \notin (Q Z)^\circ\}$, and discard elements violating `H` or `T` to form $V$.
   - *Claim (line 429) check:* If $z_o \in Z_{\mathrm{bad}}$ and $Q z_o \notin \Old$, fixing $l_{Q z_o} = o$ and encoding every $y \in Q Z \setminus \Old$ by $l_y$ (and $y \in \Old$ by atom $y \in \Old$) ensures *only* $Q z_o$ maps to $o$. For a $B_2$ defect $(s, t)$, padding with atom $0 \in \Old$ leaves label multiplicities unchanged, so $o$ differs between $p$ and $p'$, witnessing `(c2)`. For a shifted defect $(c_1, c_2, c_3, c_4, \{c, c'\})$ ($c_1 + c_2 + c' = c_3 + c_4 + c$), $p$ encodes $(c_1, c_2)$ and $p'$ encodes $(c_3, c_4)$, so $\val_z(p) - \val_z(p') = c - c'$ (sign matches `(c3)`), and since $\{c, c'\} \subseteq \Old$ while $Q z_o \notin \Old$, $Q z_o$ still differs between $(c_1, c_2)$ and $(c_3, c_4)$, witnessing `(c3)`.
   - Thus for any $u \in U \setminus \Bad$, $\neg P_m(u, z)$ + $z \notin B_2 \cup B_3$ yields a representation $(\rho, a)$ summing to $u$, and $\neg P_c \land \neg P_h \land \neg P_t$ forces $z_o \in V$ for every $o \in R(\rho, a)$, so $u \in w V$. And $Q V \subseteq (Q Z)^\circ$ guarantees $B_2$ and $\Bsh(\Old \cup Q V, \Pc)$ by `lem:filter`.

5. **Exponent bookkeeping at $w = 4$:**
   - $P_m$ requires $w\beta \ge \gamma + 2$: $4(10) = 40 \ge 38 + 2 = 40$ (exact equality at leading exponent!).
   - $P_c$ requires $2\gamma \ge w\beta + 3\theta + 2$: $2(38) = 76 \ge 40 + 33 + 2 = 75$ (1 power of $\nu \ge 2^{100}$ slack, absorbing $5120 \cdot 1024 / C_1 < 1$).
   - `prop:lev` size bound uses $\theta = \beta + 1 = 11$ ($2^{\theta i} = 2048^i$, $K = 2^{\beta i} = 1024^i$), and $i_0 = 100 > \gamma = 38$. All exponent balances check out.

---

### Check 2: Planting (`prop:plant`) events $P_2$ and $P_3$ at $w = 4$

1. **Ranges and `P_1` (lines 522–553):**
   - $J = \{z \in (\frac{D - 1/4}{w - 1} L, \frac{D}{w - 1} L] : z \text{ allowed}\} = (\frac{63.75}{3} L, \frac{64}{3} L] \cap \text{allowed}$. Length is $\frac{L}{12} \ge \frac{2^{3800}}{12} > 8$, so `lem:allowed`(b) applies (real endpoints valid) giving $|J| \ge L/24 = \frac{L}{8(w-1)}$.
   - For $g = 3$ ($w-1$): free values in $(21.25 L, 21.\overline{3} L] \subseteq (L, D L)$; sum of $2$ free values in $(42.5 L, 42.\overline{6} L]$, subtracted from $\kappa \in [63.5 L, 64.5 L]$ leaves $\ell_z(\eta, 3) \in [20.8\overline{3} L, 22 L] \subseteq (L, D L)$.
   - For $g = 2$ ($w-2$): free value $z_{(\eta, 1)} \in (21.25 L, 21.\overline{3} L] \subseteq (L, D L)$; last value $\ell_z(\eta, 2) = \kappa - z_{(\eta, 1)} \in [42.1\overline{6} L, 43.25 L] \subseteq (L, D L)$.
   - Event `P_1`: every group has $g \in \{2, 3\}$, so $g - 1 \ge 1$ free labels; conditioning on any other coordinates leaves $z_{(\eta, 1)}$ in one residue class $\bmod\, Q^+$, giving $\PP(P_1) \le \frac{1}{16}$.

2. **Event `P_2` and `(R5)` (lines 507–510, 556–568):**
   - Pairs $(p, p') \in (S \sqcup \Lab_{\mathrm{pl}} \sqcup \{\varnothing\})^2$ ($S = O \cup Q X_s$) with $d = c - c' \ne 0$ must contain $\ge 1$ label, counted by at most $4(w - 1)|\Kc|(|O| + |X_s| + (w - 1)|\Kc| + 1)^3$.
   - *Deterministic case (`d(\eta, j) = e_\eta` constant on every group $\eta$):*
     Exchanging $(p, p')$ if needed gives $\eta = (\kappa, g)$ with $e_\eta \ge 1$. Then $c(\eta, j) = c'(\eta, j) + e_\eta \ge 1$ for $1 \le j \le g$, so $2 \ge \sum_l c(l) \ge g e_\eta \ge g \ge 2$. This forces:
     $$g = 2, \quad e_\eta = 1, \quad c(\eta, 1) = c(\eta, 2) = 1, \quad c'(\eta, 1) = c'(\eta, 2) = 0,$$
     and $p$ has no slots left for anything else, so $\val_z(p) = Q(\ell_z(\eta, 1) + \ell_z(\eta, 2)) = Q\kappa$.
     - *Case A ($p'$ has a label $(\eta', j')$):* Since $c'(\eta, 1) = c'(\eta, 2) = 0$, necessarily $\eta' \ne \eta$. Moreover $c(\eta', j') = 0$, so $e_{\eta'} = d(\eta', j') = -c'(\eta', j') \le -1$. Running the exact symmetric bound on $p'$ yields $\eta' = (\kappa', 2)$ and $\val_z(p') = Q\kappa'$. From $\val_z(p) = \val_z(p')$ and $Q \ge 1$, $\kappa = \kappa'$, forcing $\eta = (\kappa, 2) = (\kappa', 2) = \eta'$, contradicting $\eta' \ne \eta$. (Notice that even if $\Kc$ happened to contain both $(\kappa, 2)$ and $(\kappa, 3)$ with the same $\kappa$, both $\eta$ and $\eta'$ have second coordinate $2$, so they are identical.)
     - *Case B ($p'$ has no label):* Each of the two slots of $p'$ lies in $S \sqcup \{\varnothing\}$. Since Hypothesis 2 (line 501) gives $0 \in O \subseteq S$, $\varnothing$ evaluates to $0 \in S$, so $\val_z(p') = s + s'$ for some $s, s' \in S = O \cup Q X_s$. Hence $Q\kappa = s + s'$, which is *verbatim* the negation of hypothesis `(R5)` on lines 508–510 (`Q\kappa \ne s + s' for all s, s' \in O \cup Q X_s`).
   - *Random case:* Identical to baseline, bounded by `(N7)` to $\le \frac{1}{8}$.
   - Negation of `P_2` is literally the hypothesis of `lem:b2`(c).

3. **Event `P_3` at $w = 4$ (lines 570–586):**
   - Hypothesis 2 (line 501) adds $n < Q(D + 1)L$.
   - If $M$ is constant on each group $\eta$ ($M(\eta, j) = m_\eta$), $n_3 = \sum_\eta g_\eta m_\eta \ge 1$ forces $\sum_\eta m_\eta \ge 1$, and all summands in the representation of $n$ are in $\N$ (nonnegative), so $Q \sum_\eta m_\eta \kappa_\eta \le n < Q(D + 1)L$.
   - Every $\kappa_\eta \ge (D - \frac{1}{2})L$, so $\sum_\eta m_\eta \ge 2$ gives $Q \sum_\eta m_\eta \kappa_\eta \ge Q(2D - 1)L = 127 Q L \ge 65 Q L = Q(D + 1)L > n$, a contradiction (note this works for all $D \ge 2$). Thus $\sum_\eta m_\eta = 1$, leaving a single group $\eta_0$ used once and $n_1 + n_2 = w + 2 - g_0$ remaining summands in $(O \cup Q X_s) \setminus \{b\}$ summing to $n - Q\kappa_0$, contradicting `(R4)`.
   - The non-constant case uses `(N8)` to bound $\PP(P_3) \le \frac{1}{8}$, and $\frac{1}{16} + \frac{1}{8} + \frac{1}{8} = \frac{5}{16} < 1$.

---

### Check 3: Stage (`prop:stage`, `lem:R4`, `lem:R5`, `lem:cover`) and assembly (`sec:assembly`)

1. **Verification of `(R5)` (`lem:R5`, lines 752–764):**
   - Type $1'$ groups have $g = w - 2 = 2$ and $\kappa = \kappa_1'(c)$ ($c \in O_{\mathrm{ext}}'$), so $Q\kappa = n_b - (b + c + h_1^* + h_2^*)$.
   - Case $s, s' \in O_{\mathrm{ext}}$: $s + s' \le 2 h_{\max} < Q L < (D - \frac{1}{2})Q L \le Q\kappa$ by `\eqref{eq:m}` ($L \ge 8(w+2) h_{\max}$).
   - Case $s = Q z \in Q(X_1 \cup X_2)$, $s' \in O_{\mathrm{ext}}$: $Q z + (b + c + h_1^* + h_2^* + s') = n_b$. Using $0 \in O \subseteq O_{\mathrm{ext}}$, $b + c + h_1^* + h_2^* + s' \in 5 O_{\mathrm{ext}} \subseteq (w + 2) O_{\mathrm{ext}}$ ($w + 2 = 6$). So $z \in T_{\mathrm{stage}}$, contradicting $\FF(H, T_{\mathrm{stage}} \cup F, X_1 \cup X_2)$ since $1 < w = 4$.
   - Case $s = Q z$, $s' = Q z'$ with $z, z' \in X_1 \cup X_2$: $Q(z + z') + (b + c + h_1^* + h_2^*) = n_b$, with $b + c + h_1^* + h_2^* \in 4 O_{\mathrm{ext}} \subseteq (w + 2) O_{\mathrm{ext}}$, so $z + z' \in T_{\mathrm{stage}}$, contradicting $\FF$ since $2 < w = 4$.
   - Note on $O_{\mathrm{ext}} \cap Q(X_1 \cup X_2)$: handled explicitly on line 763 (every case leads to a contradiction anyway).

2. **Verification of `(R4)` (`lem:R4`, lines 708–750):**
   - At $w = 4$, Type $1'$ equations have $w + 2 - (w - 2) = 4$ terms $f_1 + f_2 + f_3 + f_4 = b + c + h_1^* + h_2^*$.
   - In Case I, both sides have $\le 4$ elements of $(O \cup Q X_1^{\le m_0}) \cup \Heads$, and head spacing $> 6$ handles $r = 4$ cleanly via `lem:lac`; `lem:b2`(a) handles zeros and repeated terms.
   - In Case II, `(IIa)` has $y = z$ and `(IIb)`–`(IIc)` have $y = z_1 + z$, always $1$ or $2 < w = 4$ terms in $X_1 \cup X_2$ with $Q z \le Q y$ and $Q z > 2v$ (from `\eqref{eq:qz2v}`). In subcase 2 (largest uncancelled head $h^*$ on $\Sigma_{\mathrm{LHS}, O_{\mathrm{ext}}}$), every remaining term on $\Sigma_{\mathrm{RHS}}$ is strictly smaller than $h^*$ and hence at most $h^*/6$ by head spacing, giving $\le 4(h^*/6) - h^* = -h^*/3 < 0$, contradicting $Q y > 0$. In subcase 3, $\Sigma_{\mathrm{RHS}} - \Sigma_{\mathrm{LHS}, O_{\mathrm{ext}}} \ge h^*/3 > 2 w Q \hi(m_0)$ puts $y \in F$ (matching `(F1)`–`(F3)` identically), contradicting $\FF(H, T_{\mathrm{stage}} \cup F, X_1 \cup X_2)$.

3. **Downstream invariants and propagation of phase changes:**
   - Every invocation of `prop:low` and `prop:lev` checks:
     - $0 \in \Old$: `O \subseteq \Old` throughout, and `0 \in O` by `(S1)`.
     - $Q G_0 \subseteq \Old$ and $\FF$: checked at each call (`X_1^{\le m_0}` on line 631 with `G_0 = \emptyset`, `X_1^{> m_0}` on line 679 with `G_0 = X_1^{\le m_0}`, `X_2` on line 689 with `G = X_1`, `X_3` on line 771 with `G_0 = \emptyset`, initial `s_0` on line 828 with `G_0 = \emptyset`).
     - $B_2$ and $\Bsh$: `O \cup Q X_1^{\le m_0}` is $B_2$ from `prop:low`, then $\Heads$ are inserted lacunarily over $B_0 = O \cup Q X_1^{\le m_0}$ ($> 6\max$), keeping $O_{\mathrm{ext}} \cup Q X_1^{\le m_0}$ a $B_2$ set (`prop:stage`, item 2, line 651), and $\Bsh(O_{\mathrm{ext}}, \Pc)$ holds via `lem:lac` ($r = 3$, factor $6 > 3$, line 653). Next, `X_1^{> m_0}` and `X_2` run with $\Pc_{\mathrm{sh}} = \emptyset$ and maintain $B_2$ for `O_{\mathrm{ext}} \cup Q X_1` and $S_2$; $\Pc$ is only used up to Lemma `lem:cover` via $\Bsh(O_{\mathrm{ext}}, \Pc)$ (line 797), after which $\Old_3 = S_3 \cup \Tr$ switches to the fresh $\Pc^+$ built by `lem:tr`. Both `X_3` and the initial state `s_0` maintain $B_2$ and $\Bsh(\cdot, \Pc^+)$ / $\Bsh(\cdot, \Pc_0)$ via `lem:filter` inside `prop:phase`.
     - Level size bounds: all base-$512$ / base-$256$ bounds (`2|\Old| \le 512^i`, `4|\Old| \le 512^{i_a}`, `|X| \le A_1 \cdot 256^i`, `A_2 \cdot 256^i`) are updated cleanly and uniformly to base-$2048$ / base-$1024$ across `(S8)`, `prop:lev`, `prop:low`, `prop:stage`, `sec:assembly`, and Appendix `rem:const`.
     - Planting call (`line 766`): passes `0 \in O_{\mathrm{ext}}` and `n_b = Q D L + b < Q(D + 1)L`, plus `lem:trap`, `lem:R4`, `lem:R5`.
     - Coverage (`lem:cover`, lines 777–799): `(w - 2) + 3 = 5 = k` terms for Type $1'$ in `(F4)`, and `(F2)` with $c = b$ holds since `4b < 4Q \le \frac{4}{3} Q \lo(i_a) \le v` (`\lo(i_a) \ge 3`).
     - Assembly (`sec:assembly`, lines 825–877): $|\Tr_0| \le 2046$ (`= 2046` by the proof of `lem:tr`), $|\Old_0| = 2048$, $4|\Old_0| = 8192 \le 2048^{i_{\mathrm{start}}}$, and Cantor pairing serves every nonzero $a \in A$.

---

### Check 4: Appendix `rem:const` inequalities for all $i \ge 100$

All inequalities in Appendix `rem:const` (`order5-proof.tex:903-1003`) were verified **for every integer $i \ge i_0 = 100$**:
1. **Analytically by hand** (confirming every algebraic reduction in lines 912–1003):
   - `(N1)`: With $w K = 4\nu^{10} \le \nu^{11}$ ($\nu \ge 2^{100} \ge 4$), $o + w K \le 2\nu^{11}$, $1 + \sigma \le \nu/C_1$, LHS $\le 32 \cdot 5 \cdot 4 \cdot 8 \cdot \nu^{75}/C_1 = 5120\,\nu^{75}/C_1$. Since $5120 \cdot 1024 = 5242880 < 2^{23} < 2^{100} = C_1$, LHS $< \nu^{75}/1024 \le \nu^{76}/1024 = E^2$.
   - `(N2)`: $32 N D_E = 1024\,\nu^{30} = 2^{10}\nu^{30} < \nu^{31} < \nu^{38}$ (since $\nu \ge 2^{100}$).
   - `(N3)`: $128(N E + N^2(E/512 + 1)) = \frac{1}{4}N^2 E + 128 N E + 128 N^2 \le \frac{3}{4} N^2 E < N^2 E$ using $N > 512$ and $E > 512$.
   - `(N4)`: $32\nu\hi(i) = 2^{43}\nu^{39} < C_1\nu^{39} \le \nu^{40} = K^w$.
   - `(N5), (N6)`: $g + wK + 1 \le 317\nu^{10} < 2^9 \nu^{10}$, LHS $< 2^{34}\nu^{72}/C_1 < 2^{-10}\nu^{72} \le E^2$ (using $2^{44} < 2^{100}$).
   - `(N7)`: $C_1(1 + o)^6(1 + \kappa)^4 \le \nu$ gives $o, \kappa < \nu \le K$; $(o + x + 3\kappa + 1) \le 317 K < 2^9 \nu^{10}$, $64 \cdot 3 \cdot 4 \cdot 3 \kappa = 2304\kappa < 2^{12}\nu$, LHS $< 2^{39}\nu^{31} < C_1\nu^{31} \le \nu^{32} < \nu^{38} = \lo(i)$.
   - `(N8)`: $(w - 1)\kappa + 1 = 3\kappa + 1 \le 3(\kappa + 1)$, $(x + 1) \le 313\nu^{10} < 2^9\nu^{10}$, LHS $\le 192 \cdot 81 \cdot 2^{27}\nu^{31}/C_1 = 15552 \cdot 2^{27}\nu^{31}/C_1 < 2^{41}\nu^{31}/C_1 < 2^{42}\nu^{31}/C_1 < \nu^{31} < \lo(i)$ (using $15552 < 2^{14}$).
   - `(St1)(i)–(vi)`: $8 A_2 = 2496 < 2^{12} < C_1 \le 2^j$ for $j \ge i_0$, so $A_2 < 2^{j-3}$, $4 A_1 = 2 A_2 < 1023 \cdot 2^j$, $4 A_2 \le 2^{j-1}$; every term sum in `(iii)–(vi)` checks out cleanly (note in `(vi)`, $i_b \ge i_0 + 10 = 110$, so $8192 = 2^{13} < \frac{1}{2}\cdot 2048^{110}$ trivially).
   - `(St2)`: $64(\frac{3}{2}o + \frac{9}{4}o^2) \le 240 o^2 \le 15 \cdot 2048^{2i_a} < 2^{4 + 22 i_a} < 2^{38 i_a} = \lo(i_a)$ ($16 i_a \ge 1600 > 4$).
   - `(St3)`: Let $j + 1$ be minimal with $3 Q \hi(i_2) < 4 q \lo(t)$; since $4 q \le i_2 < 2^{i_2} \le \lo(i_2) < 3 Q \hi(i_2)$, $t = 0$ fails and $j \in \N$. Minimality gives $4 q \lo(j) \le 3 Q \hi(i_2) < 4 q \Lambda \lo(j) \le 6 \Lambda q \lo(j)$ and $\lo(i_2) < 2 q \lo(j)$ (since $\frac{4}{3} < 2$). For $\delta = i_2 - j \ge 1$, $2048^\delta = 2^{11\delta} < 2^{38\delta} = \Lambda^\delta = \lo(i_2)/\lo(j) < 2 q$, so $2048^{i_2} \le 2 q \cdot 2048^j$ universally. Then $4 q \le d < 2048^d$ and $16 A_2 q \le d < i_2 < 2^{i_2}$ yield $4(e + x) \cdot 4 q \le 2 \cdot 2048^{i_2} \le 4 q \cdot 2048^j$. Finally $j < i_0$ forces $c' = i_2 - j > m + 2 + d - i_0 > d \ge 16 A_2 q > 2 q$, contradicting $c' < 2048^{c'} \le 2 q$.
   - `(a)–(d)`: $2^{38(i+1)} < 2^{39i} \iff 38 < i$ (holds for $i \ge 100$); $16 \cdot 65 = 1040 < 2^{38}$; $4 \cdot 1024 = 4096 \le 3 \cdot 2^{38}$ and $2^{38i}/12 > 8$; $8192 < 2048^{110}$.

2. **Via an independent exact-integer `python3` verification script:**
   - Checked exact integer values of `(N1)–(N6)`, extreme corners + exponential grids of `(o, \kappa)` for `(N7)`–`(N8)`, `P_1`, `prop:lev` size/phase counts, planting `J` interval length, `(St1)(i)–(ii)` across $i \in [100, 164]$, `(St1)(iii)–(vi)`, `(St2)`, and `(a)–(d)` across nested parameter ranges, and `(St3)` both with full giant integers (`q \in \{1, 2, 3\}`) and exact integer bit-shift arithmetic for large `(Q, q)` pairs up to `(2^{5000}, 2^{3000})`. All checks passed with exit code `0`.
   - Compared *afterwards* with `conjectures/erdos-881-order-5/check_ineq_w4.py`: `check_ineq_w4.py` only tests 4 sampled values $i \in \{100, 101, 107, 300\}$ and omits explicit checks for `(St1)(iii)–(v)`, `(St2)`, `(St3)`, `(a)`, and `(d)` (it also tests `(o + w*K + 1)**3` in `(N1)` whereas `order5-proof.tex:915` writes `(o + w K)^3`; both satisfy the inequality). Our independent proof and script fill those gaps.

---

## 3. Audit of `Erdos881Low/` for silent `5 ≤ w` (`hw`) assumptions

I searched all 16 Lean files in `erdos-881/lean-lower/Erdos881Low/` for `5 ≤ w`, `4 ≤ w`, `3 ≤ w`, `2 < w`, `w - 2`, and `w - 3`, and inspected all downstream files (`Phase.lean`, `Level.lean`, `Run.lean`, `Plant.lean`, `StagePrep.lean`, `StageHeads.lean`, `StagePre.lean`, `StageR4.lean`, `StagePlant.lean`, `StageCover.lean`, `Stage.lean`, `Assembly.lean`, `Tools.lean`).

1. **Structural uses of `5 ≤ w` in `Erdos881Low/` (all replaced in `order5-proof.tex`):**
   - `Phase.lean:793, 1147` and `Params.lean:334, 414` (`P1pair` / `P1sh` first-moment $B_2$ test using `(w-4)β ≥ 7` via `ineq_N1`). Note `phase_abstract` itself only uses `1 ≤ w` (`hw1`, `Phase.lean:814`) outside the `n1` hypothesis.
   - `Plant.lean:494, 554–576, 1025` (`plant_bad2` uses `hg3 : 3 ≤ η.1.2` from `w - 2 ≥ 3`).
   - `Plant.lean:716, 911–934` (`plant_no_sum` uses `2 * (w - 2) > w` / `(w - 2) + (w - 2) > w`).

2. **Numeric-only uses of `hw : 5 ≤ w` in `Erdos881Low/`:**
   - `Params.lean` and `Params2.lean` (general-$w$ constant bounds),
   - `StagePrep.lean:71, 82, 103` (`isState_16Q_le_3v` only needs `4 ≤ lo w s.ia`, which holds trivially at $w = 4$ since $\lo(i_0) = 2^{3800}$),
   - `StageR4.lean:269` and `Stage.lean:18` (use `ineq_step_b`, Appendix `(b)`),
   - `Assembly.lean:119, 125` (use `ineq_step_c_1024` and `ineq_St1_vi`),
   - `Plant.lean:1029, 1098–1116` (use `ineq_step_c_plant` and `256*(w-1)*#Kc ≤ lo w i`).

3. **Surviving width inequalities in `Erdos881Low/` (all hold at $w = 4$):**
   - `Tools.lean:427`: `lac_cancel_factor5` / `lac_cancel_factor6` (for $r \le 4, 5$).
   - `Plant.lean:311–375`: `plant_elem_bounds`, `plant_last_bounds` (need `3 ≤ w`, `1 ≤ k₁ ≤ w - 2` i.e. `1 ≤ k₁ ≤ 2`, and `2 * (2 * D0) + 6 < 3 * (2 * D0 - 1)`, which holds for `D0 = 64`).
   - `Plant.lean:452`: `plant_bad1` (needs `0 < η.1.2 - 1`, i.e. $g \ge 2 \iff w \ge 4$).
   - `Plant.lean:628`: `plant_bad3` (needs $w \ge 2$).
   - `StageHeads.lean:101`: `2 ≤ w`.
   - `StageR4.lean:357, 420, 497, 518`: `1 < w` and `2 < w` for `{z}` and `{z1, z}` in `FF w` (`{z1, z}.card ≤ 2 < 4`).
   - `StagePlant.lean:213, 238, 266`: `w + 2 - (w - 2) = 4` (needs `2 ≤ w`).
   - `StageCover.lean:102`: `(w - 2) + 3 = w + 1` (needs `2 ≤ w`).
   - `Stage.lean:250, 258`: `2 ≤ 6 * w`, `1 ≤ w`.

**Conclusion of Check 5:** No hidden dependency on $w \ge 5$ exists anywhere in the construction or in `Erdos881Low/`.

---

## 4. Scope Disclosure

- **What I checked hardest:**
  1. The `P_c` event in `prop:phase`: whether `(c1)`–`(c3)` exhaust every way a label `z_o \in Z_{\mathrm{bad}}` can arise from `lem:filter`, whether `c - c'` signs in `(c3)` and `0 \in \Old` padding in `(c2)` preserve exact label multiplicities, whether `(C2)` linear independence holds without hidden degenerate cases (including `(c1)` and constant-on-`R` vectors via `|w t| \ge 4Q > 2Q`), and whether the union bound over witnesses + `U = \emptyset` edge case are rigorous.
  2. The deterministic case of `P_2` in `prop:plant` at $g = w - 2 = 2$: enumerating every possible distribution of slots in $(p, p')$ when `d = c - c'` is group-constant, confirming `p'` cannot reuse `\eta`, confirming `\eta \ne \eta'` holds even if `\Kc` could mix sizes, and checking `0 \in O` + `(R5)`.
  3. Complete verification of `lem:R5`, `lem:R4` at `w = 4`, downstream propagation of modified `prop:phase`/`prop:low` outputs through `sec:stage` and `sec:assembly`, all Appendix inequalities for all $i \ge 100$, and an exhaustive search of `Erdos881Low/` for every occurrence of `5 ≤ w` (`hw`).

- **What I did not check:**
  1. I did not write or run a Lean 4 formalization of the modified $w = 4$ proof against the Lean kernel.
  2. I did not compile `order5-proof.tex` with `pdflatex` to check LaTeX typesetting/cross-reference compilation.
  3. I accepted per the task scope that the upstream `Erdos881` / `Erdos881Low` infrastructure for $k \ge 6$ (`lower-orders-proof.tex`) is Lean-verified and sound, focusing my line-by-line audit on `order5-proof.tex`, its diff against `lower-orders-proof.tex`, all new/modified lemmas, and all `hw` dependencies in `Erdos881Low/`.

---

## 5. Final Probabilities

- **Probability that the theorem is true at $k = 5$:** **0.999**
- **Probability that this document proves it:** **0.99**
