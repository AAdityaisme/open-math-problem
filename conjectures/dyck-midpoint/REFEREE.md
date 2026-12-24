# Referee Report: `dyck-midpoint` (OEIS A112412 & A132889)

Reviewed files:
- `RESULT.md`
- `PROOF.md`
- `DyckMidpoint.lean` (SHA-256 verified against `DyckMidpoint-full.log`: `32e0214e321bd0dad858c6832184afb8a310976637d34b2ecfd6f9c3d9d475d2`; no `sorry`, no `native_decide`, only standard axioms `[propext, Classical.choice, Quot.sound]`)
- `check_counts.py` (executed; passes for $n \le 10$ on A112412 and $n \le 7$ on A132889)

Sources verified directly from OEIS (`fmt=text`):
- **A112412** (offset `0,3`; last edited Jan 21 2025):
  - Name: *Number of Dyck paths of semilength n for which the number of ascents of length 1 is equal to the number of descents of length 1.*
  - Comment (David Scambler, Aug 08 2012): *Apparently: Number of Dyck n-paths with equal numbers of peaks to the left and to the right of the midpoint (ordinate x=n).*
- **A132889** (offset `1,2`; last edited Jul 24 2022):
  - Name: *Sum of the lengths of the longest increasing subsequence over all 321-avoiding permutations of [n].*
  - Comment (David Scambler, Aug 08 2012): *Apparently: Summed over all Dyck (n+1)-paths, the number of ascents of length 1 to the right of the midpoint (ordinate x=n+1).*

---

## 1. Statement Fidelity (Lean vs. OEIS & Scambler's Comments)

Both Lean statements match the OEIS definitions and Scambler's Aug 08 2012 comments **exactly**.

### A112412 (`A112412_midpoint`, `equidistributed`)
- **Objects:** `DyckPath n := {p : DyckWord // p.semilength = n}` (line 20) represents Dyck $n$-paths of length $2n$ for all $n \ge 0$, matching OEIS offset $0$ ($a(0) = 1$, $a(1) = 1$, $a(2) = 2$, $a(3) = 5$, $a(4) = 12, \dots$).
- **Short ascents/descents:** `IsShortRun s l i` (line 23) checks `l[i]? = some s ∧ (i = 0 ∨ l[i - 1]? ≠ some s) ∧ l[i + 1]? ≠ some s`, i.e., a maximal contiguous run of `U` (resp. `D`) of length $1$. Verified against OEIS `%e` counterexamples at $n = 4$ (`UUDUUDDD` has $0$ short ascents and $1$ short descent; `UUUDDUDD` has $1$ and $0$).
- **Peaks around the midpoint:** Step $i$ (0-indexed) runs from $x = i$ to $x = i + 1$. `IsPeakAt l x` (line 34) is `0 < x ∧ l[x - 1]? = some U ∧ l[x]? = some D`, i.e., a peak at abscissa $x \in \{1, \dots, 2n-1\}$. (Scambler's parenthetical "ordinate $x = n$" means abscissa $x = n$.) `peaksLeft n l` counts $x \in \text{range } n$ ($1 \le x < n$) and `peaksRight n l` counts $x \in \text{Ioo } n (2n)$ ($n < x < 2n$). A peak at $x = n$ counts on neither side, matching "to the left and to the right of the midpoint ($x = n$)".
- **Main theorem:** `A112412_midpoint (n : ℕ)` (lines 811–814) is the exact $d = 0$ case of `equidistributed (n : ℕ) (d : ℤ)` (lines 796–808), proved for all $n \ge 0$ and all $d \in \mathbb{Z}$.

### A132889 (`A132889_midpoint`, `A132889_formula`)
- **321-avoiders and LIS:** `Avoids321` (line 1756) forbids $i < j < k$ with $\pi(i) > \pi(j) > \pi(k)$ on `Equiv.Perm (Fin n)`. `lis π` (line 1761) takes the supremum of `#s` over `Finset (Fin n)` on which `π` is strictly monotone (`StrictMonoOn π s`). Exact match.
- **Short ascents right of midpoint:** `shortAscentsFrom (n + 1) l` (line 820) counts short `U`-runs starting at index $i \ge n + 1$ in a Dyck $(n+1)$-path (length $2n + 2$, midpoint $x = n + 1$). A length-1 ascent at index $i$ occupies $[i, i+1]$ and never straddles $x = n+1$; it lies in the right half $[n+1, 2n+2]$ iff $i \ge n + 1$. Checking $n = 1$ (`UUDD`, `UDUD`, midpoint $x = 2$): the unique short ascent in the right half is step $i = 2$ (from $x = 2$ to $x = 3$) in `UDUD`, giving count $1 = a(1)$.
- **Indexing and offset:** OEIS A132889 has offset $1$ ($n \ge 1$). `A132889_midpoint (n : ℕ)` (lines 1906–1908) holds for all $n \ge 0$ (both sides are $0$ at $n = 0$), strictly covering all OEIS indices. `A132889_formula` (lines 1913–1915) proves the cleared-denominator form of Deutsch's `%F` formula, with `2 * k + 1 - n` free of `ℕ`-underflow on $k \in [\lfloor (n+1)/2 \rfloor, n]$.

---

## 2. Step-by-Step Verification of the A112412 Proof

Every mathematical step in `PROOF.md` Section 1 (and its formalization in `DyckMidpoint.lean` lines 43–815) is **correct**.

1. **Reduction to $\sigma\tau = 1$ and quadratic (Q):** Taking $\sigma = t, \tau = t^{-1}$ in $\mathbb{Z}[t, t^{-1}]$ gives $\sigma^{\text{stat}_1}\tau^{\text{stat}_2} = t^{\text{stat}_1 - \text{stat}_2}$, so equality of the power series in $\mathbb{Z}[t, t^{-1}][[z]]$ gives equidistribution of the difference for all $(n, d)$. Setting $s = 2 - \sigma - \tau$, equation (Q),
   $$(1 - s z^2) G = 1 + (z - s z^2 + s z^3) G^2,$$
   matches the specialization $t s_{\text{OEIS}} = 1$ of Deutsch's trivariate equation in OEIS A112412 (`%F`).
2. **Short-runs side:** Under first-return decomposition $p = UqDr$, no run crosses the $D|U$ boundary between $UqD$ and $r$, so $w(p) = w(UqD) w(r)$ and $G = 1 + zWG$. For $q = \emptyset$, $w(UD) = \sigma\tau = 1$. For $q \ne \emptyset$, wrapping $q \mapsto UqD$ removes one short ascent iff $q$ starts with $UD$ (multiplying by $\sigma^{-1} = \tau$) and one short descent iff $q$ ends with $UD$ (multiplying by $\tau^{-1} = \sigma$), including the overlap case $q = UD$ where both are removed (multiplying by $(\sigma\tau)^{-1} = 1$). Inclusion–exclusion on the two indicators yields
   $$W = G + (\tau - 1)A + (\sigma - 1)B + s K,$$
   since $1 + (\tau - 1) + (\sigma - 1) + s = 1$. From $p = UqDr$:
   - $p$ starts with $UD \iff q = \emptyset$, so $A = zG$.
   - $p$ ends with $UD \iff (r \ne \emptyset \text{ ends with } UD) \lor (q = r = \emptyset)$, so $B = zWB + z$; eliminating $W$ via $G = 1 + zWG$ (or using path-reversal symmetry $G(\sigma,\tau) = G(\tau,\sigma)$) yields $B = zG$.
   - $p$ starts and ends with $UD \iff q = \emptyset$ and ($r = \emptyset$ or $r$ ends with $UD$), so $K = zB + z = z^2 G + z$.
   Eliminating $A, B, K, W$ yields $W = (1 - sz + sz^2)G + sz$, and substituting into $G = 1 + zWG$ gives (Q) with all signs verified.
3. **Transfer operator and Chebyshev factorization:** For $T(L, k)(h)$, splitting off the first step gives:
   - First step $D$ (for $h \ge 1$): no peak at $x = 1$, contributing $T(L+1, k-1)(h-1)$.
   - First step $U$: contributes $T(L+1, k-1)(h+1)$ plus a correction $(\theta - 1)$ whenever the second step is $D$; since $h + 1 \ge 1$, the remaining $L$ steps from $h$ to $0$ are unrestricted nonnegative paths, contributing $(\theta - 1) T(L, k-2)(h)$ with $\theta = \sigma, 1, \tau$ for $k > 1, k = 1, k \le 0$.
   With $a = 1 - \sigma$, $b = 1 - \tau$, base cases $T(0, k) = e_0$ and $T(1, k) = H e_0$, and $T(L, k) = T(L, 0)$ for $k \le 0$ (handled in Lean via truncated subtraction on `ℕ`), induction gives $T(m, 0) = g_m(H) e_0$, then $T(1 + m, 1) = H g_m(H) e_0 = f_1(H) g_m(H) e_0$, and finally $T(k + m, k) = f_k(H) g_m(H) e_0$. At $k = m = n$ and $h = 0$, this is $(f_n(H) g_n(H) e_0)(0)$.
4. **Product recurrence and linear system (L):** The characteristic roots of $f_n$ and $g_n$ satisfy $\alpha_1 + \alpha_2 = x$, $\alpha_1 \alpha_2 = a$ and $\beta_1 + \beta_2 = x$, $\beta_1 \beta_2 = b$. The elementary symmetric polynomials of $\{\alpha_i \beta_j\}$ are $e_1 = x^2$, $e_2 = (a + b)x^2 - 2ab$, $e_3 = ab x^2$, $e_4 = a^2 b^2$, confirming
   $$P_{n+4} = x^2 P_{n+3} - (a + b)x^2 P_{n+2} + 2ab P_{n+2} + ab x^2 P_{n+1} - a^2 b^2 P_n.$$
   Direct verification of $P_0 = 1$, $P_1 = x^2$, $P_2 = x^4 - (a+b)x^2 + ab$, $P_3 = x^6 - 2(a+b)x^4 + 4ab x^2$ shows that the boundary residuals for $z^0, z^1, z^2, z^3$ are $1, 0, -ab, 0$, yielding
   $$(1 - ab z^2)^2 F = (z - (a + b) z^2 + ab z^3) H^2 F + (1 - ab z^2) e_0.$$
   When $\sigma\tau = 1$, the key collapse $a + b = 2 - \sigma - \tau = (1-\sigma)(1-\tau) = ab = s$ produces equation (L) exactly.
5. **Uniqueness and geometric solution:** Any difference $D$ of two solutions satisfies $(1 - s z^2)^2 D = (z - s z^2 + s z^3) H^2 D$; induction on $n$ shows $z^n \mid D(h)$ for all $n, h$, so $D = 0$. Setting $r = (1 - s z^2) G - 1 = (z - s z^2 + s z^3) G^2 \in z R[[z]]$ and $F_{\text{geo}}(2j) = G r^j$, $F_{\text{geo}}(2j+1) = 0$:
   - $(HF_{\text{geo}})(2j) = 0$ and $(HF_{\text{geo}})(2j+1) = G r^j(1 + r)$.
   - For odd $h = 2j+1$, $(H^2 F_{\text{geo}})(2j+1) = 0$ and (L) reduces to $0 = 0$.
   - For $h = 2j$ ($j \ge 1$), $(H^2 F_{\text{geo}})(2j) = G r^{j-1}(1+r)^2 = G r^{j-1}(1 - s z^2)^2 G^2$, so the RHS of (L) is $(1 - s z^2)^2 G r^{j-1} \cdot r = (1 - s z^2)^2 F_{\text{geo}}(2j)$.
   - For $h = 0$, $(H^2 F_{\text{geo}})(0) = G(1 + r) = (1 - s z^2) G^2$, so (L) reduces to $(1 - s z^2) \times \text{(Q)}$.
   Hence $F = F_{\text{geo}}$ and $F(0) = G$.

*Minor expository notes (non-blocking):* In `PROOF.md` Section 1, $B = zG$ is stated without the one-line derivation ($B = zWB + z$ with $G = 1 + zWG$, or reversal symmetry), and $T(L, k-1), T(L, k-2)$ at $k = 0$ rely on the implicit convention $T(L, k) = T(L, 0)$ for $k \le 0$. Both are completely valid and fully handled in `DyckMidpoint.lean`.

---

## 3. Verification of the A132889 Proof & Derivation from DHW Theorem 4

The proof in `PROOF.md` Section 2 (and `DyckMidpoint.lean` lines 817–1916) is **correct**.

1. **Right side (deletion bijection):** A short ascent at index $i \ge n + 1$ in a Dyck $(n+1)$-path cannot have $i = 0$ (since $n + 1 \ge 1$) and cannot have $i = 2n + 1$ (since the last step of a nonempty Dyck path is $D$). Thus $j = i - 1$ satisfies $n \le j < 2n$ and steps $(j, j+1, j+2)$ form a factor $DUD$. Deleting the $UD$ after step $j$ preserves nonnegativity (height after step $j$ is $h_j - 1 \ge 0$, and $UD$ returns to $h_j - 1$), yielding a bijection between pairs $(p, j)$ ($p \in \mathcal{D}_{n+1}$, $p[j..j+2] = DUD$, $n \le j < 2n$) and pairs $(p', j)$ ($p' \in \mathcal{D}_n$, $p'[j] = D$, $n \le j < 2n$).
2. **Midpoint split:** For a Dyck $n$-path of midpoint height $h$, both halves are nonnegative $n$-step paths between heights $0$ and $h$ (counted by $B(n, h)$ each), and the second half goes from $h$ to $0$, so its down-step count is $d = (n + h)/2$. Summing over $h$ gives $\sum_{h=0}^n B(n, h)^2 (n + h)/2$.
3. **Left side vs. Deutsch–Hildebrand–Wilf (2003), Theorem 4:** Checked directly against arXiv:`math/0304126` (published in *Electron. J. Combin.* 9(2), 2003, #R12). Theorem 4 states that the number $a(n, k)$ of 321-avoiding permutations of $[n]$ with $\operatorname{LIS}(\pi) = k$ is
   $$a(n, k) = \left(\frac{2k - n + 1}{n + 1}\binom{n + 1}{k + 1}\right)^2 \quad \text{for } \lfloor (n+1)/2 \rfloor \le k \le n,$$
   proved via RSK (pairs of two-row standard Young tableaux of shape $(k, n-k)$) and the hook-length formula $B = \frac{2k - n + 1}{n + 1}\binom{n + 1}{n - k}$. Under the bijection $k = (n + h)/2 \iff h = 2k - n$ (for $h \equiv n \pmod 2$, $0 \le h \le n$), two-row SYTs of shape $(k, n-k)$ correspond bijectively to nonnegative $n$-step ballot paths from $0$ to $h$, so $B = B(n, h)$ and $\sum_{\pi \in S_n(321)} \operatorname{LIS}(\pi) = \sum_k k \, a(n, k) = \sum_h B(n, h)^2 (n + h)/2$.
4. **Lean formalization of two-row RSK:** Inspected lines 1138–1916 of `DyckMidpoint.lean`. The inductive insertion relation `Reach`, LIS invariance (`L_eq`, `L_word`, `lis_eq`), 321-avoidance characterization (`mid_iff`, `av`, `exists_reach`), uniqueness (`Reach.unique`), reverse-bumping fiber count (`fib_card`), and tableau count (`tab_card`) are cleanly structured and formally prove `sum_lis`, `A132889_midpoint`, and `A132889_formula` without relying on any external axiom or unproved theorem.

---

## 4. Literature & Prior-Proof Check

Searches were carried out across OEIS (entries A112412, A132889, A126217, A213600, A186031, A005043, and full-text searches for Scambler/midpoint/ascents/descents), arXiv API, and web/combinatorics literature (Deutsch, Callan, Elizalde, Adin–Roichman, Barnabei–Bonetti–Silimbani, Cheng–Elizalde–Kasraoui–Sagan, and exact sequence terms `6980, 22814, 75994` and `1987, 7455, 28268`).

**No prior published proof of either of Scambler's Aug 08 2012 comments was found.**

Closest published results:
- **E. Deutsch, A. J. Hildebrand, H. S. Wilf**, *Longest increasing subsequences in pattern-restricted permutations*, Electron. J. Combin. 9(2) (2003), #R12 (`arXiv:math/0304126`), Theorem 4: proves the LHS distribution $a(n, k)$ for A132889 (and A126217), but contains no Dyck-path midpoint or short-ascent interpretation.
- **OEIS A126217** (comment by D. Scambler, Nov 25 2010): already notes $T(n, k) = $ number of Dyck $n$-paths with midpoint height $2k - n$, which together with A132889's `Sum k * A126217(n, k)` gives the midpoint-height sum; however, the connection to short ascents right of the midpoint in Dyck $(n+1)$-paths (A132889's Aug 08 2012 comment) remained marked "Apparently".
- **OEIS A112412** (E. Deutsch, Dec 08 2005): already gives the trivariate generating function $g(t, s, z)$ for short ascents and short descents, whose $ts = 1$ specialization is `(Q)`, but has no proof of Scambler's midpoint-peaks comment.
- **R. M. Adin, Y. Roichman**, *Equidistribution and sign-balance on 321-avoiding permutations*, Sém. Lothar. Combin. 51 (2004), B51d (`arXiv:math/0304429`): uses the RSK-to-Dyck-path correspondence matching peaks left/right of the midpoint to descents of $\pi$ and $\pi^{-1}$ on $S_n(321)$, but studies last descent / last index / sign-balance rather than `peaksLeft - peaksRight` or short ascents/descents. *(Remark: combining Adin–Roichman's RSK correspondence with `equidistributed` here also yields the distribution of $\operatorname{des}(\pi) - \operatorname{des}(\pi^{-1})$ over $S_n(321)$.)*

---

## 5. Depth Assessment & Verdict

- **Depth of A112412 proof: Substantive.**
  The result is genuinely non-trivial: the *joint* distributions `(shortAscents, shortDescents)` and `(peaksLeft, peaksRight)` do **not** coincide (already at $n = 1$, $(1,1)$ vs. $(0,0)$), so equidistribution holds specifically for their difference ($\sigma\tau = 1$). While the short-runs quadratic `(Q)` is standard (and already implicit in Deutsch's 2005 OEIS formula), the midpoint-peaks side is a genuinely original multi-step proof: transfer-operator factorization into two rescaled Chebyshev families $f_k(H) g_m(H) e_0$, the 4th-order product recurrence collapsing via $a + b = ab = s$ under $\sigma\tau = 1$, and solving the resulting infinite-dimensional linear system `(L)` with a geometric ansatz $F(2j) = G r^j$ whose $h = 0$ boundary condition recovers `(Q)`. Moreover, it proves full equidistribution for every difference $d \in \mathbb{Z}$, not just $d = 0$.
- **Depth of A132889 proof: Light** (as candidly noted in `RESULT.md`). Given DHW Theorem 4, it is a short $DUD \mapsto D$ deletion bijection plus a midpoint split; the bulk of the Lean code is a clean, self-contained formalization of two-row RSK.

### Verdict: **ACCEPT**
