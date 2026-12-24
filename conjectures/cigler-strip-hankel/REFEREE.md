# Referee Report: `cigler-strip-hankel` (Cigler, arXiv:1501.04750v6, Conjectures 3.1 & 3.2)

Reviewed files: `PROOF.md`, `RESULT.md`, `CiglerStripHankel.lean`, `checks/`, against the source paper J. Cigler, *Some remarks and conjectures related to lattice paths in strips along the $x$-axis*, arXiv:1501.04750v6 (pp. 49–52).

## Summary

The core mathematical proof in `PROOF.md` is **sound, complete in its conceptual architecture, and substantive**. Every main mechanism—the residue derivation of $A_K(z)$, the rational representation $P_K/Q_K$, the Casoratian congruence, the Hankel duality $H_n(\mu) = H_M(\mu)H_{M-n}(\nu)$, the $x = 0$ dual-sequence extraction recovering $a(n,t)$ and interleaved Narayana polynomials $N_m(t)$, and the exponent bookkeeping—checks out both analytically and by independent exact rational verification.

However, `PROOF.md` contains three concrete write-up errors in Step 1 (an omitted $t^j$ prefactor, a false inequality $c \ge Kj-1$, and a sign-ambiguous remark on the residue at $\infty$), an unqualified $k=1$ ($K=2$) edge-case slip in Step 2, and stale script paths; and `CiglerStripHankel.lean` has a real definition bug in `nar 1` that makes its formalized `Statement` false. All are quick, localized repairs.

---

## 1. Source Verification & Exponent Correction

Checked directly against pages 49–52 of arXiv:1501.04750v6:

- **Exponent misprint confirmed.** On p. 50, Cigler himself first writes the $k \to \infty$ limit
  $$\det(a(i+j,t))_{i,j=0}^n = t^{\lfloor (n+1)^2/4 \rfloor},$$
  and then at the bottom of the same page writes "The same argument as above gives $d(n,2k,t) = d(n,2k+1,t) = t^{\lfloor (n+1)^2/2 \rfloor}$ for $n \le k$", repeating the `/2` misprint in Conjectures 3.1 (p. 51) and 3.2 (p. 52).
- **Hand verification for $n = 0, 1, 2$:** Using $a(0,t)=1$, $a(1,t)=1$, $a(2,t)=1+t$, $a(3,t)=1+2t$, $a(4,t)=1+4t+t^2$ (which agree with $a(n,K,t)$ for $n \le K$):
  - $n = 0$: $d(0,K,t) = 1 = t^0$.
  - $n = 1$ ($k \ge 1$): $d(1,K,t) = \det\binom{1\;\; 1}{1\;\; 1+t} = t = t^1$. Here $\lfloor 2^2/4 \rfloor = 1$, whereas $\lfloor 2^2/2 \rfloor = 2$ fails.
  - $n = 2$ ($k \ge 2$): $d(2,K,t) = \det\begin{pmatrix}1&1&1+t\\1&1+t&1+2t\\1+t&1+2t&1+4t+t^2\end{pmatrix} = \det\begin{pmatrix}t&t\\t&2t\end{pmatrix} = t^2$. Here $\lfloor 3^2/4 \rfloor = 2$, whereas $\lfloor 3^2/2 \rfloor = 4$ fails.
- **Gap formulas (3.3) and (3.4) match source verbatim:**
  - (3.3) (p. 51): $d(k+r, 2k, t) = t^{k+r}(t-1)^{r^2} D(2r, k-2-r)$ for $1 \le r \le k-1$.
  - (3.4) (p. 52): $d(k+r, 2k+1, t) = t^{k+r}(t-1)^{r^2} D_N(r, \lfloor (k-2-r)/2 \rfloor) D_N(r+1, \lfloor (k-3-r)/2 \rfloor)$ for $1 \le r \le k-1$, with Cigler's Narayana convention $N_0=1$, $N_1=t$, $N_2=t(1+t)$, $N_3=t(1+3t+t^2)$, matching $N_n(t) = \sum_{k=1}^n \frac{1}{n}\binom{n}{k}\binom{n}{k-1} t^k$.
  - Also verified Cigler's printed tables of $w(8), w(10), w(9), w(11), w(13)$ (pp. 51–52) against direct computation at $t=2,3$: all match identically.

---

## 2. Step-by-Step Audit of `PROOF.md`

### Step 1: Generating function (Lemma 1)
- **Setup:** $\sigma + 1/\sigma = 1/z + (1-t)z$ and $(1-z\sigma)(1-z/\sigma) = tz^2$ are exact.
- **Index map & bivariate g.f.:** With $e = (K-2)j$, $\alpha = \lfloor(n+e)/2\rfloor$, $\beta = \lfloor(n+1-e)/2\rfloor$, we have $\alpha+\beta=n$ and $\alpha-\beta = e-\varepsilon$ ($\varepsilon \in \{0,1\}$), giving a bijection between $n \ge 0$ (with $\alpha,\beta \ge 0$) and $\{(\alpha,\beta) \in \mathbb{Z}_{\ge 0}^2 : \alpha-\beta \in \{e, e-1\}\}$. Substitutions $i=\ell-j$ ($j \ge 0$) and $i=\ell+j$ ($j < 0$) yield $T_j = t^j F(\alpha,\beta,2j)$ and $T_{-j} = t^j F(\beta,\alpha,2j)$ ($j \ge 1$). The bivariate g.f. $(v/(1-v))^d/((1-u)(1-v)-tuv)$ is exact, and setting $u=zs, v=z/s$ gives $\Phi(s) = -(z/(s-z))^{2j} s / (z(s-\sigma)(s-1/\sigma))$.
- **Residue calculation:** For fixed $t \in (0,1)$ and small $z > 0$, all series converge absolutely on $|s|=1$, poles $s=0,z,\sigma$ lie inside and $1/\sigma$ outside, and $\Phi(s)s^{-c-1} \sim -z^{2j-1} s^{-(c+2j+2)}$ as $s \to \infty$, so $\operatorname{Res}_{s=\infty} = 0$ precisely when $c+2j \ge 0$. Then:
  - For $j \ge 1$: $c \in \{e, e-1\}$, so $c+2j \ge (K-2)j - 1 + 2j = Kj - 1 \ge 1 > 0$ (for all $K \ge 2$). Restoring the $t^j$ factor gives
    $$G_j = t^j \frac{z^{2j-1}(\sigma^e + \sigma^{e-1})}{(1/\sigma - z)^{2j}(1/\sigma - \sigma)} = \frac{w^j}{z(1-\sigma)}, \qquad G_{-j} = \frac{w^j \sigma}{z(1-\sigma)},$$
    hence $G_j + G_{-j} = w^j(1+\sigma)/(z(1-\sigma))$.
  - For $j = 0$: $[s^0]\Phi_0 = \frac{\sigma}{z(1-\sigma^2)}$, while for $c = -1$, $\Phi_0(s) = -z^{-1}s^{-1} + O(s^{-2})$ at $\infty$ gives $\operatorname{Res}_{s=\infty}\Phi_0(s)\,ds = +1/z$, hence $[s^{-1}]\Phi_0 = -\operatorname{Res}_{1/\sigma}\Phi_0 - \operatorname{Res}_\infty\Phi_0 = \frac{1}{z(1-\sigma^2)} - \frac{1}{z} = \frac{\sigma^2}{z(1-\sigma^2)}$. Summing yields $\frac{\sigma}{z(1-\sigma)}$.
  - Summing $\sum_{j \ge 1}(-w)^j = -w/(1+w)$ yields $A_K(z) = (\sigma - w)/(z(1-\sigma)(1+w))$. For $t \in (0,1)$ and small $z > 0$, $T_j(n) z^n \ge 0$ and $\sum_j G_j(z) = (\sigma+w)/(z(1-\sigma)(1-w)) < \infty$, justifying the $\sum_n$/$\sum_j$ interchange by Fubini.
  - $w = O(z^{K+2})$ implies $A_K(z) - \sigma/(z(1-\sigma)) = O(z^{K+1})$, so $a(n,K,t) = a(n,t)$ for $n \le K$. (Direct check also holds: $j \ge 1$ requires $n \ge (K+2)j - 1 \ge K+1$ and $j \le -1$ requires $n \ge (K+2)|j| \ge K+2$.)
- **Write-up issues to fix in Step 1:**
  1. Line 37 omits the factor $t^j$: $\sum_n T_j(n) z^n$ is **$t^j$ times** the sum of $[s^e]\Phi$ and $[s^{e-1}]\Phi$.
  2. Line 40 states `(true here, c ≥ Kj − 1 ≥ 0)`, which is false (e.g. $K=4, j=1$ has $c=1 < 3$; $K=2, j=1$ has $c=-1 < 0$). It should read **`c + 2j ≥ Kj − 1 ≥ 1 > 0`**.
  3. Line 43 says `(the s^{−1} coefficient picks up the residue 1/z at ∞)`, which obscures the sign; better: `−Res_{s=∞} Φ_0 = −1/z`, yielding $[s^{-1}]\Phi_0 = \frac{1}{z(1-\sigma^2)} - \frac{1}{z} = \frac{\sigma^2}{z(1-\sigma^2)}$.
  4. Worth adding half a sentence noting $t \in (0,1), z \in (0,\varepsilon)$ justifies interchanging $\sum_n$ and $\sum_j$ (nonnegative terms, convergent sum).

### Step 2: Rational form $P_K/Q_K$ and key congruence (Lemmas 2 & 3)
- **Degrees & $P_K/Q_K$:** $E_m$ is monic of degree $2m$ in $x$, so $Q_K$ is monic of degree $M = 2k$ and $\deg P_K = 2k-1$ in both parities and for $K=2$.
- **Lemma 2:** Substituting $w = \sigma^{K-1}(\sigma-z)/(1-z\sigma)$ gives $f/(1+f) = \sigma\Phi_{K-2}/\Phi_K$. The recurrence for $g_m = \sigma^{-m}\Phi_{2m+1}$ and base checks $m=0,1$ rigorously yield $E_m = x^{m-1}\sigma^{-m}\Phi_{2m+1}/(1-\sigma^2)$ and $E_m + x E_{m-1} = x^{m-1}\sigma^{-m}\Phi_{2m}/(1-\sigma)$ ($m \ge 1$), which match $P_K/(P_K+Q_K) = \sigma\Phi_{K-2}/\Phi_K$ in both parities ($k \ge 1$ odd, $k \ge 2$ even).
- **Part 2:** $Q_K f = P_K \in \mathbb{K}[x]$ gives $\sum_{i=0}^M q_i \mu_{m+i} = 0$ for all $m \ge 0$ with $q_M = 1$, forcing linear dependence of columns $0,\dots,M$ whenever $n \ge 2k$. Completely rigorous.
- **Lemma 3:** Casoratian $E_m^2 - E_{m+1}E_{m-1} = t X^{m-1}$ ($m \ge 1$) and both reductions to $P_K \cdot x Q_{2k-1} = t x^{2k-2} + x^2 E_{k-2} Q_K$ ($k \ge 2$) are exact (and machine-checked in Lean). Since $Q_K(0) = E_k(0) = -t(1-t)^{k-1} \ne 0$ for $k \ge 2$, $x$ is a unit mod $Q_K$, so $\gcd(P_K, Q_K) = 1$.
- **Write-up issues to fix in Step 2:**
  5. Line 58 claims `Q_K(0) = E_k(0) = −t(1−t)^{k−1} ≠ 0` without excluding $K = 2$ ($k = 1$), where $Q_2(0) = -(1+t) \ne E_1(0) = -t$. Restrict that equality to $K \ge 3$ (noting $Q_2(0) = -(1+t) \ne 0$ separately).
  6. Lemma 2's proof uses $E_{k-1} + x E_{k-2}$ ($k \ge 2$) in the even case; add one line verifying $K = 2$ directly ($\Phi_0 = (x+1)(1-\sigma)$, $\Phi_2/(\sigma(1-\sigma)) = X+x-t$, giving $P_2 = x+1, Q_2 = X-1-t$). Also explicitly note at the start of Step 4 that $k \ge 2$ is assumed from there on (since $k = 1$ has no gap $1 \le r \le k-1$ and Parts 1–2 are already proved).

### Step 3: Hankel duality (Lemma 4)
- Checked every detail, including signs and boundary cases $n = 0, M$:
  - $\ell(g) = [x^{-1}](g/Q)$ is well defined on $V = \mathbb{K}[x]/(Q)$, with $\ell(x^s) = \delta_{s,M-1}$ for $0 \le s \le M-1$.
  - $B(g,h) = \ell(Pgh)$ has Gram matrix $G = (\mu_{i+j})_{0 \le i,j < M}$, nondegenerate because $\gcd(P,Q)=1$.
  - The $B$-dual basis $(f_j)$ has Gram matrix $G^{-1}$, and Jacobi's complementary-minor identity gives $\det G_{[0,n)} = \det G \cdot \det((G^{-1})_{[n,M)})$ with sign $+1$ (identical row/column index sets).
  - $W = \operatorname{span}(f_n,\dots,f_{M-1}) = \{g : \deg(Pg \bmod Q) < M-n\} = R \cdot V_{M-n}$.
  - On the basis $w_j = Rx^j$ ($0 \le j < M-n$), $B(Rx^i, Rx^j) = \ell(Rx^{i+j}) = \nu_{i+j}$, and the transition matrix $T_{i,j} = B(e_i, Rx^j) = \ell(x^{i+j})$ ($n \le i < M$, $0 \le j < M-n$) is anti-triangular with $1$'s on the anti-diagonal, so $(\det T)^2 = 1$.
  - Conclusion $H_n(\mu) = H_M(\mu) H_{M-n}(\nu)$ holds for all $0 \le n \le M$. **Completely airtight.**

### Step 4: Dual sequence at $x = 0$
- From Lemma 3, $x^{M-2} R/Q_K = A + h$ with $h = x Q_{2k-1}/(t Q_K) = O(x^{-1})$ at $\infty$, giving $A = \sum_{n=0}^{M-3} \nu_n x^{M-3-n}$. Since $Q_K(0) \ne 0$, $A + h = O(x^{M-2})$ in $\mathbb{K}[[x]]$, so $\nu_{M-3-i} = -[x^i]h =: \rho_i$ for $0 \le i \le M-3$. Exact.
- Using $\sigma_0 \in x\mathbb{K}[[x]]$ solving $x\sigma^2 - (1-t+x^2)\sigma + x = 0$ (which is equivalent to $\sigma + \sigma^{-1} = (X+1-t)/x$, so Step 2's $E_m$ identity holds in $\mathbb{K}((x))$ with $\sigma = \sigma_0$):
  - $\Phi_{2k+1} - \sigma\Phi_{2k-1} = (1-\sigma)\Psi_{2k+1}$ gives $Q_{2k+1} = x^{k-1}\sigma^{-k}\Psi_{2k+1}/(1+\sigma)$.
  - $\Phi_{2k+1} - \sigma^2\Phi_{2k-3} = (1-\sigma^2)\Psi_{2k}$ gives $Q_{2k} = x^{k-1}\sigma^{-k}\Psi_{2k}$.
  - Both formulas for $h$ follow cleanly: $\sigma_0 \Psi_{2k-1}/(t \Psi_{2k+1})$ (odd $K$) and $\sigma_0 \Psi_{2k-1}/(t(1+\sigma_0)\Psi_{2k})$ (even $K$).
  - Since $\sigma_0 = \frac{x}{1-t} + O(x^3)$, $x - \sigma_0 = x(\frac{-t}{1-t} + O(x^2))$ has valuation $1$ in $\mathbb{K}[[x]]$, so $\sigma_0^{m-1}(x\sigma_0-1)/(x-\sigma_0) = O(x^{m-2})$. Thus both $\Psi$-ratios are $1 + O(x^{2k-3})$, and multiplying by $\sigma_0 = O(x)$ makes the discrepancy $O(x^{2k-2}) = O(x^{M-2})$, preserving $\rho_i$ identically through the sharp cutoff $i = M-3$.
- **Odd $K$ / Narayana identification:** $\sigma_0(x) = x S(x^2)$ with $yS^2 - (1-t+y)S + 1 = 0$, and $S(y) = \tilde{N}(y/(1-t)^2)/(1-t)$ where $u\tilde{N}^2 - (1+u(1-t))\tilde{N} + 1 = 0$, i.e. $F = \tilde{N}-1$ solves $F = u(1+F)(t+F)$. By Lagrange inversion, $[u^m]F = \frac{1}{m}\sum_{k=1}^m \binom{m}{k}\binom{m}{k-1}t^k = N_m(t)$. Since $2m+1$ is odd, $-(1-t)^{-(2m+1)} = +(t-1)^{-(2m+1)}$, giving $\rho_{2m+1} = N_m(t)/(t(t-1)^{2m+1})$ and $\rho_{2m} = 0$. Exact.
- **Even $K$ / $a(n,t)$ identification:** $\sigma_0(x) = \sigma(x/(1-t))$ and $\sigma$ is odd, so $\tau := -\sigma_0(x) = \sigma(x/(t-1))$. By Lemma 1, $-\sigma_0/(1+\sigma_0) = \tau/(1-\tau) = z' \sum_{n \ge 0} a(n,t) (z')^n$ with $z' = x/(t-1)$, giving $\rho_0 = 0$ and $\rho_i = a(i-1,t)/(t(t-1)^i)$. Exact.

### Step 5: Assembly & exponent bookkeeping
- For $0 \le r \le k-1$, $L = k-r-1$: reversing rows and columns of $H_L(\nu)$ preserves the sign and gives $H_L^{(2r+1)}(\rho)$ using $\rho_{2r+1},\dots,\rho_{2k-3}$ (all within $[0, M-3]$; and $L=0$ gives $1$ on both sides).
- Scaling factor out of $\rho_{2r+1+i+j} = t^{-1}(t-1)^{-(2r+1)-i-j}\gamma_{i+j}$: $t^{-L} (t-1)^{-L(2r+1) - 2\binom{L}{2}} = t^{-L}(t-1)^{-L(2r+L)}$. Exact.
- Odd $K$ block-diagonalization: identical even/odd permutation of rows and columns has sign $+1$, giving $D_N(r, \lceil L/2 \rceil - 1) D_N(r+1, \lfloor L/2 \rfloor - 1) = D_N(r, \lfloor (k-2-r)/2 \rfloor) D_N(r+1, \lfloor (k-3-r)/2 \rfloor)$ (verified across all $L \ge 0$, including $L = 0, 1$).
- **Part 1 (J-fraction):** With $U = 1/(1-z\sigma)$, $(1-z\sigma)(1-z/\sigma)=tz^2$ gives $1 - tz^2 U = z/\sigma$, whence $1/(1-z-tz^2U) = \sigma/(z(1-\sigma)) = A(z)$ and $1/(1 - z^2/(1-tz^2U)) = 1/(1-z\sigma) = U$. Heilermann's theorem with $\lambda = (t,1,t,1,\dots)$ gives $D(0,n,t) = \prod_{i=1}^n \lambda_i^{n+1-i} = t^{\lfloor (n+1)^2/4 \rfloor}$. Exact.
- **$H_M(\mu)$:** At $r=0$, $d(k) = t^{\lfloor(k+1)^2/4\rfloor}$. For even $K$, $D(0,k-2) = t^{\lfloor(k-1)^2/4\rfloor}$. For odd $K$, the Narayana S-fraction $\tilde{N}(u) = 1/(1 - tu/(1 - u\tilde{N}(u)))$ has $\alpha = (t,1,t,1,\dots)$, yielding $H_p^{(0)}(N) = t^{p(p-1)/2}$ and $H_q^{(1)}(N) = t^{q(q+1)/2}$; for $p = \lceil(k-1)/2\rceil, q = \lfloor(k-1)/2\rfloor$, $p(p-1)/2 + q(q+1)/2 = \lfloor(k-1)^2/4\rfloor$ in both parities of $k$. Since $\lfloor(k+1)^2/4\rfloor - \lfloor(k-1)^2/4\rfloor = k$, dividing by $H_{k-1}(\nu) \ne 0$ gives $H_M(\mu) = t^{2k-1}(t-1)^{(k-1)^2}$.
- **Part 3:** For $1 \le r \le k-1$,
  - $t$-exponent: $(2k-1) - (k-r-1) = k+r$.
  - $(t-1)$-exponent: $(k-1)^2 - (k-1-r)(k-1+r) = r^2$.
  Both (3.3) and (3.4) follow identically.

### Lean file & Checks housekeeping
- **Bug in `CiglerStripHankel.lean` (line 33):** `nar n` sums over `k ∈ Finset.range (n + 1)` with `Nat.choose n k * Nat.choose n (k - 1) / n`. Because `0 - 1 = 0` in `ℕ`, the `k = 0` term evaluates to `1 / n`, which is `0` for `n ≥ 2` but **`1` for `n = 1`**, giving `nar 1 = 1 + X` instead of `X`. This makes the formalized `Statement` false (e.g. at $K = 7, k = 3, r = 1$). Fix by summing over `Finset.Icc 1 n` (or `Finset.range n` with `k + 1`). The proved core theorems (`casoratian`, `congr_odd`, `congr_even`, `E_at_zero`) are unaffected and valid.
- **Stale paths in `PROOF.md` (lines 45, 157–158):** Refers to `work/verify.py`, `work/chk1.py`, `work/dual3.py`, whereas the directory contains `checks/verify.py` and `checks/chk1.py` (and no `dual3.py`).

---

## 3. Independent Exact Spot Checks

Wrote a fresh standalone Python script using exact `fractions.Fraction` rational and polynomial arithmetic (independent of `checks/verify.py` and `checks/chk1.py`) and verified at $t \in \{3/5, -7/3, 2\}$ for **widths $K = 8, 9, 10, 11$** (two even and two odd widths, plus edge cases **$K = 2, 3$**):
- **Lemma 1:** Exact formal power series of $(\sigma - w)/(z(1-\sigma)(1+w))$ matches $a(n,K,t)$ through $z^{23}$ for $K \in \{2, 3, 8, 9\}$ at $t \in \{3/5, -7/3\}$.
- **Lemma 2:** Exact rational expansion of $P_K/Q_K$ at $\infty$ matches $a(n,K,t)$ for $0 \le n \le 4k+5$ for all $K \in \{2, 3, 8, 9, 10, 11\}$.
- **Lemma 3:** Polynomial identity $P_K \cdot x Q_{2k-1} = t x^{2k-2} + x^2 E_{k-2} Q_K$ holds identically for $K \in \{8, 9, 10, 11\}$.
- **Lemma 4:** Exact $R = P_K^{-1} \bmod Q_K$ via extended Euclidean algorithm in $\mathbb{Q}[x]$; $H_n(\mu) = H_M(\mu) H_{M-n}(\nu)$ holds for all $0 \le n \le M$ for $K \in \{8, 9, 10, 11\}$.
- **Step 4:** $\nu_{M-3-i} = \rho_i$ matches $a(i-1,t)/(t(t-1)^i)$ (even $K$) and $N_m(t)/(t(t-1)^{2m+1})$ (odd $K$) for all $0 \le i \le M-3$.
- **Step 5 & Theorem:** Parts 1, 2, 3 (both (3.3) and (3.4)) and $H_M(\mu) = t^{2k-1}(t-1)^{(k-1)^2}$ hold with zero discrepancies across all tested widths and $t$ values.

---

## 4. Literature & Prior-Proof Check

Independently queried OpenAlex (11 citing works of `arXiv:1501.04750`), Cigler's post-2015 publications, and web search for Cigler, Cigler–Krattenthaler, and Hankel determinants of strip paths:

- **Two citing papers missed by `RESULT.md`, both inspected directly:**
  1. J. Cigler & C. Krattenthaler, *Bounded Dyck paths, bounded alternating sequences, orthogonal polynomials, and reciprocity*, arXiv:2012.03878 (*European J. Combin.* 121 (2024), 103840). Cites `1501.04750` only at Eq. (1.27) for the $t = 1$ generating function of $a(n,k,1)$. Its Hankel reciprocity results (including Theorem on constant-coefficient linear recurrences with zero initial conditions) do not treat the $t$-polynomials $a(n,k,t)$ or Conjectures 3.1/3.2.
  2. J. Cigler, *Recurrences for certain sequences of binomial sums in terms of (generalized) Fibonacci and Lucas polynomials*, arXiv:2212.02118. Cites `1501.04750` only for $t = 1$ recurrences; no Hankel determinants.
- **Other citing / related works checked:** Cigler `arXiv:2608.03363` (cites `1501.04750` only for $t=1$ strip paths $\alpha(n,k)$; no Hankel determinants), Gu–Prodinger `arXiv:2004.00684` (EJC 2021, $t=1$ bijections), Cho–Huh–Nam–Sohn `arXiv:2205.15554` (EJC 2023, bounded Motzkin bijections), Dershowitz `arXiv:2006.06516`, Flórez et al. (2024), Dilcher–Ericksen (2019), Levens `arXiv:2511.03082`, and Cigler `arXiv:1611.05252`, `2111.14492`, `2604.24207`. None proves Conjectures 3.1 or 3.2.

Conclusion: **Conjectures 3.1 and 3.2 of arXiv:1501.04750v6 remain open in the literature** (though `RESULT.md` should add `2012.03878` and `2212.02118` to its citation audit).

---

## Verdict

**FIX** — The mathematical proof is **substantive** and fundamentally sound, requiring only the following small, localized fixes before acceptance:

1. **`PROOF.md`, Step 1 (line 37):** Restore the missing factor $t^j$ in the sentence `so Σ_n T_j(n) z^n (j ≥ 1) is t^j times the sum of the coefficients of s^e and s^{e−1} in Φ(s)`.
2. **`PROOF.md`, Step 1 (line 40):** Fix the false inequality `c ≥ Kj − 1 ≥ 0` to `c + 2j ≥ Kj − 1 ≥ 1 > 0`.
3. **`PROOF.md`, Step 1 (lines 43–45):** Clarify the sign of the residue at $\infty$ for $j = 0, c = -1$ ($\operatorname{Res}_{s=\infty}\Phi_0 = +1/z$, subtracted in $[s^{-1}]\Phi_0 = -\operatorname{Res}_{1/\sigma} - \operatorname{Res}_\infty$) and note $t \in (0,1), z \in (0,\varepsilon)$ for Fubini interchange of $\sum_n$ and $\sum_j$.
4. **`PROOF.md`, Step 2 (lines 58, 67–68) & Step 4:** Qualify `Q_K(0) = E_k(0) = −t(1−t)^{k−1}` to $K \ge 3$ (noting $Q_2(0) = -(1+t) \ne 0$), add the one-line check of Lemma 2 for $K = 2$, and note $k \ge 2$ at the start of Step 4 (since $k = 1$ has no gap).
5. **`CiglerStripHankel.lean` (line 33):** Fix `nar` to sum over `k ∈ Finset.Icc 1 n` instead of `Finset.range (n + 1)` so `nar 1 = X` rather than `1 + X` (currently `Statement` is false as written).
6. **Housekeeping (`PROOF.md` lines 45, 157–158; `RESULT.md`):** Update `work/` references to `checks/` (and drop or include `dual3.py`), and add Cigler–Krattenthaler `arXiv:2012.03878` (EJC 2024) and Cigler `arXiv:2212.02118` to the citation list in `RESULT.md`.

**Proof weight:** **Substantive** (medium-weight algebraic-analytic proof; genuinely conceptual via the Casoratian congruence and $x=0$ Hankel duality, well beyond a routine or one-line calculation).
