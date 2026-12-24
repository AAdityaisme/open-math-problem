# Second Referee Pass (Statement Audit): `cigler-strip-hankel`

Reviewed file: `CiglerStripHankel.lean` (2,737 lines; `CiglerStripHankel.statement : CiglerStripHankel.Statement`) against J. Cigler, *Some remarks and conjectures related to lattice paths in strips along the $x$-axis*, arXiv:1501.04750v6 (pp. 22–25, 49–52), plus `RESULT.md`, `REFEREE.md`, and `checks/lean.log`. Scope: Lean statement and definitions only (no Lean builds).

---

## 1. Definition-by-Definition Audit Against arXiv:1501.04750v6

Every symbol `Statement` unfolds to (`cb`, `a`, `af`, `nar`, `hankel`, `d`, `Statement`) lives in lines 32–67 of `CiglerStripHankel.lean` and matches Cigler's definitions exactly:

- **`cb (m i : ℤ) : ℕ`** (line 32):
  `if 0 ≤ m ∧ 0 ≤ i then Nat.choose m.toNat i.toNat else 0`.
  Returns `0` for `m < 0` or `i < 0`, and `Nat.choose m i` (which is `0` for `i > m`) otherwise. Matches Cigler's explicit convention on p. 22 ("If we set $\binom{n}{k}=0$ for $n<0$") and standard $\binom{n}{k}=0$ for $k<0$.

- **`a (n K : ℕ) : ℤ[X]`** (lines 36–42):
  Sums over `j ∈ Finset.Icc (-(n : ℤ)) n` and `l ∈ Finset.range (n + 1)` with guard `|j| ≤ (l : ℤ)`, sign `(-1 : ℤ) ^ j.natAbs`, and factors `cb (((n : ℤ) + ((K : ℤ) - 2) * j) / 2) ((l : ℤ) - j)` and `cb (((n : ℤ) + 1 - ((K : ℤ) - 2) * j) / 2) ((l : ℤ) + j)` times `X ^ l`.
  - **Formula & indices:** Exact match to Eq. (2.2) (p. 22) and p. 49 (Cigler writes $k$ for strip width $K$ there, and $2k$ / $2k+1$ in Conjectures 3.1 / 3.2).
  - **Floor division on `ℤ`:** Lean's `/` on `ℤ` is `Int.ediv`, which for divisor `2 > 0` equals floor division $\lfloor x/2 \rfloor$ for all $x \in \mathbb{Z}$ (including negative numerators, e.g. `(-1 : ℤ) / 2 = -1`).
  - **Sign:** `(-1 : ℤ) ^ j.natAbs = (-1)^j` since $|j| \equiv j \pmod 2$.
  - **Exactness of finite summation bounds:** For any $n, K \in \mathbb{N}$ and $j \in \mathbb{Z}$, $\lfloor(n+(K-2)j)/2\rfloor + \lfloor(n+1-(K-2)j)/2\rfloor = n$. A nonzero product of the two `cb` factors therefore requires $0 \le \ell - j$, $0 \le \ell + j$ (so $|j| \le \ell$), and $2\ell = (\ell-j)+(\ell+j) \le n$ (so $\ell \le \lfloor n/2 \rfloor \le n$ and $|j| \le n$). Hence `j ∈ [-n, n]` and `l ∈ [0, n]` capture every nonzero term of $\sum_{j \in \mathbb{Z}} \sum_{\ell \ge |j|}$.

- **`af (n : ℕ) : ℤ[X]`** (lines 45–46):
  `∑ j ∈ Finset.range (n + 1), C (choose (n / 2) j * choose ((n + 1) / 2) j) * X ^ j`.
  Matches $a(n, t) = \sum_{j=0}^n \binom{\lfloor n/2 \rfloor}{j} \binom{\lfloor (n+1)/2 \rfloor}{j} t^j$ in Conjecture 3.1 (p. 51) verbatim (`/` on `ℕ` is floor division).

- **`nar (n : ℕ) : ℤ[X]`** (lines 49–51, fixed after first referee pass):
  `if n = 0 then 1 else ∑ k ∈ Finset.Icc 1 n, C (choose n k * choose n (k - 1) / n) * X ^ k`.
  - Matches Cigler's definition on p. 25 ($N_0(t) = 1$, $N_n(t) = \frac{1}{n}\sum_{k=0}^n \binom{n}{k}\binom{n}{k-1}t^k$ for $n>0$, where the $k=0$ term vanishes mathematically) and his printed list on p. 52.
  - Changing `Finset.range (n + 1)` to `Finset.Icc 1 n` eliminates the `ℕ` underflow `0 - 1 = 0` at `k = 0` that previously gave `nar 1 = 1 + X`; now `k ≥ 1` throughout, so `k - 1` is exact.
  - For $1 \le k \le n$, the Narayana number $\frac{1}{n}\binom{n}{k}\binom{n}{k-1}$ is an integer, so `ℕ` division `/ n` is exact (verified directly: `nar 0 = 1`, `nar 1 = X`, `nar 2 = X + X^2`, `nar 3 = X + 3X^2 + X^3`, `nar 4 = X + 6X^2 + 6X^3 + X^4`, `nar 5 = X + 10X^2 + 20X^3 + 10X^4 + X^5`, matching p. 52).

- **`hankel (c : ℕ → ℤ[X]) (m : ℕ) (n : ℤ) : ℤ[X]`** (lines 54–55):
  `if n < 0 then 1 else Matrix.det (fun i j : Fin (n.toNat + 1) => c (i + j + m))`.
  - Returns `1` for `n < 0`, matching $D(m,n,t)=1$ (p. 51) and $D_N(m,n,t)=1$ (p. 52).
  - For `n ≥ 0`, takes the $(n+1)\times(n+1)$ determinant over $0 \le i,j \le n$.
  - **Coercion check on `c (i + j + m)`:** Because `m : ℕ` and `c : ℕ → ℤ[X]`, `i + j + m` elaborates as `(i : ℕ) + (j : ℕ) + m`, not modular `Fin` addition (confirmed directly by definitional equality in `part1` line 431 and `phi_hankel` line 2449).

- **`d (n K : ℕ) : ℤ[X]`** (line 58):
  `hankel (fun i => a i K) 0 n`. Since `n : ℕ`, `(n : ℤ) < 0` is false and `(n : ℤ).toNat = n`, giving $\det(a(i+j, K, t))_{i,j=0}^n$ as on pp. 50–52.

- **`Statement : Prop`** (lines 61–67):
  - **Part 1 (`n ≤ k`):** `∀ k : ℕ, 1 ≤ k → ∀ K ∈ ({2 * k, 2 * k + 1} : Finset ℕ), ∀ n ≤ k, d n K = X ^ ((n + 1) ^ 2 / 4)`. Uses the corrected exponent $\lfloor(n+1)^2/4\rfloor$, matching Cigler's own $k \to \infty$ limit on p. 50 (his printed $\lfloor(n+1)^2/2\rfloor$ on pp. 50–52 is a misprint failing at $n = 1$, where $d(1, K, t) = t \ne t^2$).
  - **Part 2 (`n ≥ 2k`):** `∀ n, 2 * k ≤ n → d n K = 0` for $K \in \{2k, 2k+1\}$. Matches Conjectures 3.1 and 3.2 verbatim.
  - **Part 3 — Even gap formula (3.3):** `∀ k r : ℕ, 1 ≤ r → r + 1 ≤ k → d (k + r) (2 * k) = X ^ (k + r) * (X - 1) ^ (r ^ 2) * hankel af (2 * r) ((k : ℤ) - 2 - r)`. Matches (3.3) on p. 51 verbatim; `ℤ` subtraction ensures `r = k - 1` yields `-1 < 0` and thus `hankel ... = 1`.
  - **Part 3 — Odd gap formula (3.4):** `d (k + r) (2 * k + 1) = X ^ (k + r) * (X - 1) ^ (r ^ 2) * hankel nar r (((k : ℤ) - 2 - r) / 2) * hankel nar (r + 1) (((k : ℤ) - 3 - r) / 2)`. Matches (3.4) on p. 52 verbatim; `Int.ediv` by `2` gives true floor division for negative numerators (e.g. at `r = k - 2`, `((k : ℤ) - 3 - r) / 2 = (-1 : ℤ) / 2 = -1 < 0`, returning `1`; at `r = k - 1`, both give `-1 < 0`, returning `1 * 1 = 1`).

---

## 2. Non-Vacuity & Full Coverage Check

- **No extra hypotheses on `statement`:** Line 2722 declares `theorem CiglerStripHankel.statement : CiglerStripHankel.Statement` at top level (after closing all sections and namespaces), with zero extra parameters or hypotheses. `grep` confirms zero occurrences of `sorry`, `admit`, `axiom`, `opaque`, or `native_decide`, and `checks/lean.log` reports only standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
- **No restrictions on $t$:** All identities are stated in the polynomial ring `ℤ[X]`, with no assumptions such as $t \ne 0$, $t \ne 1$, or passing to a field of characteristic $0$. This is strictly stronger than evaluating at any $t$ in any commutative ring.
- **Range of $k$ (`1 ≤ k` in Parts 1–2; `1 ≤ r` and `r + 1 ≤ k` in Part 3):**
  - `1 ≤ k` includes $k = 1$ ($K = 2, 3$), and excludes only $k = 0$. At $k = 0$, $n = 0$ would satisfy both $n \le k$ ($d(0,K,t) = 1$) and $n \ge 2k$ ($d(0,K,t) = 0$), which is impossible; moreover Cigler states (2.2) for $K \ge 1$ (p. 22) and Theorem 2.2 for $k \ge 1$ (p. 26). Thus `1 ≤ k` drops no case covered by the paper.
  - `1 ≤ r` and `r + 1 ≤ k` is exact integer equivalence to $1 \le r \le k - 1$ (automatically requiring $k \ge 2$, matching Cigler's "for $k \ge 2$" on pp. 51–52, and avoiding `ℕ` subtraction `k - 1`).

---

## 3. Exact Symbolic Spot-Checks Against the Paper

Literally transcribed `cb`, `a`, `af`, `nar`, `hankel`, `d` into standalone exact $\mathbb{Z}[t]$ polynomial arithmetic (with floor division `// 2`) and checked against Cigler's printed values on pp. 23, 27, 51–52:

1. **Even strip $K = 8$ ($k = 4$, Conjecture 3.1 / p. 51):**
   - $n \le 4$: $d(0..4, 8, t) = 1, t, t^2, t^4, t^6 = t^{\lfloor (n+1)^2/4 \rfloor}$.
   - Gap $n = 5$ ($r = 1$): $d(5, 8, t) / (t^5 (t-1)^1) = t + t^2 + t^3 = t(1+t+t^2)$, and `hankel af 2 1` $= a(2,t)a(4,t) - a(3,t)^2 = (1+t)(1+4t+t^2) - (1+2t)^2 = t + t^2 + t^3$.
   - Gap $n = 6$ ($r = 2$): $d(6, 8, t) / (t^6 (t-1)^4) = 1 + 4t + t^2 =$ `hankel af 4 0`.
   - Gap $n = 7$ ($r = 3$): $d(7, 8, t) / (t^7 (t-1)^9) = 1 =$ `hankel af 6 (-1)`.
   - $n = 8, 9 \ge 2k$: $d(8, 8, t) = d(9, 8, t) = 0$.
   - Matches Cigler's printed $w(8) = (t(1+t+t^2),\, 1+4t+t^2,\, 1)$ on p. 51 identically.

2. **Odd strip $K = 11$ ($k = 5$, Conjecture 3.2 / p. 52):**
   - $n \le 5$: $d(0..5, 11, t) = 1, t, t^2, t^4, t^6, t^9 = t^{\lfloor (n+1)^2/4 \rfloor}$.
   - Gap $n = 6$ ($r = 1$): $d(6, 11, t) / (t^6 (t-1)^1) = t^4 + t^5 = t^4(1+t)$, and `hankel nar 1 1 * hankel nar 2 0` $= (N_1 N_3 - N_2^2) \cdot N_2 = t^3 \cdot t(1+t) = t^4 + t^5$.
   - Gap $n = 7$ ($r = 2$): $d(7, 11, t) / (t^7 (t-1)^4) = t^2 + 4t^3 + 4t^4 + t^5 = t^2(1+t)(1+3t+t^2)$, and `hankel nar 2 0 * hankel nar 3 0` $= N_2 N_3 = t(1+t)\cdot t(1+3t+t^2)$.
   - Gap $n = 8$ ($r = 3$): $d(8, 11, t) / (t^8 (t-1)^9) = t + 3t^2 + t^3$, and `hankel nar 3 0 * hankel nar 4 (-1)` $= N_3 \cdot 1 = t(1+3t+t^2)$ (exercising `(-1 : ℤ) / 2 = -1`).
   - Gap $n = 9$ ($r = 4$): $d(9, 11, t) / (t^9 (t-1)^{16}) = 1 =$ `hankel nar 4 (-1) * hankel nar 5 (-1)`.
   - $n = 10, 11 \ge 2k$: $d(10, 11, t) = d(11, 11, t) = 0$.
   - Matches Cigler's printed $w(11) = (t^4(1+t),\, t^2(1+t)(1+3t+t^2),\, t(1+3t+t^2),\, 1)$ on p. 52 identically.

Also checked $K = 2, 3, 4, 5, 6, 7, 9, 10$ across $0 \le n \le 2k+1$ in exact $\mathbb{Z}[t]$ arithmetic (including $w(4), w(5), w(6), w(7), w(9), w(10)$, $a(n,3,t)$ on p. 23, and $a(n,4,t)$ on p. 27): 0 discrepancies.

---

## Verdict

**ACCEPT**
