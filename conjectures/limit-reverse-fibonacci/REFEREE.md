# Referee Report: Limit-reversing the Fibonacci word (A245920, A245922, A245977, A245979)

Date: 2026-12-23  
Reviewed files: `RESULT.md`, `PROOF.md`, `LimitReverseFibonacci.lean` (sha256 verified against `lean.log`), `checks/`.  
OEIS entries fetched live from `oeis.org`: A014675, A082389, A059426, A026273, A241422, A245920, A245921, A245922, A245977, A245978, A245979, A246127.  
Paper opened: Huang & Wen, *Gap Sequence of Factors of Fibonacci Sequence*, arXiv:1404.4269v1 (2014).

---

## 1. Statement fidelity (Lean vs. OEIS)

- **A014675 (`fibWord`):** Lean defines `fibWord n := ⌊(n + 2) * φ⌋ - ⌊(n + 1) * φ⌋` (offset 0), matching A014675's `%F` formula and the `%t` code in A245920/A245977 (`s(0)=2, s(1)=1, s(2)=2, s(3)=2, ...`). As disclosed in `RESULT.md`, Lean does not prove equivalence with A014675's `%N` morphic definition (`1 → 2, 2 → 21`), which is classical.
- **Limit-reverse and index sequence (`IsIndexSeq`, `IsLimitReverse`):** Exact match to Kimberling–Moses's definition for any initial block `B(m₀, k) = (s(m₀-k), ..., s(m₀))` with `k ≤ m₀`. `le_index` guarantees `k + n ≤ m n < i`, so `ℕ`-subtraction in `i - j` and `m n - j` never underflows for `j ≤ k + n`. Lean correctly ignores two copy-paste typos in OEIS A245977/A245978/A245979 (which write `m(0) = 0` in `%C` and `(m,k) = (2,3)` in `%e`, whereas the actual initial block `(s(2), s(3))` has `m₀ = 3, k = 1` and index sequence `3, 8, 11, 16, ...`). Existence and uniqueness (`existsUnique_indexSeq`, `existsUnique_limitReverse`) are proved unconditionally.
- **A245922 & A245979 (`A245922_fibonacci`, `A245979_fibonacci`):** Both entries (offset 1) are first differences of A245921 (offset 0) and A245978 (offset 0) respectively, and both remark that every term appears to be a Fibonacci number (A000045). Lean proves `∀ n : ℕ, ∃ r, m (n + 1) - m n = Nat.fib r` for `(0, 0)` and `(3, 1)` (and all `k ≤ m₀`). Exact match (`Nat.fib` is A000045).
- **A245920 (`A245920_sturmian`, `partialSums_eq_floor`):** Zabolotskii's `%F` remark (Jul 19 2026, offset 0) states: *"It seems that the sequence is Sturmian, being the first differences of floor(phi*n + c), where c is approximately 0.4215."*
  - Lean proves `∃ c : ℝ, ∀ n : ℕ, L n = ⌊φ * (n + 1) + c⌋ - ⌊φ * n + c⌋` (with `c = ⨆ i, a L i ∈ [0, 1)` giving `⌊φ * j + c⌋ = ∑_{i<j} L i`). Offset 0 matches (`n = 0` gives `⌊φ + c⌋ - ⌊c⌋ = 2`, `n = 1` gives `3 - 2 = 1`, etc.), and a lower mechanical word of irrational slope `φ - 1` (shifted by `+1`) is Sturmian over `{1, 2}`.
  - **Omission (disclosed in `RESULT.md`):** Lean does not prove the numerical value `c ≈ 0.4215` (nor uniqueness of `c` mod 1). `checks/bracket.py` bounds `0.421458 ≤ c < 0.421499` in 400-digit integer arithmetic using `exact.py` (which relies on Theorem A to restrict candidate shifts to Fibonacci numbers); the bounding logic `max_{j≤N} a_j ≤ c < min_{j≤N} (a_j + 1)` is sound and free of rounding error at `10^400` scale.
- **A245977 (`limitReverse_two_three`):** Mathar's `%C` remark (Sep 01 2014, offset 0) states: *"Apparently a(n) = A082389(n+2) = A059426(n+1)."*
  - A082389 has offset 1 and `%N` definition `a(n) = floor((n+2)*phi) - floor((n+1)*phi)`, so `A082389(n+2) = floor((n+4)*phi) - floor((n+3)*phi) = fibWord (n + 2)` for all `n ≥ 0`. Exact match to `limitReverse_two_three : L n = fibWord (n + 2)`.
  - A059426 has offset 0 and `%N` definition "First differences of A026273" (offset 1). By Dekking's Mar 2018 OEIS comment in A026273/A059426 (using A026273's `%F` formula `floor(phi*(n - 2*phi + 3)) = floor((n+1)*phi) - 2`), `A059426(n+1) = fibWord (n + 2)`.
  - **Omission (disclosed in `RESULT.md`):** Lean does not formalize A059426/A026273, so the `= A059426(n+1)` half relies on Dekking's 2018 OEIS remark.
- **Lean hygiene:** `LimitReverseFibonacci.lean` contains no `sorry`, `admit`, `axiom`, or `native_decide`; its sha256 matches `lean.log`, where all 8 theorems depend only on `[propext, Classical.choice, Quot.sound]`.

---

## 2. Proof verification (A245920 and A245977)

Both proofs are mathematically correct and verified step-by-step against `LimitReverseFibonacci.lean`.

### Theorem B (A245920 — floor form and ceiling-only exclusion)
- **Reduction to `no_touch`:** For `j ≤ k + n + 1`, `P(j) = A(m(n)+2) - A(m(n)+2-j)` gives `a(j) = P(j) - jφ = f(m(n)+2-j) - f(m(n)+2)`, so `a(i) < a(j) + 1` for all `i, j`. Setting `c = sup a` yields `P(j) ≤ jφ + c ≤ P(j) + 1`, and `⌊jφ + c⌋ = P(j)` fails at `j₀` iff `c = a(j₀) + 1`, which forces `a(j₀) ≤ a(i)` for all `i` (the exact ceiling-only obstruction: `L` landing in the countable upper-characteristic orbit `c ≡ -j₀ φ (mod 1)`, whose tail from `j₀` onward is `2 · s(0)s(1)...`). Note that this obstruction cannot be dismissed merely by arguing `c ∉ ℤ[φ]`, because A245977 (`m₀ = 3, k = 1`) actually has `c = 3φ - 4 ∈ ℤ[φ]` (the opposite half of the characteristic orbit).
- **Ruling out `a(j₀) = min a` (`u_lt`, `ok_of`, `u_step`, `u_phase`, `no_orbit`, `no_touch`):**
  - `u_lt` correctly bounds `u_n = f(m(n)+2-j₀) < w^r` for odd `r` once `j₀ + F_r ≤ k + n + 1`.
  - `ok_of` and `u_step` check out: for even `q` with `j₀ < F_{q+2}` and `j₀ + F_{q+1} ≤ k + n + 1 < j₀ + F_{q+3}`, the gap lemma bounds `a(j) - a(j₀) ≤ 1 - w^{q+1}` for all `j ≤ k + n + 1`, forcing the first return time to be `F_{q+2}` (if `u_n ≥ w^{q+2}`) or `F_{q+3}` (otherwise), hence `u_{n+1} = u_n - w^{q+2} + J w^{q+1}` with `J ∈ {0, 1}`.  
    *(Minor prose omission in `PROOF.md`: line 39 omits the condition `j₀ < F_{q+2}`, which Lean properly enforces via `q₀ = 2*(k + j₀ + 5)` in `no_touch`.)*
  - `u_phase` correctly sums `F_{q+2}` steps using `F_{q+2} w = F_{q+1} - w^{q+2}` to obtain `U_{i+1} = U_i + w^r w^{r+1} + J_i w^r` (`r = q₀ + 2i + 1`, `0 < U_i < w^r`).
  - `no_orbit` is airtight: setting `y_i = √5 · U_i φ^r + φ² w^{r+1} ∈ (0, 6)` eliminates the inhomogeneous `w^{r+1}` term via the exact identity `√5 + w² = (1 + 2w) + (1 - w) = 2 + w = φ²`, giving `y_{i+1} = φ²(y_i + √5 J_i)` with `J_i ∈ {0, -1}` (forced by `0 < U_i φ^r < 1` and `w^{r+1} ≤ w²`). Each `y_i ∈ ℤ[φ]` is positive; its Galois conjugate `z_i` satisfies `z_{i+1} = w²(z_i - √5 J_i)` and stays bounded by `M = |z_0| + 2` (since `(1 - w)(M + √5) ≤ M` holds for `M ≥ 3 - φ ≈ 1.382`). Nonzero elements of `ℤ[φ]` have `|N(y_i)| = y_i |z_i| ≥ 1`, so `y_i ≥ 1/M`. Whenever `J_i = -1`, `y_{i+1} < φ⁴ w^{r+1} < 8 w^{r+1}`, which is `< 1/M` for `i ≥ i₀`. Thus `J_i = 0` for all `i ≥ i₀`, forcing `y_{i₀+l} ≥ 2^l y_{i₀} ≥ 2^l / M`, contradicting `y_i < 6`.

### Theorem C (A245977 — Mathar's identity)
- The induction `index_at_fib` (`m(F_q - 5) + 5 = F_{2q-4}` for `q ≥ 5`, base `q = 5`: `3 + 5 = 8`) is completely sound.
- `win_iff` and `ok_iff_win` correctly identify the admissible return shifts for `F_{s+1} ≤ n + 5 < F_{s+2}` (`s ≥ 4`, so `3 = F_4 ≤ F_s ≤ F_{s+1} ≤ n + 5`) with `off m n p = (m(n) + 5)φ - p` remaining in `Win s` (length `w^{s-1}`).
- `win_step` combines `return_fib`, `win_move`, `win_diff`, and `w^3 + w < 1` to force `r ∈ {s, s+1}` and `p' = F_{r+1}`, giving `off m (n+1) (p+p') = off m n p - (-w)^s + J(-w)^{s-1}` with `J ∈ {0, -1}` (verified: `-(-w)^{s+1} = -(-w)^s - (-w)^{s-1}` since `w - 1 = -w²`).
- Summing `F_{d+4}` steps from `-w^{2d+6}` lands at `-w^{2d+8} + (J + F_{d+3})(-w)^{d+3} ∈ Win(d+4)`, whence `win_diff` forces `J + F_{d+3} = 0` and irrationality of `φ` forces `m(F_{d+6} - 5) + 5 = F_{2d+8}`.
- The final reflection `A(F_{2n+6} - i) = F_{2n+7} - 1 - A(i)` (`0 < i ≤ 2n + 6`) follows immediately from `gap_even`, giving `L(n) = A(n+4) - A(n+3) = fibWord (n + 2)`.

---

## 3. Verification of the Huang–Wen (arXiv:1404.4269) claim for A245922 / A245979

**Confirmed:** A245922 and A245979 (and the Fibonacci-gap property for any start block) follow directly from Huang & Wen (2014), Theorem 2.1 + Proposition 1.7 (and also from Theorem 2.4).

- In arXiv:1404.4269, `F_∞` (`a → ab, b → a`) is A014675 under `a ↦ 2, b ↦ 1`, and `f_k = |F_k|` (`f_{-1}=1, f_0=1, f_1=2, ...`) are the Fibonacci numbers `F_{k+2}`.
- By Theorem 2.1(1) (pp. 5, 9), for any factor `ω ≺ F_∞` with unique singular kernel `sk(ω) = s_k`, the `p`-th occurrence is `ω_p = μ_1(ω) s_{k,p} μ_2(ω)` with `μ_1(ω), μ_2(ω)` independent of `p`. Thus the distance between consecutive occurrences `ω_p` and `ω_{p+1}` equals the distance between consecutive occurrences `s_{k,p}` and `s_{k,p+1}`.
- By Proposition 1.7(2) (Wen & Wen, 1994; p. 4), for every `k ≥ 0`, consecutive occurrences of `s_k` are disjoint and separated by either `s_{k+1}` or `s_{k-1}`. The return distance is therefore `|s_k| + |s_{k±1}| = f_k + f_{k±1} ∈ {f_{k+2}, f_{k+1}}`, a Fibonacci number. (Theorem 2.4 on p. 7 likewise lists all six factor types and gives return distances `{f_m, f_{m+1}}` in every case.)
- **Minor technical caveat in Huang–Wen:** Proposition 1.5 (p. 3) lists `{ε, ab, ba, aba}` as the excluded short words, overlooking that `{a, b}` also contain no singular word `s_i` with `i ≥ 1` (and p. 3 swaps `s_{-1}, s_0` relative to Prop. 1.7(1)). All five nonempty short words `{a, b, ab, ba, aba}` have return distances in `{1, 2, 3}` by inspection — note that A245922's first three blocks are precisely `a`, `ba`, `aba`. `RESULT.md`'s parenthetical "(four short ones aside)" mirrors Huang–Wen's list; it is actually five nonempty short words (`a, b, ab, ba, aba`).
- Note also that the fact that return-word lengths in Sturmian words are convergent/semiconvergent denominators (hence Fibonacci numbers for the Fibonacci word) predates 2014 in Sturmian combinatorics (e.g., Vuillon 2001 / Justin–Vuillon 2000). `RESULT.md` is right not to claim A245922/A245979 as new.

---

## 4. Literature check for A245977 and A245920

Searches across OEIS (entries A245920–A245922, A245977–A245979, A241422, A245933–A245935, A246127, A014675, A082389, A059426, A026273), OpenAlex, arXiv, and web/Scholar queries targeting Kimberling, Moses, Dekking, Shallit/Walnut (including Schaeffer–Shallit–Zorcic 2024/2026 arXiv:2402.08331 and Ashburn 2026 arXiv:2610.04842), Zabolotskii, and Berstel–Séébold (Lothaire *Algebraic Combinatorics on Words*, Ch. 2) found **no published proof of either A245977 or A245920**.

- **Dekking:** Dekking's 2018 OEIS comment in A026273/A059426 proves `A059426(n+1) = A014675(n+2) = A082389(n+2)` (the second equality in Mathar's remark), and Dekking (2020, TCS) studies morphic/Beatty images of the Fibonacci language, but neither addresses Kimberling's limit-reverse construction or A245977/A245920.
- **Shallit / Walnut:** No Walnut paper or Shallit/collaborator work treats Kimberling's limit-reverse sequences (`A245920`, `A245977`, `A241422`).
- **Berstel–Séébold / classical Sturmian theory:** The statement that `L` is Sturmian of slope `1/φ` — and hence *either* a lower mechanical word (floor form) *or* an upper mechanical word (ceiling form) — is an immediate textbook consequence of Lothaire Ch. 2 (reversal closure of Sturmian factor sets, Prop. 2.1.19 + minimality of Sturmian subshifts + Morse–Hedlund mechanical characterization, Thm. 2.1.13). What is **not** in Berstel–Séébold or any found publication is the exclusion of the upper-only (ceiling) boundary case for limit-reverses `S*(m₀, k)` (nor Mathar's closed identification of A245977).

---

## 5. Substantiveness assessment

**Plain verdict on depth: Light** (borderline light-to-moderate, not substantive).

- **A245922 + A245979:** Already settled by direct citation (Huang–Wen 2014 and earlier Sturmian return-word theory).
- **A245977 (Mathar):** **Light.** Once `m(F_q - 5) + 5 = F_{2q-4}` is observed, the proof is a clean half-page induction on the fractional-part window plus a standard Beatty reflection identity.
- **A245920 (Zabolotskii):** Mostly a **textbook Sturmian fact** (Sturmian ⇒ floor or ceiling). The one genuinely original, non-trivial ingredient is ruling out the ceiling-only case via the renormalized `ℤ[φ]` Galois-norm argument (`no_orbit`) — a neat ~15-line lemma, since `c ∈ ℤ[φ]` does occur for other initial blocks (notably A245977). Still, resolving the lower-vs-upper boundary case of a classically Sturmian word (without finding a closed form or Lean-certified value for `c ≈ 0.4215`) is a clever technical lemma rather than a substantive theorem.

---

## Verdict

**ACCEPT** (as a verified, honest, **light** result; do not count A245922/A245979 as new).

Two optional minor prose cleanups (non-blocking, since the Lean proofs and `RESULT.md` caveats are already sound):
1. In `PROOF.md` (Theorem B), add the condition `j₀ < F_{q+2}` to the `u_step` range statement.
2. In `RESULT.md` (Prior work), note that five nonempty short factors (`a, b, ab, ba, aba`) sit outside Huang–Wen's `k ≥ 1` singular-kernel proof and are checked directly.
