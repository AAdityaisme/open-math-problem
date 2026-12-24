# Referee Report: Conjecture A.10 (All-But Nim, Excluded Set `{a, b, a+b, 2a+b}`)

**Date:** 2026-12-24
**Verdict:** **ACCEPT**
**Contribution:** **SUBSTANTIVE** *(standalone resolution of a previously open published conjecture — not a corollary of A.8 — though methodologically incremental over LuminaBench's combined A.8 + A.4 + A.7 proofs, which must be credited)*

---

## 1. Statement Match vs. Printed Source

Independently checked against all three primary texts:
- Published survey: K. Suetsugu, Appendix A in U. Larsson & I. Saha, *A brief conversation about subtraction games*, *Games of No Chance 6*, MSRI Publ. 71 (2025), pp. 38–40 (`GONC6-02.pdf`, Conjecture A.10 on p. 40).
- Preprint: arXiv:2405.20054v2, pp. 13–15 (Conjecture A.10 on p. 15; wording identical to GONC6).
- Original Japanese paper: K. Suetsugu & T. Abuku, *All-but Nim with FES sets of size 4*, GPW 2019, pp. 37–40 (予想 3 on p. 39).

**Printed Conjecture A.10 (GONC6 p. 40):**
> Consider the case $S = \{a, b, a+b, 2a+b\}$. Let $f' = \lfloor (b + 2a - 1)/(2a) \rfloor 4a^2 + 3a(b \bmod a)$. If there exists a nonnegative integer $m$ such that $(2m+1)a < b < (2m+2)a$, then the sequence of nim-values $\{\mathcal{G}_{\mathbb{N}\setminus S}(n)\}$ is purely arithmetic periodic and the period is $f' / \gcd(a,b)$.

**Check against `AllButNimPeriod.lean`:**
- **Game & nim-value (`nimValue`, `MexRule`, `nimValue_mexRule`, `MexRule.eq`):** `nimValue S n` is `sInf {v | ∀ m : Fin n, n - m ∉ S → nimValue S m ≠ v}`, which is the exact mex over all legal moves `1 ≤ n - m ≤ n` with `n - m ∉ S`. Proven equivalent to `MexRule` and unique.
- **Excluded set (`excluded a b`):** `{a, b, a + b, 2 * a + b}`. Exact match; under `(2m+1)a < b < (2m+2)a`, `a ≥ 2` and the four elements are automatically distinct positive integers.
- **Formula (`fPrime a b / Nat.gcd a b`):** `(b + 2 * a - 1) / (2 * a) * (4 * a ^ 2) + 3 * a * (b % a)`. No `ℕ`-subtraction underflow (`b + 2a ≥ 1`), and `params` proves `Nat.gcd a b` divides `fPrime a b` exactly (in fact `d² ∣ f'`, with `f' / d = d * PP a' r k`).
- **Pure arithmetic periodicity (`IsPureArithPeriod`):** `0 < p ∧ ∃ s, 0 < s ∧ ∀ n, g (n + p) = g n + s`. Matches Siegel/Suetsugu's definition on p. 38 (`p > 0`, `s > 0`, `n ≥ 0`).
- **Least period (`IsLeast {p | IsEventualArithPeriod ... p}`):** `IsEventualArithPeriod` allows an arbitrary preperiod `N` and any saltus `s : ℕ` (including `0`). Being least in this set is strictly stronger than being least among pure arithmetic periods (and implies both).
- **The `m = 0` exclusion (`printed_m_zero_false`) and `(2, 3)` counterexample:**
  - Justified by the source texts themselves: both GONC6 (p. 39) and GPW 2019 (p. 38, under 予想 2) explicitly state that $S = \{2, 3, 5, 7\}$ (i.e. `(a, b) = (2, 3)`, `m = 0`) has preperiod length `2` and is *not* purely arithmetic periodic; Conjecture A.8 explicitly requires `b > 2a`; and GPW 2019 (p. 39, under 予想 3) states that numerical verification was performed for `2a + 1 ≤ b ≤ 2a + 30`. Thus "nonnegative integer `m`" ("非負整数 `m`") is an authorial slip for "positive integer `m`".
  - Independently computed `G(n)` for `S = {2, 3, 5, 7}`:
    `0, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 3, 4, 5, 3, 4, 3, 4, 5, 6, 5, 6, 7, 8, ...`
    It has preperiod `2` (`G(11) - G(1) = 1`, while `G(n + 10) - G(n) = 3` for all `n ≥ 2`), least eventual period `10`, and saltus `3`. The conjecture's formula gives `f'(2,3)/gcd(2,3) = 22`, which is neither a pure period (`G(22) - G(0) = 6 ≠ 8 = G(24) - G(2)`) nor an eventual period (`10 ∤ 22`).
  - Independently tested all `66` pairs `(a, b)` with `m = 0` (`a < b < 2a`) and `a ≤ 12`: `0/66` match `f'/gcd(a,b)` either purely or eventually.

---

## 2. Lean 4 Verification Audit

- Verified SHA-256 identity between `/Users/aadi/.t3/projects/open-math-problem/conjectures/all-but-nim-period/AllButNimPeriod.lean` and `/Users/aadi/code/conjectures-lean/Conj/AllButNimPeriod.lean`:
  `88b35f2b434b82cdaf2e07693649f2096ff53ef9f2f14f5cdb79ed0108cf5ff2` (matches `lean.log`).
- Re-ran `lake env lean Conj/AllButNimPeriod.lean` directly: exited with code `0`.
- Audited for forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `meta`): **none found**. (`printed_m_zero_false` uses kernel `decide`, not `native_decide`.)
- Axiom check from direct execution:
  - `AllButNimPeriod.conjecture_A10`: `[propext, Classical.choice, Quot.sound]`
  - `AllButNimPeriod.printed_m_zero_false`: `[propext, Classical.choice, Quot.sound]`
- No weakened hypotheses or hidden side conditions: `conjecture_A10` quantifies over all `a b m : ℕ` with `1 ≤ m`, `(2*m+1)*a < b`, and `b < (2*m+2)*a`, including non-coprime `(a, b)`.
- Minor cosmetic note: 4 unused-variable linter warnings (`ha` at lines 162, 665, 667; `hu` at line 240). Non-blocking.

---

## 3. Paper Proof (`PROOF.md`) & Numerical Verification

Checked every algebraic identity and logical step of `PROOF.md` (Sections 1–6) by hand and numerically:
- **Section 1 (gcd reduction):** Comparing `n = dm` and `n = dm + (d - u)` for `p = dq + u` (`0 < u < d`) yields `d G'(m+q) + u = d G'(m) + s` and `d G'(m+q+1) = d G'(m) + d - u + s`, whose difference gives `G'(m+q+1) = G'(m+q) + 1` for all large `m`. Contradicts `G'(h + a' + b') = G'(h)` for anchors `h` arbitrarily far out. Sound.
- **Section 2 (closed-form blocks):** Verified `X_0(i) = i mod a`, `X_{j+1}(i) - X_j(i) = a(z + w)`, `X_j(i - c) + c = X_j(i) + az`, and `w(j, i) = 2(k + e(α(j, i - c)))` directly. Since `k ≥ 2`, `z ≥ 2k - 1 ≥ 3` and `w ≥ 2k ≥ 4`, so block lengths are positive and the first `w` cells of block `j` in lane `i - c` lie strictly inside that block.
- **Sections 3–4 (tiles & mex):** All 6 pairwise differences inside `{h, h+a, h+c, h+c+a}` belong to `{a, b, a+b, 2a+b}`. Reachability of every earlier anchor `h' < h` is verified in all 4 forbidden-difference cases (`k ≥ 2` is used twice: `c > 4a` gives legality of `c - 2a`, and `z ≥ 3` guarantees `h' - 2a` is an anchor when `h'` is the last vacant cell of its block).
- **Section 5 (period `P = aQ`):** Shifting `j ↦ j + a` preserves `α, β, α'` and shifts `X_j` by `aQ = P`; `0` is an anchor so saltus `s > 0`. Sound.
- **Section 6 (minimality):** Verified `Inc(n) ↔ t ≥ z` for `n ≥ c + a`; `T(n) ↔ t = 0` and `T₁(n) ↔ t = 0 ∧ z = 2k + 1` for `n ≥ c + 2a` (using `2k + 1 < z + w`). Verified `z = 2k + 1 ↔ α < r ∧ β < r`, the shear bijection `(i, j) ↦ (α, β)` on `(ℤ/aℤ)²` (since `gcd(a, r) = 1`), the counts `|T| = a²` and `|T₁| = r²` over a period window, and `P ∣ p a²`, `P ∣ p r² ⇒ P ∣ p`.
- **Independent numerical spot-checks:**
  - Verified exact mex sequences for **367 pairs** `(a, b)` with `1 ≤ m ≤ 4`, `2 ≤ a ≤ 15`, `(2m+1)a < b < (2m+2)a` (including non-coprime pairs, `f'/gcd ≤ 3000`): **0 mismatches** for pure periodicity at `P = f'/gcd(a,b)` and **0 smaller eventual periods** (checking all proper divisors of `P`, and all `1 ≤ p < P` when `P ≤ 400`).
  - Verified `X_j(i)`, `z`, `w`, `Inc`, `|T| = a²`, and `|T₁| = r²` directly against mex for all coprime pairs with `1 ≤ m ≤ 3` and `2 ≤ a ≤ 9`: **0 mismatches**.

**Optional expository polish (non-blocking):**
1. In `PROOF.md` Section 4 (`n = h' + a`), adding one clause noting that `h' < h ≤ n = h' + a` and `c > 4a` exclude `n ∈ {h+a, h+c, h+c+a}` makes the deduction `n = h` self-contained on paper.
2. In `PROOF.md` Section 6, stating explicitly that the length-`P` counting window is shifted past `N + c + 2a` (as in Lean's `K * PP a r k + n`) tightens the presentation.
3. In `PROOF.md`'s Credit section, mention LuminaBench's `asymmetric-nim-nondivisible` (A.7, Section 4) alongside A.8 and A.4, as it uses the same `d ∣ p` non-unit-step descent for general `gcd`.

---

## 4. Novelty & Contribution Assessment

**Prior-art check:**
- `LuminaBench_solved-conjectures` (`137` solves): solves Conjectures A.4 (`three-exclusion-period`), A.7 (`asymmetric-nim-periods` + `asymmetric-nim-nondivisible`), and A.8 (`four-exclusion-nim`). **Does NOT solve Conjecture A.10**; A.8 constructs only the crude common period `a · ∏_{i ∈ ℤ/aℤ} L_i` and makes no least-period claim.
- `richcfno1_formal-math-studies` and all other `peers-shared` repositories: **no hit** for Conjecture A.10 or this period formula.
- Web/arXiv searches (2024–2026) for all-but nim / FES sets / Suetsugu–Abuku / Conjecture A.10: **no prior solution found**.

**Rating: SUBSTANTIVE (with clear scope/credit caveats)**

Why **not** a light corollary of A.8:
- Conjecture A.10 is a distinct published open conjecture left unsettled by LuminaBench's A.8 proof.
- While pure periodicity *at* `P = f'/gcd(a,b)` **is** a short corollary of A.8's internal block-length formulas (summing `z + w = 4k + 2e(i - 2jr) + 2e(i - (2j+1)r) - e(i - jr)` over `0 ≤ j < a` immediately yields `L_i = 4ka + 3r` independent of `i`, and Theorem A.5 handles `gcd > 1`), **minimality** — proving that no smaller eventual arithmetic period exists for any `(a, b)` — does *not* follow from A.8.
- Establishing minimality requires intrinsically characterizing incoming cells (`G(n) ∈ {G(n-c), G(n-c-a)}`), block starts (`T`), and the unique distinguishing block type `z = 2k + 1` (`T₁`) purely from nim-values, computing the coprime square counts `a²` and `r²`, and proving `gcd(a,b)`-divisibility for eventual periods, all formalized end-to-end in 1,146 lines of clean Lean 4 alongside the `m = 0` refutation and a genuinely cleaner closed form `X_j(i) = jQ + 2α - β` for block starts.

Caveat on methodological novelty:
- Relative to the **combined** LuminaBench corpus (`four-exclusion-nim` for A.8, `three-exclusion-period` for A.4, and `asymmetric-nim-nondivisible` for A.7), the conceptual ingredients are incremental: the tiling and mex structure are A.8's, the two-marker coprime-square shear-bijection minimality strategy adapts A.4's, the `d ∣ p` descent parallels A.7's, and `{2,3,5,7}` is already noted as non-purely-periodic on p. 39 of GONC6. Any public writeup should credit LuminaBench's A.8, A.4, and A.7 proofs explicitly (as `RESULT.md` and `PROOF.md` already mostly do).
