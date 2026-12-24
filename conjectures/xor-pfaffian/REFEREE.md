# Referee Report: `xor-pfaffian` (OEIS A359335)

**VERDICT: ACCEPT**
**PRIORITY: OPEN**

## 1. Statement Fidelity (Live OEIS vs. Lean)

Checked live against `oeis.org/A359335` (rev. #19, 2026-04-01) and `oeis.org/A006519` (rev. #304, 2026-10-13):

- **Matrix definition:** A359335 defines `a(n)` as the *"Square root of determinant of skew-symmetric 2n X 2n matrix with entries i XOR j for i < j, i=1..2n, j=1..2n"* (offset `0,2`; data `1, 3, 14, 84, 360, 2160, ...`). `XorPfaffian.M n` is a `2n × 2n` integer matrix over `Fin (2 * n)` with `(i, j)`-entry `((i.val + 1) ^^^ (j.val + 1))` for `i < j`, its negation for `j < i`, and `0` on the diagonal. Size, 1-based indexing, and sign convention match literally. (The OEIS Maple/Mathematica/PARI programs use `sgn(i - j) * (i XOR j)`, i.e. `-M n = (M n)ᵀ`, which has the identical determinant since `2n` is even.)
- **`e(n) = A006519(n)`:** A006519 is the *"Highest power of 2 dividing n"* (`n ≥ 1`). Lean defines `e n := 2 ^ padicValNat 2 n`, which equals the highest power of 2 dividing `n` for every `n ≥ 1`.
- **Main theorem & pinning:**
  - `a359335 (n : ℕ) (hn : 1 < n) : a n / a (n - 1) = 2 * (4 * (e n : ℝ) - 1) / (2 * (e n : ℝ) - 1)` states the exact OEIS `%F` conjecture for all `n > 1` with no extra hypotheses.
  - `a_sq (n : ℕ) : 0 < a n ∧ a n ^ 2 = ((M n).det : ℝ)` rules out Lean's junk-value pitfalls (`Real.sqrt` of negatives, division by `0` in `a n / a (n - 1)`) and uniquely pins `a n` as the positive square root of `det (M n)` (necessarily a positive integer since `a n` is rational by `a_eq` and `(M n).det ∈ ℤ`, matching `%K nonn`).
  - `a_values` verifies `a 0 = 1`, `a 1 = 3`, `a 2 = 14`, `a 3 = 84` against the published sequence.

## 2. Lean Hygiene Scan

- `conjectures/xor-pfaffian/XorPfaffian.lean` and `/Users/aadi/code/conjectures-lean/Conj/XorPfaffian.lean` are byte-for-byte identical (`diff -u` empty).
- Full grep/read of all 865 lines finds **zero** occurrences of `sorry`, `admit`, `native_decide`, `decide`, custom `axiom`, `unsafe`, `implemented_by`, `extern`, `partial`, or `opaque`.
- `lean-check.log` reports only standard axioms `[propext, Classical.choice, Quot.sound]` for `a359335`, `a_sq`, and `a_values`, with five harmless unused-simp-argument linter warnings (no build was run by this referee).

## 3. Mathematical Audit of `PROOF.md`

Verified line-by-line; all arguments are sound:

- **Halving family (`K_u`, Lemmas 1–4):** Embedding `K_1` into `K_u(N)_{ij} = sgn(j-i)·(u(i XOR j) + (u-1)[i XOR j odd])` is the key step. Under even/odd interleaving `{2a, 2a+1}`, `K_u(2m)` becomes `B = [2uX, 2uX+tS+tI; 2uX+tS-tI, 2uX]` (`t = 2u-1`). Conjugating by `V = [I I; I -I]` and right-multiplying by `[I 0; T I]` (using `ST = I` and `det S = 1` for even `m`, Lemma 1) yields an upper-triangular block matrix whose `(1,1)` block is `8uX + 2tS - 2tT = 4K_{2u}(m)` (using `i XOR j ≡ i + j (mod 2)`), giving `det K_u(2m) = (2t)^m det K_{2u}(m)`. Lemma 4's inverse lift `VBV(p, q) = (f, g)` checks out cleanly.
- **Strong induction (Theorem A):** Base cases `n = 0, 1` are direct (`det K_u(0) = 1`, `det K_u(2) = (2u-1)^2`). For even `n = 2i > 0`, Lemma 3 and `P_u(2i) = (2t)^i P_{2u}(i)` close the step. For odd `n = 2i + 1 ≥ 3`, `i + 1 < n` avoids circularity: the even case gives `det K_u(4i+4) = P_u(2i+2)^2 > 0` (ensuring invertibility for Lemma 2), and the pair-drop divides by `(2(4u-1))^2 = g_u(2i+1)^2`. (Minor expository shorthand: `g_u(2i)g_u(2i+1) = 2t·g_{2u}(i)` at `i = 0` uses the `j = 0` branch directly rather than `e(2i) = 2e(i)`, handled explicitly in Lean.)
- **The three linear solves (via Jacobi pair minor, Lemma 2):**
  1. *Dropping the last pair of `K_u(2n)` (`n ≥ 2` even):* Column difference `(K_{2u}(n))_{·,l} - (K_{2u}(n))_{·,l'} = (4u-1)(χ + 2e_l)` and `Te_l = -χ - e_l` give `4K_{2u}(n)p = e_l - Te_l` for `p = (e_l - e_{l'})/(4(4u-1))`; Lemma 4 (`f = g = e_l`) yields `y_{2n-1} = p_l - q_l = 1/(2(4u-1))` since `T_{l,l'} = 1`. Verified.
  2. *Odd `n` shift (`J_n` from `K_1(2n+2)`):* `R = K_2(n+1)` is invertible by Theorem A; `Rp = -χ/4` implies `χ·p = -4 pᵀRp = 0` by skew-symmetry. Lemma 4 (`f = e_l, g = -e_l`) gives `K_1(2n+2)y = e_{2n+1}` with `(Tp)_0 = χ·p - p_0 = -p_0` and `(Te_l)_0 = -1` (as `l = n ≥ 1`), so `p_0` cancels in `y_0 = p_0 + q_0 = -1/2`, giving `det J_n = det K_1(2n+2)/4`. Verified.
  3. *Even `n = 2r ≥ 2` shift (`J_{2r}` from `J_{2r+1}`):* Explicit alternating vector `z` (`z_1 = 0`, `z_{2b} = -z_{2b+1} = 2(-1)^b` for `1 ≤ b < 2r`, `z_{4r} = -1`, `z_{4r+1} = 0`, `z_{4r+2} = 1`) satisfies `J_{2r+1}z = 6e_{4r+1}` (verified both at `r = 1` and for general `r ≥ 1` via the alternating-sign sum and the `K_1` column-difference identity), giving `det J_{2r} = det J_{2r+1}/36 = (P_1(2r+1)/2)^2`. Verified.

## 4. Novelty & Literature Check

- **OEIS A359335 (rev. #19, 2026-04-01):** Still lists *"It appears that..."* with no proof, no references, and no duplicate sequence for `1, 3, 14, 84, 360, 2160, 10080`.
- **GitHub API (code, issues/PRs, repos, commits):** Zero proof/Lean hits for `A359335`; only `gfis/OEIS-prog` (PARI code) and `gfis/joeis-lite/internal/fischer/aman/recan.man` (reproducing the OEIS conjecture line). Zero hits in `the-omega-institute/trureturing`. `peer-repos.log` also records 0 hits across 65 peer solver repos (`cdev9/oeis-proof-notes` unavailable/404).
- **Zenodo, arXiv, web/MSE/MO:** Zero hits for `A359335` or a closed-form evaluation of the skew-symmetric XOR matrix determinant/Pfaffian. Zabolotskii's arXiv papers concern `SL_2`-tilings, friezes, and continued fractions.
- **Walsh–Hadamard / group-matrix literature:** Standard Walsh–Hadamard diagonalization applies to the *symmetric* `2^k × 2^k` XOR table `(i XOR j)` as a `(ℤ/2ℤ)^k` group matrix, but does not directly apply here because `sgn(j - i)` breaks translation symmetry and the matrix has arbitrary even size `2n` with 1-based indexing.

## 5. Depth Assessment

**Real, modest-depth content (not a triviality).** While purely elementary linear algebra (~1.5 pages) and within reach of a determinant-calculus specialist in an afternoon, it is far from a one-liner: discovering the closed one-parameter deformation `K_u`, coupling Hadamard block reduction with `S^{-1} = T`, and using skew-symmetry (`pᵀRp = 0`) to extract `(K_1^{-1})_{0, 2n+1} = -1/2` without inverting `K_2` are genuine, clean ideas.
