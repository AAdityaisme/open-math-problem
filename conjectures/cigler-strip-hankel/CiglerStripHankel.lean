-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
Cigler, arXiv:1501.04750v6, Conjectures 3.1 and 3.2 (Hankel determinants of strip polynomials),
with the exponent ⌊(n+1)²/2⌋ corrected to ⌊(n+1)²/4⌋.

This file states the corrected conjecture (`Statement`) and proves, for all k and both parities:
* Part 1, `d(n,K,t) = t^⌊(n+1)²/4⌋` for `n ≤ k` (`part1`, any `K ≥ 2k`), via a general Heilermann
  theorem (`heilermann`: Hankel determinant of J-fraction moments = ∏ Λ_k, by an L·D·Lᵀ
  factorization of the Stieltjes table), an explicit closed form of the Stieltjes table of the
  J-fraction b₀ = 1, λ = t,1,t,1,… (`closed`, `evenToOdd`), and `a(n,K,t) = a(n,t)` for `n ≤ K`;
* the polynomial core of Lemma 3 in conjectures/cigler-strip-hankel/PROOF.md: the Casoratian of the
  E-sequence, the key congruence P_K · x Q_{2k-1} = t x^{2k-2} + x² E_{k-2} Q_K in both parities, and
  Q_K(0) = E_k(0) = -t (1-t)^{k-1};
* Part 2, `d(n,K,t) = 0` for `n ≥ 2k` (`part2`, both parities, all `k ≥ 1`), by writing `a(n,K,t)` as
  a constant term in `ℤ[t]((y))` and telescoping the sum over `j` against the recurrence polynomial
  `Q_K` of PROOF.md Step 2 (section `Part2Proof`);
* `statement_of_parts : Part2 → Part3 → Statement` and `statement_of_part3 : Part3 → Statement`;
* Part 3, the gap formulas (3.3)/(3.4) (`Part3Proof.part3`, all k ≥ 2, 1 ≤ r ≤ k-1, both parities):
  moments `μ_n = ℓ_Q(P xⁿ)` with `ℓ_Q(g) = [x^{M-1}](g mod Q)` (`mom_od`, `mom_ev`, by induction on k
  from Lemma 3), the complementary-minor duality `H_n(μ) = H_M(μ) H_{M-n}(ν)` for the inverse `R` of
  `P mod Q` (`duality`, a block-triangular change of basis), the dual moments read off at `x = 0`
  (`nu_formula`, `ratio_od`, `ratio_ev`) as the Narayana series and `a(n,t)` up to scalars, and the
  Narayana table closed form (`S0_nar`); `H_M(μ)` is eliminated with Part 1 at `r = 0` (`assemble`).
* `statement : Statement`.
-/
import Mathlib

namespace CiglerStripHankel

open Polynomial

/-- Cigler's binomial: `C(m,i) = 0` unless `0 ≤ i ≤ m`. -/
def cb (m i : ℤ) : ℕ := if 0 ≤ m ∧ 0 ≤ i then Nat.choose m.toNat i.toNat else 0

/-- `a(n,K,t) = Σ_j (-1)^j Σ_{ℓ ≥ |j|} C(⌊(n+(K-2)j)/2⌋, ℓ-j) C(⌊(n+1-(K-2)j)/2⌋, ℓ+j) t^ℓ`.
The two floors add up to `n`, so a nonzero term needs `|j| ≤ ℓ ≤ n/2`; the ranges below are exact. -/
noncomputable def a (n K : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.Icc (-(n : ℤ)) n, ∑ l ∈ Finset.range (n + 1),
    if |j| ≤ (l : ℤ) then
      Polynomial.C ((-1 : ℤ) ^ j.natAbs *
        ((cb (((n : ℤ) + ((K : ℤ) - 2) * j) / 2) ((l : ℤ) - j) *
          cb (((n : ℤ) + 1 - ((K : ℤ) - 2) * j) / 2) ((l : ℤ) + j) : ℕ) : ℤ)) * X ^ l
    else 0

/-- `a(n,t) = Σ_j C(⌊n/2⌋, j) C(⌊(n+1)/2⌋, j) t^j`. -/
noncomputable def af (n : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.C ((Nat.choose (n / 2) j * Nat.choose ((n + 1) / 2) j : ℕ) : ℤ) * X ^ j

/-- Narayana polynomials, `N_0 = 1`, `N_n = Σ_k (1/n) C(n,k) C(n,k-1) t^k` (the quotient is exact). -/
noncomputable def nar (n : ℕ) : ℤ[X] :=
  if n = 0 then 1 else
    ∑ k ∈ Finset.Icc 1 n, Polynomial.C ((Nat.choose n k * Nat.choose n (k - 1) / n : ℕ) : ℤ) * X ^ k

/-- `det (c (i+j+m))_{i,j=0..n}`, and `1` for `n < 0`. -/
noncomputable def hankel (c : ℕ → ℤ[X]) (m : ℕ) (n : ℤ) : ℤ[X] :=
  if n < 0 then 1 else Matrix.det (fun i j : Fin (n.toNat + 1) => c (i + j + m))

/-- `d(n,K,t) = det (a(i+j,K,t))_{i,j=0..n}`. -/
noncomputable def d (n K : ℕ) : ℤ[X] := hankel (fun i => a i K) 0 n

/-- The corrected Conjectures 3.1 and 3.2. Part 1 is `part1`; the rest reduces to `Part2`, `Part3`. -/
def Statement : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ K ∈ ({2 * k, 2 * k + 1} : Finset ℕ),
      (∀ n ≤ k, d n K = X ^ ((n + 1) ^ 2 / 4)) ∧ (∀ n, 2 * k ≤ n → d n K = 0)) ∧
  (∀ k r : ℕ, 1 ≤ r → r + 1 ≤ k →
      d (k + r) (2 * k) = X ^ (k + r) * (X - 1) ^ (r ^ 2) * hankel af (2 * r) ((k : ℤ) - 2 - r) ∧
      d (k + r) (2 * k + 1) = X ^ (k + r) * (X - 1) ^ (r ^ 2) *
        hankel nar r (((k : ℤ) - 2 - r) / 2) * hankel nar (r + 1) (((k : ℤ) - 3 - r) / 2))

section Core

variable {A : Type*} [CommRing A] (x t : A)

/-- `E_0 = 1`, `E_1 = X - t`, `E_{m+1} = (X+1-t) E_m - X E_{m-1}` with `X = x²`. -/
def E : ℕ → A
  | 0 => 1
  | 1 => x ^ 2 - t
  | (m + 2) => (x ^ 2 + 1 - t) * E (m + 1) - x ^ 2 * E m

theorem E_succ_succ (m : ℕ) :
    E x t (m + 2) = (x ^ 2 + 1 - t) * E x t (m + 1) - x ^ 2 * E x t m := rfl

/-- Casoratian: `E_{m+1}² - E_{m+2} E_m = t X^m`. -/
theorem casoratian (m : ℕ) : E x t (m + 1) ^ 2 - E x t (m + 2) * E x t m = t * (x ^ 2) ^ m := by
  induction m with
  | zero => simp [E]; ring
  | succ m ih =>
    have hdef := E_succ_succ x t m
    rw [E_succ_succ x t (m + 1)]
    linear_combination (x ^ 2) * ih + E x t (m + 2) * hdef

/-- Odd width `K = 2(j+2)+1`: `P = x E_{k-1}`, `Q = E_k - x E_{k-1}`, `Q' = Q_{2k-1} = E_{k-1} - x E_{k-2}`. -/
theorem congr_odd (j : ℕ) :
    (x * E x t (j + 1)) * (x * (E x t (j + 1) - x * E x t j)) =
      t * x ^ (2 * j + 2) + x ^ 2 * E x t j * (E x t (j + 2) - x * E x t (j + 1)) := by
  have h := casoratian x t j
  have hp : x ^ (2 * j + 2) = x ^ 2 * (x ^ 2) ^ j := by rw [← pow_mul, ← pow_add]; ring_nf
  rw [hp]
  linear_combination (x ^ 2) * h

/-- Even width `K = 2(j+2)`: `P = x (E_{k-1} + x E_{k-2})`, `Q = E_k - X E_{k-2}`, same `Q'`. -/
theorem congr_even (j : ℕ) :
    (x * (E x t (j + 1) + x * E x t j)) * (x * (E x t (j + 1) - x * E x t j)) =
      t * x ^ (2 * j + 2) + x ^ 2 * E x t j * (E x t (j + 2) - x ^ 2 * E x t j) := by
  have h := casoratian x t j
  have hp : x ^ (2 * j + 2) = x ^ 2 * (x ^ 2) ^ j := by rw [← pow_mul, ← pow_add]; ring_nf
  rw [hp]
  linear_combination (x ^ 2) * h

/-- `E_{m+1}(0) = -t (1-t)^m`, so `Q_K(0) ≠ 0` and `x` is a unit mod `Q_K`. -/
theorem E_at_zero (m : ℕ) : E (0 : A) t (m + 1) = -t * (1 - t) ^ m := by
  induction m with
  | zero => simp [E]
  | succ m ih =>
    rw [E_succ_succ, ih]
    ring

end Core

section Heilermann

variable {R : Type*} [CommRing R] (b lam : ℕ → R)

/-- Stieltjes table of the J-fraction with level weights `b` and down-step weights `lam`. -/
def S : ℕ → ℕ → R
  | 0, k => if k = 0 then 1 else 0
  | n + 1, 0 => b 0 * S n 0 + lam 1 * S n 1
  | n + 1, k + 1 => S n k + b (k + 1) * S n (k + 1) + lam (k + 2) * S n (k + 2)

/-- `Λ_k = lam 1 ⋯ lam k`. -/
def Lam (k : ℕ) : R := ∏ i ∈ Finset.range k, lam (i + 1)

theorem S_zero_succ (k : ℕ) : S b lam 0 (k + 1) = 0 := by simp [S]

theorem S_eq_zero : ∀ n k, n < k → S b lam n k = 0
  | 0, k + 1, _ => S_zero_succ b lam k
  | n + 1, k + 1, h => by
    simp only [S]
    rw [S_eq_zero n k (by omega), S_eq_zero n (k + 1) (by omega), S_eq_zero n (k + 2) (by omega)]
    ring

theorem S_diag : ∀ n, S b lam n n = 1
  | 0 => by simp [S]
  | n + 1 => by
    simp only [S]
    rw [S_diag n, S_eq_zero b lam n (n + 1) (by omega), S_eq_zero b lam n (n + 2) (by omega)]
    ring

theorem Lam_succ (k : ℕ) : Lam lam (k + 1) = Lam lam k * lam (k + 1) := by
  simp [Lam, Finset.prod_range_succ]

theorem shift (i j M : ℕ) (hi : i ≤ M) (hj : j ≤ M) :
    ∑ k ∈ Finset.range (M + 1), S b lam (i + 1) k * S b lam j k * Lam lam k =
      ∑ k ∈ Finset.range (M + 1), S b lam i k * S b lam (j + 1) k * Lam lam k := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [S]
  set u : ℕ → R := fun k => S b lam i k * S b lam j (k + 1) * Lam lam (k + 1)
  set v : ℕ → R := fun k => S b lam i (k + 1) * S b lam j k * Lam lam (k + 1)
  have hu : ∀ k, S b lam i k * S b lam j (k + 1) * Lam lam (k + 1) = u k := fun _ => rfl
  have hv : ∀ k, S b lam i (k + 1) * S b lam j k * Lam lam (k + 1) = v k := fun _ => rfl
  have key : ∀ k, (S b lam i k + b (k + 1) * S b lam i (k + 1) + lam (k + 2) * S b lam i (k + 2)) *
        S b lam j (k + 1) * Lam lam (k + 1) -
      S b lam i (k + 1) * (S b lam j k + b (k + 1) * S b lam j (k + 1) +
        lam (k + 2) * S b lam j (k + 2)) * Lam lam (k + 1) =
      (u k - u (k + 1)) - (v k - v (k + 1)) := by
    intro k
    simp only [u, v, Lam_succ lam (k + 1)]
    ring
  have hsum := Finset.sum_range_sub (fun k => u k - v k) M
  have hum : u M = 0 := by simp [u, S_eq_zero b lam j (M + 1) (by omega)]
  have hvm : v M = 0 := by simp [v, S_eq_zero b lam i (M + 1) (by omega)]
  rw [← sub_eq_zero, add_sub_add_comm, ← Finset.sum_sub_distrib]
  simp only [key]
  have h0 : (b 0 * S b lam i 0 + lam 1 * S b lam i 1) * S b lam j 0 * Lam lam 0 -
      S b lam i 0 * (b 0 * S b lam j 0 + lam 1 * S b lam j 1) * Lam lam 0 = v 0 - u 0 := by
    simp only [u, v, Lam, zero_add, Finset.prod_range_one, Finset.range_zero, Finset.prod_empty]
    ring
  rw [h0]
  have : ∀ k, (u k - u (k + 1)) - (v k - v (k + 1)) = -((fun k => u k - v k) (k + 1) - (fun k => u k - v k) k) := by
    intro k; ring
  simp only [this, Finset.sum_neg_distrib, hsum, hum, hvm]
  ring

theorem moments (N : ℕ) : ∀ i j, i + j ≤ N →
    ∑ k ∈ Finset.range (N + 1), S b lam i k * S b lam j k * Lam lam k = S b lam (i + j) 0 := by
  intro i
  induction i with
  | zero =>
    intro j _
    rw [Finset.sum_eq_single 0]
    · simp [S, Lam]
    · intro k _ hk; simp [S, hk]
    · simp
  | succ i ih =>
    intro j h
    rw [shift b lam i j N (by omega) (by omega), ih (j + 1) (by omega)]
    ring_nf

/-- Heilermann: the Hankel determinant of the moments `S n 0` is `∏_{k ≤ n} Λ_k`. -/
theorem heilermann (n : ℕ) :
    Matrix.det (fun i j : Fin (n + 1) => S b lam ((i : ℕ) + j) 0) =
      ∏ k ∈ Finset.range (n + 1), Lam lam k := by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i k => S b lam i k
  have hfac : (Matrix.of fun i j : Fin (n + 1) => S b lam ((i : ℕ) + j) 0) =
      L * Matrix.diagonal (fun k : Fin (n + 1) => Lam lam k) * L.transpose := by
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.of_apply, Matrix.transpose_apply, L]
    rw [Fin.sum_univ_eq_sum_range (fun k => S b lam i k * Lam lam k * S b lam j k) (n + 1),
      ← moments b lam (2 * n) i j (by omega)]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ 2 * n + 1))]
    · apply Finset.sum_congr rfl; intro k _; ring
    · intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      rw [S_eq_zero b lam i k (by omega)]; ring
  have hL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L (fun i k h => S_eq_zero b lam i k (OrderDual.toDual_lt_toDual.mp h))]
    simp [L, S_diag]
  change (Matrix.of fun i j : Fin (n + 1) => S b lam ((i : ℕ) + j) 0).det = _
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, hL, one_mul,
    mul_one, Fin.prod_univ_eq_prod_range (fun k => Lam lam k) (n + 1)]

end Heilermann

section Strip

theorem cb_eq_zero {m i : ℤ} (h : m < i) : cb m i = 0 := by
  unfold cb
  split_ifs with h1
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · rfl

theorem cb_nat (m i : ℕ) : cb m i = Nat.choose m i := by simp [cb]

/-- The `j ≠ 0` reflection terms vanish below the strip height: `a(n,K,t) = a(n,t)` for `n ≤ K`. -/
theorem a_eq_af (n K : ℕ) (hn : n ≤ K) : a n K = af n := by
  unfold a
  rw [Finset.sum_eq_single (0 : ℤ)]
  · unfold af
    apply Finset.sum_congr rfl
    intro l _
    have e1 : ((n : ℤ) + ((K : ℤ) - 2) * 0) / 2 = ((n / 2 : ℕ) : ℤ) := by omega
    have e2 : ((n : ℤ) + 1 - ((K : ℤ) - 2) * 0) / 2 = (((n + 1) / 2 : ℕ) : ℤ) := by omega
    rw [e1, e2, sub_zero, add_zero, cb_nat, cb_nat]
    simp
  · intro j _ hj0
    apply Finset.sum_eq_zero
    intro l _
    split_ifs with hjl
    · have h1 := le_abs_self j
      have h2 := neg_abs_le j
      have hprod : cb (((n : ℤ) + ((K : ℤ) - 2) * j) / 2) ((l : ℤ) - j) *
          cb (((n : ℤ) + 1 - ((K : ℤ) - 2) * j) / 2) ((l : ℤ) + j) = 0 := by
        rcases lt_or_gt_of_ne hj0 with hneg | hpos
        · have hKj : (K : ℤ) * j ≤ -K := by nlinarith
          rw [cb_eq_zero, zero_mul]
          rw [sub_mul]
          generalize (K : ℤ) * j = P at *
          omega
        · have hKj : (K : ℤ) * j ≥ K := by nlinarith
          rw [cb_eq_zero (i := (l : ℤ) + j), mul_zero]
          rw [sub_mul]
          generalize (K : ℤ) * j = P at *
          omega
      rw [hprod]
      simp
    · rfl
  · intro h
    simp at h

noncomputable def bq (k : ℕ) : ℤ[X] := if k = 0 then 1 else 0
noncomputable def lq (k : ℕ) : ℤ[X] := if k % 2 = 1 then X else 1

theorem lq_odd (i : ℕ) : lq (2 * i + 1) = X := by
  unfold lq
  split_ifs with h
  · rfl
  · omega
theorem lq_even (i : ℕ) : lq (2 * i) = 1 := by
  unfold lq
  split_ifs with h
  · omega
  · rfl

/-- `F(α,β,d) = Σ_j C(α,j) C(β,j+d) t^j`. -/
noncomputable def F (α β d : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (α + 1), Polynomial.C ((Nat.choose α j * Nat.choose β (j + d) : ℕ) : ℤ) * X ^ j

theorem F_coeff (α β d j : ℕ) : (F α β d).coeff j = ((Nat.choose α j * Nat.choose β (j + d) : ℕ) : ℤ) := by
  simp only [F, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · intro hj
    simp only [Finset.mem_range, not_lt] at hj
    simp [Nat.choose_eq_zero_of_lt (by omega : α < j)]

theorem af_coeff (n j : ℕ) : (af n).coeff j = ((Nat.choose (n / 2) j * Nat.choose ((n + 1) / 2) j : ℕ) : ℤ) := by
  simp only [af, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · intro hj
    simp only [Finset.mem_range, not_lt] at hj
    simp [Nat.choose_eq_zero_of_lt (by omega : n / 2 < j)]

theorem P1 (α β d : ℕ) : F (α + 1) β d = F α β d + X * F α β (d + 1) := by
  ext j
  rcases j with _ | j
  · simp [F_coeff]
  · rw [coeff_add, coeff_X_mul, F_coeff, F_coeff, F_coeff, Nat.choose_succ_succ,
      show j + (d + 1) = j + 1 + d by ring]
    push_cast
    ring

theorem P2 (α β d : ℕ) : F α (β + 1) (d + 1) = F α β (d + 1) + F α β d := by
  ext j
  rw [coeff_add, F_coeff, F_coeff, F_coeff, show j + (d + 1) = (j + d) + 1 by ring, Nat.choose_succ_succ]
  push_cast
  ring

theorem P3 (α β : ℕ) : F α (β + 1) 0 = F α β 0 + X * F β α 1 := by
  ext j
  rcases j with _ | j
  · simp [F_coeff]
  · simp only [coeff_add, coeff_X_mul, F_coeff, add_zero]
    rw [Nat.choose_succ_succ β j]
    push_cast
    ring

theorem T_succ_zero (n : ℕ) : S bq lq (n + 1) 0 = S bq lq n 0 + X * S bq lq n 1 := by
  simp [S, bq, lq]

theorem T_succ_succ (n k : ℕ) : S bq lq (n + 1) (k + 1) = S bq lq n k + lq (k + 2) * S bq lq n (k + 2) := by
  simp [S, bq]

theorem evenToOdd (m : ℕ)
    (h : ∀ i, S bq lq (2 * m) (2 * i) = F m m i ∧ S bq lq (2 * m) (2 * i + 1) = F m m (i + 1)) (i : ℕ) :
    S bq lq (2 * m + 1) (2 * i) = F (m + 1) m i ∧ S bq lq (2 * m + 1) (2 * i + 1) = F m (m + 1) (i + 1) := by
  constructor
  · rcases i with _ | i
    · have h0 : S bq lq (2 * m) 0 = F m m 0 := by simpa using (h 0).1
      have h1 : S bq lq (2 * m) 1 = F m m 1 := by simpa using (h 0).2
      rw [Nat.mul_zero, T_succ_zero, h0, h1, P1]
    · rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring, T_succ_succ, show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring,
        (h i).2, (h (i + 1)).2, lq_odd, P1]
  · rw [T_succ_succ, show 2 * i + 2 = 2 * (i + 1) by ring, (h i).1, (h (i + 1)).1, lq_even, P2]
    ring

theorem oddToEven (m : ℕ)
    (h : ∀ i, S bq lq (2 * m + 1) (2 * i) = F (m + 1) m i ∧
      S bq lq (2 * m + 1) (2 * i + 1) = F m (m + 1) (i + 1)) (i : ℕ) :
    S bq lq (2 * (m + 1)) (2 * i) = F (m + 1) (m + 1) i ∧
      S bq lq (2 * (m + 1)) (2 * i + 1) = F (m + 1) (m + 1) (i + 1) := by
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
  constructor
  · rcases i with _ | i
    · have h0 : S bq lq (2 * m + 1) 0 = F (m + 1) m 0 := by simpa using (h 0).1
      have h1 : S bq lq (2 * m + 1) 1 = F m (m + 1) 1 := by simpa using (h 0).2
      rw [Nat.mul_zero, T_succ_zero, h0, h1, P3]
    · rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring, T_succ_succ, show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring,
        (h i).2, (h (i + 1)).2, lq_odd, P1]
  · rw [T_succ_succ, show 2 * i + 2 = 2 * (i + 1) by ring, (h i).1, (h (i + 1)).1, lq_even, P2]
    ring

theorem closed (m : ℕ) : ∀ i, S bq lq (2 * m) (2 * i) = F m m i ∧ S bq lq (2 * m) (2 * i + 1) = F m m (i + 1) := by
  induction m with
  | zero =>
    intro i
    rcases i with _ | i
    · simp [S, F]
    · simp only [Nat.mul_zero]
      constructor
      · rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring, S_zero_succ bq lq]
        simp [F]
      · rw [S_zero_succ bq lq]
        simp [F]
  | succ m ih => exact oddToEven m (evenToOdd m ih)

theorem S_zero_eq_af (n : ℕ) : S bq lq n 0 = af n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show (0 : ℕ) = 2 * 0 by rfl, ((closed m) 0).1]
    ext j
    rw [F_coeff, af_coeff, show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega, add_zero]
  · rw [show (0 : ℕ) = 2 * 0 by rfl, (evenToOdd m (closed m) 0).1]
    ext j
    rw [F_coeff, af_coeff, show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      add_zero, mul_comm]

theorem Lam_lq (k : ℕ) : Lam lq k = X ^ ((k + 1) / 2) := by
  induction k with
  | zero => simp [Lam]
  | succ k ih =>
    rw [Lam_succ, ih]
    unfold lq
    split_ifs with hk
    · rw [← pow_succ, show (k + 1 + 1) / 2 = (k + 1) / 2 + 1 by omega]
    · rw [mul_one, show (k + 1 + 1) / 2 = (k + 1) / 2 by omega]

theorem sum_half (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (k + 1) / 2 = (n + 1) / 2 * ((n + 2) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show (n + 1 + 1) / 2 = (n + 2) / 2 by rfl,
      show (n + 1 + 2) / 2 = (n + 1) / 2 + 1 by omega]
    ring

theorem sq_div_four (n : ℕ) : (n + 1) ^ 2 / 4 = (n + 1) / 2 * ((n + 2) / 2) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 2) / 2 = m + 1 by omega,
      show (2 * m + 1) ^ 2 = 1 + 4 * (m * (m + 1)) by ring, Nat.add_mul_div_left _ _ (by norm_num)]
    norm_num
  · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1 + 2) / 2 = m + 1 by omega,
      show (2 * m + 1 + 1) ^ 2 = 0 + 4 * ((m + 1) * (m + 1)) by ring, Nat.add_mul_div_left _ _ (by norm_num)]
    norm_num

theorem hankel_af (n : ℕ) :
    Matrix.det (fun i j : Fin (n + 1) => af ((i : ℕ) + j)) = X ^ ((n + 1) ^ 2 / 4) := by
  have := heilermann bq lq n
  simp only [S_zero_eq_af] at this
  rw [this, Finset.prod_congr rfl (fun k _ => Lam_lq k), Finset.prod_pow_eq_pow_sum, sum_half, sq_div_four]

/-- Part 1 of the theorem: `d(n,K,t) = t^⌊(n+1)²/4⌋` for `n ≤ k`, any `K ≥ 2k`. -/
theorem part1 (k K n : ℕ) (hK : 2 * k ≤ K) (hn : n ≤ k) : d n K = X ^ ((n + 1) ^ 2 / 4) := by
  unfold d hankel
  split_ifs with h
  · omega
  show Matrix.det (fun i j : Fin (n + 1) => a ((i : ℕ) + j + 0) K) = _
  rw [← hankel_af n]
  congr 1
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [add_zero, a_eq_af _ _ (by omega)]

end Strip

/-!
## Part 2: `d(n,K,t) = 0` for `n ≥ 2k`

Write `a(n,K,t)` as a constant term in the Laurent series ring `ℤ[t]((y))`: with `p = 1 + 1/y`,
`q = 1 + t y`, each `j`-summand is `(-1)^j t^|j| CT[q^A p^B y^{2|j|}]` (`bridge`, `a_eq_ct`), and the
sum `Γ_n` over `j` satisfies `Γ_{n+2} = pq Γ_n`. Multiplying the recurrence operator of `Q_K` by the
unit `q - p` makes the sum over `j` telescope (`tele_odd`, `tele_even`); what survives is
`(q - p) W` with `CT[W] = 0` (`ct_Wf`) plus terms of high order in `y`. So `Σ_i [x^i]Q_K a(n+i) = 0`
for all `n`, and a Hankel matrix of size `> deg Q_K = 2k` has a kernel vector (`hankel_det_zero`).
-/
namespace Part2Proof

abbrev R := ℤ[X]
abbrev LS := HahnSeries ℤ R

noncomputable def tt : R := Polynomial.X

noncomputable abbrev ofPS : PowerSeries R →+* LS := HahnSeries.ofPowerSeries ℤ R

noncomputable def ct (f : LS) : R := f.coeff 0

theorem ct_add (f g : LS) : ct (f + g) = ct f + ct g := by simp [ct]
theorem ct_sub (f g : LS) : ct (f - g) = ct f - ct g := by simp [ct]
theorem ct_neg (f : LS) : ct (-f) = - ct f := by simp [ct]
theorem ct_C_mul (c : R) (f : LS) : ct (HahnSeries.C c * f) = c * ct f := by
  simp [ct]
theorem ct_smul (c : R) (f : LS) : ct (c • f) = c * ct f := by simp [ct]
theorem ct_sum {ι : Type*} (s : Finset ι) (f : ι → LS) : ct (∑ i ∈ s, f i) = ∑ i ∈ s, ct (f i) := by
  simp [ct, HahnSeries.coeff_sum]

noncomputable def oPS : (PowerSeries R)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp) : IsUnit (1 + PowerSeries.X : PowerSeries R)).unit

noncomputable def qPS : (PowerSeries R)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp) :
    IsUnit (1 + PowerSeries.C tt * PowerSeries.X : PowerSeries R)).unit

theorem oPS_val : (oPS : PowerSeries R) = 1 + PowerSeries.X := rfl
theorem qPS_val : (qPS : PowerSeries R) = 1 + PowerSeries.C tt * PowerSeries.X := rfl

noncomputable def phi : (PowerSeries R)ˣ →* LSˣ := Units.map (ofPS : PowerSeries R →* LS)

noncomputable def yU : LSˣ where
  val := HahnSeries.single 1 1
  inv := HahnSeries.single (-1) 1
  val_inv := by rw [HahnSeries.single_mul_single]; simp
  inv_val := by rw [HahnSeries.single_mul_single]; simp

theorem yU_zpow (z : ℤ) : ((yU ^ z : LSˣ) : LS) = HahnSeries.single z 1 := by
  rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]
    show (HahnSeries.single (1:ℤ) (1:R)) ^ m = _
    rw [HahnSeries.single_pow]; simp
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    show (HahnSeries.single (-1:ℤ) (1:R)) ^ m = _
    rw [HahnSeries.single_pow]; simp

noncomputable def pU : LSˣ := phi oPS * yU⁻¹
noncomputable def qU : LSˣ := phi qPS

/-- `q^a p^b y^s`. -/
noncomputable def mono (a b s : ℤ) : LS := ((qU ^ a * pU ^ b * yU ^ s : LSˣ) : LS)

theorem mono_mul (a b s a' b' s' : ℤ) :
    mono a b s * mono a' b' s' = mono (a + a') (b + b') (s + s') := by
  unfold mono
  rw [← Units.val_mul]
  congr 1
  rw [zpow_add, zpow_add, zpow_add, mul_mul_mul_comm (qU ^ a * pU ^ b) (yU ^ s) (qU ^ a' * pU ^ b'),
    mul_mul_mul_comm (qU ^ a) (pU ^ b) (qU ^ a') (pU ^ b')]

theorem mono_eq (a b s : ℤ) :
    mono a b s = ofPS ((qPS ^ a * oPS ^ b : (PowerSeries R)ˣ) : PowerSeries R) * HahnSeries.single (s - b) 1 := by
  rw [← yU_zpow]
  have : ofPS ((qPS ^ a * oPS ^ b : (PowerSeries R)ˣ) : PowerSeries R) =
      ((phi (qPS ^ a * oPS ^ b) : LSˣ) : LS) := rfl
  rw [this, ← Units.val_mul]
  unfold mono
  congr 1
  rw [map_mul, map_zpow, map_zpow, pU, qU]
  rw [show (phi oPS * yU⁻¹) ^ b = phi oPS ^ b * yU ^ (-b) from by
    rw [mul_zpow (phi oPS) yU⁻¹ b, inv_zpow']]
  rw [sub_eq_add_neg, zpow_add, mul_comm (yU ^ s) (yU ^ (-b))]
  simp only [mul_assoc]

theorem ct_mono (a b s : ℤ) :
    ct (mono a b s) = (ofPS ((qPS ^ a * oPS ^ b : (PowerSeries R)ˣ) : PowerSeries R)).coeff (b - s) := by
  rw [mono_eq, ct]
  have := HahnSeries.coeff_mul_single_add (r := (1:R))
    (x := ofPS ((qPS ^ a * oPS ^ b : (PowerSeries R)ˣ) : PowerSeries R)) (a := b - s) (b := s - b)
  rw [show b - s + (s - b) = 0 by ring, mul_one] at this
  exact this

theorem ct_mono_zero (a b s : ℤ) (h : b < s) : ct (mono a b s) = 0 := by
  rw [ct_mono]
  rw [PowerSeries.coeff_coe, if_pos (by omega)]

theorem ct_mono_nat (a b : ℕ) (s : ℤ) (h : s ≤ b) :
    ct (mono a b s) = ((1 + C tt * X) ^ a * (1 + X) ^ b : R[X]).coeff (b - s).toNat := by
  rw [ct_mono]
  have hv : ((qPS ^ (a:ℤ) * oPS ^ (b:ℤ) : (PowerSeries R)ˣ) : PowerSeries R) =
      (((1 + C tt * X) ^ a * (1 + X) ^ b : R[X]) : PowerSeries R) := by
    rw [zpow_natCast, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      qPS_val, oPS_val]
    simp
  rw [hv]
  rw [PowerSeries.coeff_coe, if_neg (by omega), Polynomial.coeff_coe]
  congr 1
  omega


theorem mono_zero : mono 0 0 0 = 1 := by simp [mono]

theorem mono_y (s : ℤ) : mono 0 0 s = HahnSeries.single s 1 := by
  simp [mono, yU_zpow]

theorem p_val : mono 0 1 0 = 1 + HahnSeries.single (-1) 1 := by
  have h : mono 0 1 0 = ofPS (1 + PowerSeries.X) * HahnSeries.single (-1) 1 := by
    rw [mono_eq]; simp [oPS_val]
  rw [h, map_add, map_one, ofPS, HahnSeries.ofPowerSeries_X, add_mul, one_mul,
    HahnSeries.single_mul_single]
  simp [add_comm]

theorem q_val : mono 1 0 0 = 1 + HahnSeries.C tt * HahnSeries.single 1 1 := by
  have h : mono 1 0 0 = ofPS (1 + PowerSeries.C tt * PowerSeries.X) * HahnSeries.single 0 1 := by
    rw [mono_eq]; simp [qPS_val]
  rw [h, map_add, map_one, map_mul, ofPS, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C]
  simp

theorem p_sub_one : mono 0 1 0 - 1 = mono 0 0 (-1) := by
  rw [p_val, mono_y]; ring

theorem q_sub_one : mono 1 0 0 - 1 = HahnSeries.C tt * mono 0 0 1 := by
  rw [q_val, mono_y]; ring

theorem pq_rel : (mono 0 1 0 - 1) * (mono 1 0 0 - 1) = HahnSeries.C tt := by
  rw [p_sub_one, q_sub_one, mul_left_comm, mono_mul]; simp [mono_zero]

theorem L_eq : mono 0 1 0 * mono 1 0 0 = mono 1 1 0 := by rw [mono_mul]; simp

/-- The E-polynomials of PROOF.md, in `X = x²`. -/
noncomputable def Ep : ℕ → R[X]
  | 0 => 1
  | 1 => X - C tt
  | (m + 2) => (X + C (1 - tt)) * Ep (m + 1) - X * Ep m

noncomputable abbrev Lm : LS := mono 1 1 0

/-- Evaluate a polynomial in `X` at `L = pq`. -/
noncomputable def evL (P : R[X]) : LS := P.eval₂ HahnSeries.C Lm

theorem evL_Ep_succ_succ (m : ℕ) :
    evL (Ep (m + 2)) = (Lm + 1 - HahnSeries.C tt) * evL (Ep (m + 1)) - Lm * evL (Ep m) := by
  simp only [Ep, evL, eval₂_mul, eval₂_sub, eval₂_add, eval₂_X, eval₂_C, eval₂_one, map_sub, map_one]
  ring

theorem Ep_rel_p (m : ℕ) :
    evL (Ep (m + 1)) - mono 0 1 0 * evL (Ep m) = mono m 0 0 * (mono 1 0 0 - 1) := by
  have hpq := pq_rel
  have hL := L_eq
  induction m with
  | zero =>
    simp only [Ep, evL, eval₂_sub, eval₂_X, eval₂_C, eval₂_one, mul_one, Nat.cast_zero, mono_zero, one_mul]
    linear_combination hpq - hL
  | succ m ih =>
    rw [evL_Ep_succ_succ]
    have hm : mono ((m + 1 : ℕ) : ℤ) 0 0 = mono 1 0 0 * mono m 0 0 := by
      rw [mono_mul]; congr 1; push_cast; ring
    rw [hm, mul_assoc, ← ih]
    linear_combination (evL (Ep (m + 1))) * hpq - evL (Ep (m + 1)) * hL + evL (Ep m) * hL

theorem Ep_rel_q (m : ℕ) :
    evL (Ep (m + 1)) - mono 1 0 0 * evL (Ep m) = mono 0 m 0 * (mono 0 1 0 - 1) := by
  have hpq := pq_rel
  have hL := L_eq
  induction m with
  | zero =>
    simp only [Ep, evL, eval₂_sub, eval₂_X, eval₂_C, eval₂_one, mul_one, Nat.cast_zero, mono_zero, one_mul]
    linear_combination hpq - hL
  | succ m ih =>
    rw [evL_Ep_succ_succ]
    have hm : mono 0 ((m + 1 : ℕ) : ℤ) 0 = mono 0 1 0 * mono 0 m 0 := by
      rw [mono_mul]; congr 1; push_cast; ring
    rw [hm, mul_assoc, ← ih]
    linear_combination (evL (Ep (m + 1))) * hpq - evL (Ep (m + 1)) * hL + evL (Ep m) * hL

theorem Ep_deg : ∀ m, (Ep m).natDegree ≤ m ∧ (Ep m).coeff m = 1
  | 0 => by simp [Ep]
  | 1 => by
    constructor
    · simp only [Ep]; compute_degree!
    · simp [Ep, coeff_X]
  | (m + 2) => by
    obtain ⟨h1, h1'⟩ := Ep_deg (m + 1)
    obtain ⟨h0, h0'⟩ := Ep_deg m
    constructor
    · simp only [Ep]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_mul_le).trans ?_
        have : (X + C (1 - tt) : R[X]).natDegree ≤ 1 := by compute_degree
        omega
      · refine (natDegree_mul_le).trans ?_
        have : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
        omega
    · simp only [Ep, coeff_sub, add_mul, coeff_add, coeff_X_mul, coeff_C_mul]
      rw [h1',
        coeff_eq_zero_of_natDegree_lt (show (Ep (m + 1)).natDegree < m + 1 + 1 by omega),
        coeff_eq_zero_of_natDegree_lt (show (Ep m).natDegree < m + 1 by omega)]
      ring


/-- A Hankel determinant vanishes once its size exceeds the order of a linear recurrence. -/
theorem hankel_det_zero (c : ℕ → R) (M N : ℕ) (v : ℕ → R) (hv : v M ≠ 0) (hMN : M ≤ N)
    (hrec : ∀ n, ∑ i ∈ Finset.range (M + 1), v i * c (n + i) = 0) :
    Matrix.det (Matrix.of fun i j : Fin (N + 1) => c ((i : ℕ) + j)) = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => if (j : ℕ) ≤ M then v j else 0, ?_, ?_⟩
  · intro h
    have := congrFun h ⟨M, by omega⟩
    simp only [le_refl, if_true, Pi.zero_apply] at this
    exact hv this
  · funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j => c (i + j) * if j ≤ M then v j else 0) (N + 1),
      ← Finset.sum_range_add_sum_Ico _ (show M + 1 ≤ N + 1 by omega),
      Finset.sum_eq_zero (s := Finset.Ico _ _) (fun j hj => by
        simp only [Finset.mem_Ico] at hj; simp [show ¬ j ≤ M by omega]),
      add_zero]
    refine Eq.trans ?_ (hrec i)
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    simp [show j ≤ M by omega, mul_comm]

theorem coeff_one_add_CX_pow (c : R) (u i : ℕ) :
    ((1 + C c * X : R[X]) ^ u).coeff i = c ^ i * (u.choose i : R) := by
  rw [add_comm, add_pow, finset_sum_coeff]
  simp only [one_pow, mul_one, mul_pow, ← C_pow, coeff_mul_natCast, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hi; simp only [Finset.mem_range, not_lt] at hi
    simp [Nat.choose_eq_zero_of_lt (show u < i by omega)]


theorem coeff_prod (u w c : ℕ) :
    ((1 + C tt * X : R[X]) ^ u * (1 + X) ^ w).coeff c =
      ∑ i ∈ Finset.range (c + 1), (Polynomial.X : R) ^ i * ((u.choose i * w.choose (c - i) : ℕ) : R) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_one_add_CX_pow, coeff_one_add_X_pow, tt]
  push_cast; ring

theorem coeff_sum_X_pow (k : ℕ → ℕ) (c e : ℕ) :
    (∑ i ∈ Finset.range (c + 1), (Polynomial.X : R) ^ i * ((k i : ℕ) : R)).coeff e =
      if e ≤ c then (k e : ℤ) else 0 := by
  rw [finset_sum_coeff]
  simp only [coeff_X_pow_mul', coeff_natCast_ite]
  split_ifs with he
  · rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hb
      split_ifs <;> first | rfl | omega
    · intro h; simp at h; omega
  · refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_range] at hi
    simp; omega

/-- The bridge from Cigler's binomial sum to a constant term: for `w ≤ n`,
`Σ_{J ≤ l ≤ n} C(u, l-J) C(w, l+J) t^l = t^J · CT[q^u p^w y^{2J}]`. -/
theorem bridge (u J n : ℕ) (w : ℤ) (hw : w ≤ n) :
    (∑ l ∈ Finset.range (n + 1),
      if (J : ℤ) ≤ l then C (((cb u ((l : ℤ) - J) * cb w ((l : ℤ) + J) : ℕ) : ℤ)) * X ^ l else 0) =
      tt ^ J * ct (mono u w (2 * J)) := by
  ext d
  have hc : ∀ l : ℕ, (if (J : ℤ) ≤ l then C (((cb u ((l : ℤ) - J) * cb w ((l : ℤ) + J) : ℕ) : ℤ)) * X ^ l
      else (0 : R)).coeff d = if (J : ℤ) ≤ l then (if d = l then ((cb u ((l : ℤ) - J) * cb w ((l : ℤ) + J) : ℕ) : ℤ) else 0) else 0 := by
    intro l
    by_cases h1 : (J : ℤ) ≤ l
    · rw [if_pos h1, if_pos h1, coeff_C_mul_X_pow]
    · rw [if_neg h1, if_neg h1, coeff_zero]
  have hL : (∑ l ∈ Finset.range (n + 1),
      if (J : ℤ) ≤ l then C (((cb u ((l : ℤ) - J) * cb w ((l : ℤ) + J) : ℕ) : ℤ)) * X ^ l else (0 : R)).coeff d
      = if d ≤ n ∧ J ≤ d then ((cb u ((d : ℤ) - J) * cb w ((d : ℤ) + J) : ℕ) : ℤ) else 0 := by
    rw [finset_sum_coeff]
    simp only [hc]
    by_cases hdn : d ≤ n
    · rw [Finset.sum_eq_single d]
      · by_cases h2 : (J : ℤ) ≤ d
        · rw [if_pos h2, if_pos rfl, if_pos ⟨hdn, by omega⟩]
        · rw [if_neg h2, if_neg (by omega)]
      · intro b _ hb
        split_ifs <;> first | rfl | omega
      · intro h; simp at h; omega
    · rw [if_neg (by omega)]
      refine Finset.sum_eq_zero fun l hl => ?_
      simp only [Finset.mem_range] at hl
      split_ifs <;> first | rfl | omega
  rw [hL]
  rcases lt_or_ge w 0 with hw0 | hw0
  · rw [ct_mono_zero _ _ _ (by omega)]
    simp [cb, show ¬ (0 ≤ w) by omega]
  obtain ⟨w', rfl⟩ := Int.eq_ofNat_of_zero_le hw0
  rcases lt_or_ge (w' : ℤ) (2 * J) with h2 | h2
  · rw [ct_mono_zero _ _ _ h2]
    simp only [mul_zero, coeff_zero]
    split_ifs with h
    · simp only [cb, Int.toNat_natCast]
      rw [if_pos (by omega), if_pos (by omega),
        show ((d : ℤ) + J).toNat = d + J by omega, Nat.choose_eq_zero_of_lt (n := w') (by omega)]
      simp
    · rfl
  rw [ct_mono_nat _ _ _ h2, coeff_prod, tt, coeff_X_pow_mul', coeff_sum_X_pow,
    show ((w' : ℤ) - 2 * J).toNat = w' - 2 * J by omega]
  simp only [cb, Int.toNat_natCast]
  by_cases hJd : J ≤ d
  · rw [if_pos hJd]
    by_cases hdc : d - J ≤ w' - 2 * J
    · rw [if_pos hdc, if_pos ⟨by omega, hJd⟩, if_pos (by omega), if_pos (by omega),
        show ((d : ℤ) - J).toNat = d - J by omega,
        show ((d : ℤ) + J).toNat = d + J by omega, show w' - 2 * J - (d - J) = w' - (d + J) by omega,
        Nat.choose_symm (by omega)]
    · rw [if_neg hdc]
      by_cases hdn : d ≤ n
      · rw [if_pos ⟨hdn, hJd⟩, if_pos (by omega), if_pos (by omega),
          show ((d : ℤ) + J).toNat = d + J by omega, Nat.choose_eq_zero_of_lt (n := w') (by omega)]
        simp
      · rw [if_neg (by omega)]
  · rw [if_neg hJd, if_neg (by omega)]


theorem sum_Icc_split {M : Type*} [AddCommMonoid M] (F : ℤ → M) (n : ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n, F j =
      ∑ i ∈ Finset.range (n + 1), F i + ∑ i ∈ Finset.range n, F (-((i : ℤ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert ((n + 1 : ℕ) : ℤ) (insert (-((n : ℤ) + 1)) (Finset.Icc (-(n : ℤ)) n)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [hs, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
      Finset.sum_range_succ (fun i : ℕ => F (i : ℤ)) (n + 1),
      Finset.sum_range_succ (fun i : ℕ => F (-((i : ℤ) + 1))) n]
    simp only [Nat.cast_add, Nat.cast_one]
    abel

def al (c n e i : ℕ) : ℕ := (n + c * i + e) / 2

/-- The `i`-th term of the Laurent sum; `e = 0` is `j = i`, `e = 1` is `j = -i`. -/
noncomputable def rho (c n e i : ℕ) : LS :=
  HahnSeries.C ((-1 : R) ^ i * tt ^ i) * mono (al c n e i) ((n : ℤ) - al c n e i) (2 * i)

noncomputable def Gam (c n N : ℕ) : LS :=
  ∑ i ∈ Finset.range (N + 1), (rho c n 0 i + rho c n 1 (i + 1))

theorem inner_eq (s : ℤ) (u J n : ℕ) (w : ℤ) (hw : w ≤ n) :
    (∑ l ∈ Finset.range (n + 1),
      if (J : ℤ) ≤ l then C (s * ((cb u ((l : ℤ) - J) * cb w ((l : ℤ) + J) : ℕ) : ℤ)) * X ^ l else 0) =
      C s * (tt ^ J * ct (mono u w (2 * J))) := by
  rw [← bridge u J n w hw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp [mul_assoc]

theorem ct_rho (c n e i : ℕ) : ct (rho c n e i) = (-1) ^ i * tt ^ i * ct (mono (al c n e i) ((n : ℤ) - al c n e i) (2 * i)) := by
  rw [rho, ct_C_mul]

theorem ct_rho_zero (c n e i : ℕ) (h : n < i) : ct (rho c n e i) = 0 := by
  rw [ct_rho, ct_mono_zero _ _ _ (by omega), mul_zero]

theorem a_eq_ct_n (K n : ℕ) (hK : 2 ≤ K) :
    a n K = ∑ i ∈ Finset.range (n + 1), ct (rho (K - 2) n 0 i) +
      ∑ i ∈ Finset.range n, ct (rho (K - 2) n 1 (i + 1)) := by
  rw [a, sum_Icc_split]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ct_rho, show (-1 : R) ^ i * tt ^ i * ct (mono (al (K - 2) n 0 i) ((n : ℤ) - al (K - 2) n 0 i) (2 * i))
      = C ((-1 : ℤ) ^ i) * (tt ^ i * ct (mono (al (K - 2) n 0 i) ((n : ℤ) - al (K - 2) n 0 i) (2 * i))) by
        simp [mul_assoc],
      ← inner_eq _ _ _ n _ (by omega)]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hm : ((K : ℤ) - 2) * (i : ℤ) = (((K - 2) * i : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hK]; ring
    have habs : |(i : ℤ)| = i := abs_of_nonneg (by omega)
    rw [habs, Int.natAbs_natCast, hm]
    have key : cb (((n : ℤ) + (((K - 2) * i : ℕ) : ℤ)) / 2) ((l : ℤ) - i) *
        cb (((n : ℤ) + 1 - (((K - 2) * i : ℕ) : ℤ)) / 2) ((l : ℤ) + i) =
        cb ((al (K - 2) n 0 i : ℕ) : ℤ) ((l : ℤ) - i) * cb ((n : ℤ) - al (K - 2) n 0 i) ((l : ℤ) + i) := by
      unfold al
      congr 2 <;> omega
    rw [key]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ct_rho, show (-1 : R) ^ (i + 1) * tt ^ (i + 1) *
        ct (mono (al (K - 2) n 1 (i + 1)) ((n : ℤ) - al (K - 2) n 1 (i + 1)) (2 * (i + 1 : ℕ)))
      = C ((-1 : ℤ) ^ (i + 1)) * (tt ^ (i + 1) *
        ct (mono (al (K - 2) n 1 (i + 1)) ((n : ℤ) - al (K - 2) n 1 (i + 1)) (2 * (i + 1 : ℕ)))) by
        simp [mul_assoc],
      ← inner_eq _ _ _ n _ (by omega)]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hm : ((K : ℤ) - 2) * (-((i : ℤ) + 1)) = -((((K - 2) * (i + 1) : ℕ) : ℤ)) := by
      push_cast [Nat.cast_sub hK]; ring
    have habs : |(-((i : ℤ) + 1))| = ((i + 1 : ℕ) : ℤ) := by
      rw [abs_neg]; push_cast; exact abs_of_nonneg (by omega)
    have hna : (-((i : ℤ) + 1)).natAbs = i + 1 := by omega
    rw [habs, hna, hm]
    have key : cb (((n : ℤ) + -((((K - 2) * (i + 1) : ℕ) : ℤ))) / 2) ((l : ℤ) - -((i : ℤ) + 1)) *
        cb (((n : ℤ) + 1 - -((((K - 2) * (i + 1) : ℕ) : ℤ))) / 2) ((l : ℤ) + -((i : ℤ) + 1)) =
        cb ((al (K - 2) n 1 (i + 1) : ℕ) : ℤ) ((l : ℤ) - ((i + 1 : ℕ) : ℤ)) *
        cb ((n : ℤ) - al (K - 2) n 1 (i + 1)) ((l : ℤ) + ((i + 1 : ℕ) : ℤ)) := by
      rw [mul_comm]
      unfold al
      congr 2 <;> push_cast <;> omega
    rw [key]

theorem a_eq_ct (K n N : ℕ) (hK : 2 ≤ K) (hN : n ≤ N) : a n K = ct (Gam (K - 2) n N) := by
  rw [a_eq_ct_n K n hK, Gam, ct_sum]
  simp only [ct_add, Finset.sum_add_distrib]
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ (fun i => ct (rho (K - 2) n 1 (i + 1))) n, ct_rho_zero _ _ _ _ (by omega),
      add_zero]
  | succ N hN ih =>
    rw [ih, Finset.sum_range_succ (fun i => ct (rho (K - 2) n 0 i)) (N + 1),
      Finset.sum_range_succ (fun i => ct (rho (K - 2) n 1 (i + 1))) (N + 1),
      ct_rho_zero _ _ _ _ (by omega), ct_rho_zero _ _ _ _ (by omega), add_zero, add_zero]


theorem rho_shift (c n e i : ℕ) : rho c (n + 2) e i = Lm * rho c n e i := by
  rw [rho, rho, mul_left_comm, mono_mul]
  congr 2
  · unfold al; push_cast; omega
  · unfold al; push_cast; omega
  · ring

theorem Gam_shift (c n N : ℕ) : Gam c (n + 2) N = Lm * Gam c n N := by
  simp only [Gam, Finset.mul_sum, mul_add, rho_shift]

/-- `f` has no terms below `y^s`. -/
def VB (s : ℤ) (f : LS) : Prop := ∀ i < s, f.coeff i = 0

theorem VB_iff (s : ℤ) (f : LS) : VB s f ↔ (s : WithTop ℤ) ≤ f.orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  exact ⟨fun h j hj => h j (by exact_mod_cast hj), fun h j hj => h j (by exact_mod_cast hj)⟩

theorem VB_mul {s s' : ℤ} {f g : LS} (hf : VB s f) (hg : VB s' g) : VB (s + s') (f * g) := by
  rw [VB_iff] at *
  exact (WithTop.coe_add s s' ▸ add_le_add hf hg).trans HahnSeries.orderTop_add_le_mul

theorem VB_add {s : ℤ} {f g : LS} (hf : VB s f) (hg : VB s g) : VB s (f + g) := fun i hi => by
  simp [hf i hi, hg i hi]

theorem VB_sub {s : ℤ} {f g : LS} (hf : VB s f) (hg : VB s g) : VB s (f - g) := fun i hi => by
  simp [hf i hi, hg i hi]

theorem VB_neg {s : ℤ} {f : LS} (hf : VB s f) : VB s (-f) := fun i hi => by simp [hf i hi]

theorem VB_C_mul {s : ℤ} (c : R) {f : LS} (hf : VB s f) : VB s (HahnSeries.C c * f) := fun i hi => by
  simp [hf i hi]

theorem VB_mono_le {s s' : ℤ} {f : LS} (h : s' ≤ s) (hf : VB s f) : VB s' f := fun i hi => hf i (by omega)

theorem VB_ofPS_single (x : PowerSeries R) (d : ℤ) (r : R) : VB d (ofPS x * HahnSeries.single d r) := by
  intro i hi
  have := HahnSeries.coeff_mul_single_add (r := r) (x := ofPS x) (a := i - d) (b := d)
  rw [sub_add_cancel] at this
  rw [this, PowerSeries.coeff_coe, if_pos (by omega), zero_mul]

theorem VB_mono (a b s : ℤ) : VB (s - b) (mono a b s) := by
  rw [mono_eq]; exact VB_ofPS_single _ _ _

theorem ct_VB {f : LS} (h : VB 1 f) : ct f = 0 := h 0 one_pos

/-- `1 - t X²` as a power-series unit. -/
noncomputable def wPS : (PowerSeries R)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp) :
    IsUnit (1 - PowerSeries.C tt * PowerSeries.X ^ 2 : PowerSeries R)).unit

/-- `q - p = t y - 1/y = -y⁻¹ (1 - t y²)`, a unit. -/
noncomputable def qmp : LSˣ := -(yU⁻¹ * phi wPS)

theorem qmp_val : (qmp : LS) = mono 1 0 0 - mono 0 1 0 := by
  rw [q_val, p_val]
  have h1 : ((yU⁻¹ : LSˣ) : LS) = HahnSeries.single (-1) 1 := by
    rw [← zpow_neg_one, yU_zpow]
  have h2 : ((phi wPS : LSˣ) : LS) = ofPS (1 - PowerSeries.C tt * PowerSeries.X ^ 2) := rfl
  simp only [qmp, Units.val_neg, Units.val_mul, h1, h2, map_sub, map_one, map_mul, map_pow, ofPS,
    HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, HahnSeries.single_pow]
  rw [mul_sub, mul_one, mul_left_comm, HahnSeries.single_mul_single]
  simp only [one_pow, mul_one, nsmul_eq_mul]
  norm_num

theorem VB_qmp_inv : VB 1 ((qmp⁻¹ : LSˣ) : LS) := by
  have : ((qmp⁻¹ : LSˣ) : LS) = -(ofPS ((wPS⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) * HahnSeries.single 1 1) := by
    have hinv : qmp⁻¹ = -(phi wPS⁻¹ * yU) := by
      refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
      have h : (yU⁻¹ * phi wPS) * (phi wPS⁻¹ * yU) = 1 := by rw [map_inv]; group
      have h' := congrArg Units.val h
      simp only [Units.val_mul, Units.val_one] at h'
      simp only [qmp, Units.val_mul, Units.val_neg, Units.val_one]
      rw [neg_mul_neg]; exact h'
    rw [hinv]
    simp only [Units.val_neg, Units.val_mul]
    rfl
  rw [this]; exact VB_neg (VB_ofPS_single _ _ _)


theorem tele (f g : ℕ → LS) (s L : ℕ) (h : ∀ i, f i + g (i + 1) = 0) :
    ∑ i ∈ Finset.range (L + 1), (f (i + s) + g (i + s)) = f (L + s) + g s := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, show L + 1 + s = (L + s) + 1 by ring]
    linear_combination h (L + s)

noncomputable def sg (i : ℕ) : R := (-1) ^ i * tt ^ i

theorem sg_succ (i : ℕ) : sg (i + 1) = -(tt * sg i) := by rw [sg, sg, pow_succ, pow_succ]; ring

theorem rho_eq (c n e i : ℕ) : rho c n e i = HahnSeries.C (sg i) * mono (al c n e i) ((n : ℤ) - al c n e i) (2 * i) := rfl

noncomputable def D (k : ℤ) : LS := HahnSeries.C tt * mono k 0 1 - mono 0 k (-1)

theorem mono_mul' {a b s a' b' s' a'' b'' s'' : ℤ} (h1 : a + a' = a'') (h2 : b + b' = b'') (h3 : s + s' = s'') :
    mono a b s * mono a' b' s' = mono a'' b'' s'' := by
  rw [mono_mul, h1, h2, h3]

section odd
variable (c n k : ℕ)

noncomputable def fO (e i : ℕ) : LS :=
  HahnSeries.C tt * HahnSeries.C (sg i) *
    (mono (al c n e i + k) ((n : ℤ) - al c n e i) (2 * i + 1) -
      mono (al c (n + 1) e i + k - 1) ((n : ℤ) + 1 - al c (n + 1) e i) (2 * i + 1))

noncomputable def gO (e i : ℕ) : LS :=
  HahnSeries.C (sg i) *
    (mono (al c (n + 1) e i) ((n : ℤ) + 1 - al c (n + 1) e i + k - 1) (2 * i - 1) -
      mono (al c n e i) ((n : ℤ) - al c n e i + k) (2 * i - 1))

theorem decomp_odd (e i : ℕ) :
    D k * rho c n e i - D ((k : ℤ) - 1) * rho c (n + 1) e i = fO c n k e i + gO c n k e i := by
  rw [rho_eq, rho_eq, D, D, fO, gO]
  have h1 := mono_mul' (a := k) (b := 0) (s := 1) (a' := al c n e i) (b' := (n : ℤ) - al c n e i) (s' := 2 * i)
    (a'' := al c n e i + k) (b'' := (n : ℤ) - al c n e i) (s'' := 2 * i + 1) (by ring) (by ring) (by ring)
  have h2 := mono_mul' (a := 0) (b := k) (s := -1) (a' := al c n e i) (b' := (n : ℤ) - al c n e i) (s' := 2 * i)
    (a'' := al c n e i) (b'' := (n : ℤ) - al c n e i + k) (s'' := 2 * i - 1) (by ring) (by ring) (by ring)
  have h3 := mono_mul' (a := (k : ℤ) - 1) (b := 0) (s := 1) (a' := al c (n + 1) e i)
    (b' := ((n + 1 : ℕ) : ℤ) - al c (n + 1) e i) (s' := 2 * i)
    (a'' := al c (n + 1) e i + k - 1) (b'' := (n : ℤ) + 1 - al c (n + 1) e i) (s'' := 2 * i + 1)
    (by ring) (by push_cast; ring) (by ring)
  have h4 := mono_mul' (a := 0) (b := (k : ℤ) - 1) (s := -1) (a' := al c (n + 1) e i)
    (b' := ((n + 1 : ℕ) : ℤ) - al c (n + 1) e i) (s' := 2 * i)
    (a'' := al c (n + 1) e i) (b'' := (n : ℤ) + 1 - al c (n + 1) e i + k - 1) (s'' := 2 * i - 1)
    (by ring) (by push_cast; ring) (by ring)
  linear_combination (HahnSeries.C tt * HahnSeries.C (sg i)) * h1 - HahnSeries.C (sg i) * h2 -
    (HahnSeries.C tt * HahnSeries.C (sg i)) * h3 + HahnSeries.C (sg i) * h4

variable {c n k}

theorem pair_odd (hc : c + 1 = 2 * k) (e i : ℕ) : fO c n k e i + gO c n k e (i + 1) = 0 := by
  have a1 : al c (n + 1) e (i + 1) = al c n e i + k := by unfold al; rw [Nat.mul_succ]; omega
  have a2 : al c n e (i + 1) + 1 = al c (n + 1) e i + k := by unfold al; rw [Nat.mul_succ]; omega
  have a1' : ((al c (n + 1) e (i + 1) : ℕ) : ℤ) = al c n e i + k := by exact_mod_cast a1
  have a2' : ((al c n e (i + 1) : ℕ) : ℤ) + 1 = al c (n + 1) e i + k := by exact_mod_cast a2
  rw [fO, gO, sg_succ]
  have e1 : mono (al c (n + 1) e (i + 1)) ((n : ℤ) + 1 - al c (n + 1) e (i + 1) + k - 1) (2 * (i + 1 : ℕ) - 1) =
      mono (al c n e i + k) ((n : ℤ) - al c n e i) (2 * i + 1) := by
    congr 1 <;> push_cast <;> omega
  have e2 : mono (al c n e (i + 1)) ((n : ℤ) - al c n e (i + 1) + k) (2 * (i + 1 : ℕ) - 1) =
      mono (al c (n + 1) e i + k - 1) ((n : ℤ) + 1 - al c (n + 1) e i) (2 * i + 1) := by
    congr 1 <;> push_cast <;> omega
  rw [e1, e2]
  simp only [map_neg, map_mul]
  ring

theorem tele_odd (hc : c + 1 = 2 * k) (N : ℕ) :
    D k * Gam c n N - D ((k : ℤ) - 1) * Gam c (n + 1) N =
      (gO c n k 0 0 + gO c n k 1 1) + (fO c n k 0 N + fO c n k 1 (N + 1)) := by
  have h : ∀ i, D k * (rho c n 0 i + rho c n 1 (i + 1)) - D ((k : ℤ) - 1) * (rho c (n + 1) 0 i + rho c (n + 1) 1 (i + 1))
      = (fO c n k 0 (i + 0) + gO c n k 0 (i + 0)) + (fO c n k 1 (i + 1) + gO c n k 1 (i + 1)) := by
    intro i
    rw [add_zero, ← decomp_odd, ← decomp_odd]; ring
  rw [Gam, Gam, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [h]
  rw [Finset.sum_add_distrib, tele _ _ 0 N (pair_odd hc 0), tele _ _ 1 N (pair_odd hc 1)]
  ring

end odd


/-- The antisymmetric remainder `L^m (p - q) E_κ`. -/
noncomputable def Wf (m κ : ℕ) : LS := mono m ((m : ℤ) + κ) (-1) - HahnSeries.C tt * mono ((m : ℤ) + κ) m 1

theorem qmp_Wf (m κ : ℕ) : (qmp : LS) * Wf m κ =
    (mono ((m : ℤ) + 1) ((m : ℤ) + κ) (-1) - mono m ((m : ℤ) + κ + 1) (-1)) -
      HahnSeries.C tt * (mono ((m : ℤ) + κ + 1) m 1 - mono ((m : ℤ) + κ) ((m : ℤ) + 1) 1) := by
  rw [qmp_val, Wf]
  have h1 := mono_mul' (a := 1) (b := 0) (s := 0) (a' := m) (b' := (m : ℤ) + κ) (s' := -1)
    (a'' := (m : ℤ) + 1) (b'' := (m : ℤ) + κ) (s'' := -1) (by ring) (by ring) (by ring)
  have h2 := mono_mul' (a := 0) (b := 1) (s := 0) (a' := m) (b' := (m : ℤ) + κ) (s' := -1)
    (a'' := m) (b'' := (m : ℤ) + κ + 1) (s'' := -1) (by ring) (by ring) (by ring)
  have h3 := mono_mul' (a := 1) (b := 0) (s := 0) (a' := (m : ℤ) + κ) (b' := m) (s' := 1)
    (a'' := (m : ℤ) + κ + 1) (b'' := m) (s'' := 1) (by ring) (by ring) (by ring)
  have h4 := mono_mul' (a := 0) (b := 1) (s := 0) (a' := (m : ℤ) + κ) (b' := m) (s' := 1)
    (a'' := (m : ℤ) + κ) (b'' := (m : ℤ) + 1) (s'' := 1) (by ring) (by ring) (by ring)
  linear_combination h1 - h2 - HahnSeries.C tt * h3 + HahnSeries.C tt * h4

theorem ct_Wf (m κ : ℕ) : ct (Wf m κ) = 0 := by
  rw [Wf, ct_sub, ct_C_mul, sub_eq_zero]
  have hL := ct_mono_nat m (m + κ) (-1) (by omega)
  push_cast at hL
  rw [hL, show (((m : ℤ) + κ - -1).toNat) = m + κ + 1 by omega]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [ct_mono_zero _ _ _ (by norm_num), mul_zero, pow_zero, one_mul, zero_add, coeff_one_add_X_pow,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hR := ct_mono_nat (m + κ) m 1 (by omega)
  push_cast at hR
  rw [hR, show (((m : ℤ) - 1).toNat) = m - 1 by omega, coeff_prod, coeff_prod]
  ext d
  rw [coeff_sum_X_pow, tt]
  rcases d with _ | d
  · rw [if_pos (by omega), coeff_X_mul_zero, Nat.choose_eq_zero_of_lt (n := m + κ) (by omega), mul_zero,
      Nat.cast_zero]
  rw [coeff_X_mul, coeff_sum_X_pow]
  by_cases hdm : d + 1 ≤ m
  · rw [if_pos (by omega), if_pos (by omega), show m + κ + 1 - (d + 1) = (m + κ) - d by omega,
      Nat.choose_symm (by omega), show m - 1 - d = m - (d + 1) by omega, Nat.choose_symm hdm, mul_comm]
  · rw [if_neg (show ¬ d ≤ m - 1 by omega)]
    split_ifs
    · rw [Nat.choose_eq_zero_of_lt (n := m) (by omega), zero_mul, Nat.cast_zero]
    · rfl


theorem sg_zero : sg 0 = 1 := by simp [sg]
theorem sg_one : sg 1 = -tt := by simp [sg]

theorem main_odd {c k : ℕ} (hc : c + 1 = 2 * k) (n : ℕ) :
    gO c n k 0 0 + gO c n k 1 1 = (qmp : LS) * (if n % 2 = 0 then 0 else Wf (n / 2) k) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [if_pos (by omega), mul_zero, gO, gO,
      show al c (2 * m) 0 0 = m by unfold al; omega, show al c (2 * m + 1) 0 0 = m by unfold al; omega,
      show al c (2 * m) 1 1 = m + k by unfold al; omega, show al c (2 * m + 1) 1 1 = m + k by unfold al; omega]
    push_cast
    ring_nf
  · rw [if_neg (by omega), show (2 * m + 1) / 2 = m by omega, qmp_Wf, gO, gO,
      show al c (2 * m + 1) 0 0 = m by unfold al; omega, show al c (2 * m + 1 + 1) 0 0 = m + 1 by unfold al; omega,
      show al c (2 * m + 1) 1 1 = m + k by unfold al; omega,
      show al c (2 * m + 1 + 1) 1 1 = m + k + 1 by unfold al; omega, sg_zero, sg_one]
    push_cast
    simp only [map_one, one_mul, map_neg, neg_mul]
    ring_nf

theorem VB_fO {c n k : ℕ} (e i : ℕ) (hn : n ≤ 2 * i) : VB 0 (fO c n k e i) := by
  rw [fO, mul_assoc]
  refine VB_C_mul _ (VB_C_mul _ (VB_sub ?_ ?_))
  · exact VB_mono_le (by omega) (VB_mono _ _ _)
  · exact VB_mono_le (by omega) (VB_mono _ _ _)

theorem qmp_evL (j : ℕ) : (qmp : LS) * evL (Ep j) = D j := by
  rw [qmp_val, D]
  have hp := Ep_rel_p j
  have hq := Ep_rel_q j
  have h5 := mono_mul' (a := j) (b := 0) (s := 0) (a' := 0) (b' := 0) (s' := 1)
    (a'' := j) (b'' := 0) (s'' := 1) (by ring) (by ring) (by ring)
  have h6 := mono_mul' (a := 0) (b := j) (s := 0) (a' := 0) (b' := 0) (s' := -1)
    (a'' := 0) (b'' := j) (s'' := -1) (by ring) (by ring) (by ring)
  have h7 := q_sub_one
  have h8 := p_sub_one
  linear_combination hp - hq + mono j 0 0 * h7 - mono 0 j 0 * h8 + HahnSeries.C tt * h5 - h6

theorem ct_odd {c k : ℕ} (hc : c + 1 = 2 * k) (hk : 1 ≤ k) (n N : ℕ) (hN : n ≤ 2 * N) :
    ct (evL (Ep k) * Gam c n N - evL (Ep (k - 1)) * Gam c (n + 1) N) = 0 := by
  set Op := evL (Ep k) * Gam c n N - evL (Ep (k - 1)) * Gam c (n + 1) N
  set W : LS := if n % 2 = 0 then 0 else Wf (n / 2) k
  set far := fO c n k 0 N + fO c n k 1 (N + 1)
  have h1 : (qmp : LS) * Op = (qmp : LS) * W + far := by
    have := tele_odd (n := n) hc N
    rw [main_odd hc] at this
    rw [← this, mul_sub, ← mul_assoc, ← mul_assoc, qmp_evL, qmp_evL,
      show (((k - 1 : ℕ) : ℤ)) = (k : ℤ) - 1 by omega]
  have h2 : Op = W + ((qmp⁻¹ : LSˣ) : LS) * far := by
    rw [← Units.inv_mul_cancel_left qmp Op, h1, mul_add, Units.inv_mul_cancel_left]
  have hfar : VB 0 far := VB_add (VB_fO _ _ hN) (VB_fO _ _ (by omega))
  rw [h2, ct_add, ct_VB (f := ((qmp⁻¹ : LSˣ) : LS) * far) (by simpa using VB_mul VB_qmp_inv hfar), add_zero]
  by_cases hn : n % 2 = 0
  · simp only [W, if_pos hn]; rfl
  · simp only [W, if_neg hn]; exact ct_Wf _ _


noncomputable def D' (k : ℤ) : LS := HahnSeries.C tt * mono (k - 1) 1 1 - mono 1 (k - 1) (-1)

section even
variable (c n k : ℕ)

noncomputable def fE (e i : ℕ) : LS :=
  HahnSeries.C tt * HahnSeries.C (sg i) *
    (mono (al c n e i + k) ((n : ℤ) - al c n e i) (2 * i + 1) -
      mono (al c n e i + k - 1) ((n : ℤ) - al c n e i + 1) (2 * i + 1))

noncomputable def gE (e i : ℕ) : LS :=
  HahnSeries.C (sg i) *
    (mono (al c n e i + 1) ((n : ℤ) - al c n e i + k - 1) (2 * i - 1) -
      mono (al c n e i) ((n : ℤ) - al c n e i + k) (2 * i - 1))

theorem decomp_even (e i : ℕ) :
    (D k - D' k) * rho c n e i = fE c n k e i + gE c n k e i := by
  rw [rho_eq, D, D', fE, gE]
  have h1 := mono_mul' (a := k) (b := 0) (s := 1) (a' := al c n e i) (b' := (n : ℤ) - al c n e i) (s' := 2 * i)
    (a'' := al c n e i + k) (b'' := (n : ℤ) - al c n e i) (s'' := 2 * i + 1) (by ring) (by ring) (by ring)
  have h2 := mono_mul' (a := 0) (b := k) (s := -1) (a' := al c n e i) (b' := (n : ℤ) - al c n e i) (s' := 2 * i)
    (a'' := al c n e i) (b'' := (n : ℤ) - al c n e i + k) (s'' := 2 * i - 1) (by ring) (by ring) (by ring)
  have h3 := mono_mul' (a := (k : ℤ) - 1) (b := 1) (s := 1) (a' := al c n e i) (b' := (n : ℤ) - al c n e i)
    (s' := 2 * i) (a'' := al c n e i + k - 1) (b'' := (n : ℤ) - al c n e i + 1) (s'' := 2 * i + 1)
    (by ring) (by ring) (by ring)
  have h4 := mono_mul' (a := 1) (b := (k : ℤ) - 1) (s := -1) (a' := al c n e i) (b' := (n : ℤ) - al c n e i)
    (s' := 2 * i) (a'' := al c n e i + 1) (b'' := (n : ℤ) - al c n e i + k - 1) (s'' := 2 * i - 1)
    (by ring) (by ring) (by ring)
  linear_combination (HahnSeries.C tt * HahnSeries.C (sg i)) * h1 - HahnSeries.C (sg i) * h2 -
    (HahnSeries.C tt * HahnSeries.C (sg i)) * h3 + HahnSeries.C (sg i) * h4

variable {c n k}

theorem pair_even (hc : c + 2 = 2 * k) (e i : ℕ) : fE c n k e i + gE c n k e (i + 1) = 0 := by
  have a1 : al c n e (i + 1) + 1 = al c n e i + k := by unfold al; rw [Nat.mul_succ]; omega
  have a1' : ((al c n e (i + 1) : ℕ) : ℤ) + 1 = al c n e i + k := by exact_mod_cast a1
  rw [fE, gE, sg_succ]
  have e1 : mono (al c n e (i + 1) + 1) ((n : ℤ) - al c n e (i + 1) + k - 1) (2 * (i + 1 : ℕ) - 1) =
      mono (al c n e i + k) ((n : ℤ) - al c n e i) (2 * i + 1) := by
    congr 1 <;> push_cast <;> omega
  have e2 : mono (al c n e (i + 1)) ((n : ℤ) - al c n e (i + 1) + k) (2 * (i + 1 : ℕ) - 1) =
      mono (al c n e i + k - 1) ((n : ℤ) - al c n e i + 1) (2 * i + 1) := by
    congr 1 <;> push_cast <;> omega
  rw [e1, e2]
  simp only [map_neg, map_mul]
  ring

theorem tele_even (hc : c + 2 = 2 * k) (N : ℕ) :
    (D k - D' k) * Gam c n N = (gE c n k 0 0 + gE c n k 1 1) + (fE c n k 0 N + fE c n k 1 (N + 1)) := by
  have h : ∀ i, (D k - D' k) * (rho c n 0 i + rho c n 1 (i + 1))
      = (fE c n k 0 (i + 0) + gE c n k 0 (i + 0)) + (fE c n k 1 (i + 1) + gE c n k 1 (i + 1)) := by
    intro i
    rw [add_zero, ← decomp_even, ← decomp_even]; ring
  rw [Gam, Finset.mul_sum]
  simp only [h]
  rw [Finset.sum_add_distrib, tele _ _ 0 N (pair_even hc 0), tele _ _ 1 N (pair_even hc 1)]
  ring

end even

theorem main_even {c k : ℕ} (hc : c + 2 = 2 * k) (hk : 1 ≤ k) (n : ℕ) :
    gE c n k 0 0 + gE c n k 1 1 =
      (qmp : LS) * (if n % 2 = 0 then Wf (n / 2) (k - 1) else Wf (n / 2) k) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [if_pos (by omega), show 2 * m / 2 = m by omega, qmp_Wf, gE, gE,
      show al c (2 * m) 0 0 = m by unfold al; omega,
      show al c (2 * m) 1 1 = m + (k - 1) by unfold al; omega, sg_zero, sg_one]
    push_cast [Nat.cast_sub hk]
    simp only [map_one, one_mul, map_neg, neg_mul]
    ring_nf
  · rw [if_neg (by omega), show (2 * m + 1) / 2 = m by omega, qmp_Wf, gE, gE,
      show al c (2 * m + 1) 0 0 = m by unfold al; omega,
      show al c (2 * m + 1) 1 1 = m + k by unfold al; omega, sg_zero, sg_one]
    push_cast
    simp only [map_one, one_mul, map_neg, neg_mul]
    ring_nf

theorem VB_fE {c n k : ℕ} (e i : ℕ) (hn : n ≤ 2 * i) : VB 0 (fE c n k e i) := by
  rw [fE, mul_assoc]
  refine VB_C_mul _ (VB_C_mul _ (VB_sub ?_ ?_))
  · exact VB_mono_le (by omega) (VB_mono _ _ _)
  · exact VB_mono_le (by omega) (VB_mono _ _ _)

/-- The even-`K` recurrence polynomial in `X = x²`: `E_k - X E_{k-2}`, and `X - 1 - t` for `k = 1`. -/
noncomputable def Pe : ℕ → R[X]
  | 0 => 0
  | 1 => X - C (1 + tt)
  | (k + 2) => Ep (k + 2) - X * Ep k

theorem qmp_evL_Pe (k : ℕ) (hk : 1 ≤ k) : (qmp : LS) * evL (Pe k) = D k - D' k := by
  rcases k with _ | _ | j
  · omega
  · simp only [Pe, evL, eval₂_sub, eval₂_X, eval₂_add, eval₂_one, eval₂_C, map_add, map_one]
    rw [qmp_val, D, D', show Lm = mono 0 1 0 * mono 1 0 0 from L_eq.symm]
    simp only [zero_add, Nat.cast_one, sub_self]
    have hq := q_sub_one
    have hp := p_sub_one
    have hyy := mono_mul' (a := 0) (b := 0) (s := 1) (a' := 0) (b' := 0) (s' := -1)
      (a'' := 0) (b'' := 0) (s'' := 0) (by ring) (by ring) (by ring)
    rw [← mono_mul' (a := 1) (b := 0) (s := 0) (a' := 0) (b' := 0) (s' := 1) (a'' := 1) (b'' := 0) (s'' := 1)
        (by ring) (by ring) (by ring),
      ← mono_mul' (a := 0) (b := 1) (s := 0) (a' := 0) (b' := 0) (s' := -1) (a'' := 0) (b'' := 1) (s'' := -1)
        (by ring) (by ring) (by ring),
      ← mono_mul' (a := 0) (b := 1) (s := 0) (a' := 0) (b' := 0) (s' := 1) (a'' := 0) (b'' := 1) (s'' := 1)
        (by ring) (by ring) (by ring),
      ← mono_mul' (a := 1) (b := 0) (s := 0) (a' := 0) (b' := 0) (s' := -1) (a'' := 1) (b'' := 0) (s'' := -1)
        (by ring) (by ring) (by ring)]
    rw [mono_zero] at hyy
    rw [sub_eq_iff_eq_add.mp hq, sub_eq_iff_eq_add.mp hp]
    linear_combination (HahnSeries.C tt * (HahnSeries.C tt * mono 0 0 1 - mono 0 0 (-1))) * hyy
  · simp only [Pe, evL, eval₂_sub, eval₂_mul, eval₂_X]
    rw [mul_sub, ← evL, ← evL, qmp_evL, mul_left_comm, qmp_evL, D, D, D']
    have h1 := mono_mul' (a := 1) (b := 1) (s := 0) (a' := j) (b' := 0) (s' := 1)
      (a'' := ((j + 2 : ℕ) : ℤ) - 1) (b'' := 1) (s'' := 1) (by push_cast; ring) (by ring) (by ring)
    have h2 := mono_mul' (a := 1) (b := 1) (s := 0) (a' := 0) (b' := j) (s' := -1)
      (a'' := 1) (b'' := ((j + 2 : ℕ) : ℤ) - 1) (s'' := -1) (by ring) (by push_cast; ring) (by ring)
    linear_combination (-(HahnSeries.C tt)) * h1 + h2

theorem ct_even {c k : ℕ} (hc : c + 2 = 2 * k) (hk : 1 ≤ k) (n N : ℕ) (hN : n ≤ 2 * N) :
    ct (evL (Pe k) * Gam c n N) = 0 := by
  set Op := evL (Pe k) * Gam c n N
  set W : LS := if n % 2 = 0 then Wf (n / 2) (k - 1) else Wf (n / 2) k
  set far := fE c n k 0 N + fE c n k 1 (N + 1)
  have h1 : (qmp : LS) * Op = (qmp : LS) * W + far := by
    have := tele_even (n := n) hc N
    rw [main_even hc hk] at this
    rw [← this, ← mul_assoc, qmp_evL_Pe k hk]
  have h2 : Op = W + ((qmp⁻¹ : LSˣ) : LS) * far := by
    rw [← Units.inv_mul_cancel_left qmp Op, h1, mul_add, Units.inv_mul_cancel_left]
  have hfar : VB 0 far := VB_add (VB_fE _ _ hN) (VB_fE _ _ (by omega))
  rw [h2, ct_add, ct_VB (f := ((qmp⁻¹ : LSˣ) : LS) * far) (by simpa using VB_mul VB_qmp_inv hfar), add_zero]
  by_cases hn : n % 2 = 0
  · simp only [W, if_pos hn]; exact ct_Wf _ _
  · simp only [W, if_neg hn]; exact ct_Wf _ _


noncomputable def PsiD (D : ℕ) (G : ℕ → LS) (n : ℕ) (P : R[X]) : LS :=
  ∑ i ∈ Finset.range D, HahnSeries.C (P.coeff i) * G (n + i)

theorem PsiD_sub (D : ℕ) (G : ℕ → LS) (n : ℕ) (P P' : R[X]) :
    PsiD D G n (P - P') = PsiD D G n P - PsiD D G n P' := by
  simp only [PsiD, coeff_sub, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem sum_range_two_mul (f : ℕ → LS) (D : ℕ) :
    ∑ i ∈ Finset.range (2 * D), f i = ∑ s ∈ Finset.range D, (f (2 * s) + f (2 * s + 1)) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [show 2 * (D + 1) = 2 * D + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem G_pow (G : ℕ → LS) (hG : ∀ m, G (m + 2) = Lm * G m) (m s : ℕ) : G (m + 2 * s) = Lm ^ s * G m := by
  induction s with
  | zero => simp
  | succ s ih => rw [show m + 2 * (s + 1) = (m + 2 * s) + 2 by ring, hG, ih, pow_succ]; ring

theorem evL_eq (P : R[X]) (D : ℕ) (hP : P.natDegree < D) :
    evL P = ∑ s ∈ Finset.range D, HahnSeries.C (P.coeff s) * Lm ^ s := by
  rw [evL, eval₂_eq_sum_range' _ hP]

theorem PsiD_expand (G : ℕ → LS) (hG : ∀ m, G (m + 2) = Lm * G m) (n D : ℕ) (P : R[X])
    (hP : P.natDegree < D) : PsiD (2 * D) G n (expand R 2 P) = evL P * G n := by
  rw [PsiD, sum_range_two_mul, evL_eq P D hP, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_expand two_pos, coeff_expand two_pos, if_pos (dvd_mul_right 2 s), if_neg (by omega),
    map_zero, zero_mul, add_zero, Nat.mul_div_cancel_left s two_pos, G_pow G hG]
  ring

theorem PsiD_X_expand (G : ℕ → LS) (hG : ∀ m, G (m + 2) = Lm * G m) (n D : ℕ) (P : R[X])
    (hP : P.natDegree < D) : PsiD (2 * D) G n (X * expand R 2 P) = evL P * G (n + 1) := by
  rw [PsiD, sum_range_two_mul, evL_eq P D hP, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h0 : (X * expand R 2 P).coeff (2 * s) = 0 := by
    rcases s with _ | s
    · exact coeff_X_mul_zero _
    · rw [show 2 * (s + 1) = (2 * s + 1) + 1 by ring, coeff_X_mul, coeff_expand two_pos, if_neg (by omega)]
  rw [h0, coeff_X_mul, coeff_expand two_pos, if_pos (dvd_mul_right 2 s), Nat.mul_div_cancel_left s two_pos,
    map_zero, zero_mul, zero_add, show n + (2 * s + 1) = (n + 1) + 2 * s by ring, G_pow G hG]
  ring

theorem Pe_deg (k : ℕ) (hk : 1 ≤ k) : (Pe k).natDegree ≤ k ∧ (Pe k).coeff k = 1 := by
  rcases k with _ | _ | j
  · omega
  · constructor
    · simp only [Pe]; compute_degree!
    · simp [Pe, coeff_X, coeff_one]
  · obtain ⟨h1, h1'⟩ := Ep_deg (j + 2)
    obtain ⟨h0, _⟩ := Ep_deg j
    constructor
    · simp only [Pe]
      refine (natDegree_sub_le _ _).trans (max_le h1 ?_)
      refine natDegree_mul_le.trans ?_
      have : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
      omega
    · simp only [Pe, coeff_sub, h1', show j + 2 = (j + 1) + 1 by ring, coeff_X_mul,
        coeff_eq_zero_of_natDegree_lt (show (Ep j).natDegree < j + 1 by omega), sub_zero]

/-- The odd-`K` recurrence polynomial `Q_K(x) = E_k(x²) - x E_{k-1}(x²)`. -/
noncomputable def Qo (k : ℕ) : R[X] := expand R 2 (Ep k) - X * expand R 2 (Ep (k - 1))
/-- The even-`K` recurrence polynomial `Q_K(x) = E_k(x²) - x² E_{k-2}(x²)`. -/
noncomputable def Qe (k : ℕ) : R[X] := expand R 2 (Pe k)

theorem rec_of_ct (K k : ℕ) (hK : 2 ≤ K) (Q : R[X]) (hQ : Q.coeff (2 * k + 1) = 0)
    (hop : ∀ n, ct (PsiD (2 * (k + 1)) (fun m => Gam (K - 2) m (n + 2 * k + 1)) n Q) = 0) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * k + 1), Q.coeff i * a (n + i) K = 0 := by
  have h := hop n
  rw [PsiD, ct_sum, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Finset.sum_range_succ, hQ, map_zero,
    zero_mul, show ct 0 = 0 by simp [ct], add_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [ct_C_mul, a_eq_ct K (n + i) (n + 2 * k + 1) hK (by omega)]

theorem rec_odd (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * k + 1), (Qo k).coeff i * a (n + i) (2 * k + 1) = 0 := by
  refine rec_of_ct (2 * k + 1) k (by omega) (Qo k) ?_ (fun n => ?_) n
  · rw [Qo, coeff_sub, coeff_expand two_pos, if_neg (by omega), coeff_X_mul, coeff_expand two_pos,
      if_pos (dvd_mul_right 2 k), Nat.mul_div_cancel_left k two_pos,
      coeff_eq_zero_of_natDegree_lt (show (Ep (k - 1)).natDegree < k by have := (Ep_deg (k - 1)).1; omega)]
    simp
  · have hG : ∀ m, (fun m => Gam (2 * k + 1 - 2) m (n + 2 * k + 1)) (m + 2) =
        Lm * (fun m => Gam (2 * k + 1 - 2) m (n + 2 * k + 1)) m := fun m => Gam_shift _ _ _
    rw [Qo, PsiD_sub, PsiD_expand _ hG _ _ _ (by have := (Ep_deg k).1; omega),
      PsiD_X_expand _ hG _ _ _ (by have := (Ep_deg (k - 1)).1; omega)]
    exact ct_odd (c := 2 * k + 1 - 2) (by omega) hk n _ (by omega)

theorem rec_even (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * k + 1), (Qe k).coeff i * a (n + i) (2 * k) = 0 := by
  refine rec_of_ct (2 * k) k (by omega) (Qe k) ?_ (fun n => ?_) n
  · rw [Qe, coeff_expand two_pos, if_neg (by omega)]
  · have hG : ∀ m, (fun m => Gam (2 * k - 2) m (n + 2 * k + 1)) (m + 2) =
        Lm * (fun m => Gam (2 * k - 2) m (n + 2 * k + 1)) m := fun m => Gam_shift _ _ _
    rw [Qe, PsiD_expand _ hG _ _ _ (by have := (Pe_deg k hk).1; omega)]
    exact ct_even (c := 2 * k - 2) (by omega) hk n _ (by omega)

theorem Qo_lead (k : ℕ) (hk : 1 ≤ k) : (Qo k).coeff (2 * k) = 1 := by
  rw [Qo, coeff_sub, coeff_expand two_pos, if_pos (dvd_mul_right 2 k), Nat.mul_div_cancel_left k two_pos,
    (Ep_deg k).2, show 2 * k = (2 * k - 1) + 1 by omega, coeff_X_mul, coeff_expand two_pos, if_neg (by omega),
    sub_zero]

theorem Qe_lead (k : ℕ) (hk : 1 ≤ k) : (Qe k).coeff (2 * k) = 1 := by
  rw [Qe, coeff_expand two_pos, if_pos (dvd_mul_right 2 k), Nat.mul_div_cancel_left k two_pos, (Pe_deg k hk).2]

theorem part2_core (K k : ℕ) (hk : 1 ≤ k) (hK : K = 2 * k ∨ K = 2 * k + 1) (S : ℕ) (hS : 2 * k ≤ S) :
    Matrix.det (Matrix.of fun i j : Fin (S + 1) => a ((i : ℕ) + j) K) = 0 := by
  rcases hK with rfl | rfl
  · exact hankel_det_zero (fun m => a m (2 * k)) (2 * k) S (Qe k).coeff (by rw [Qe_lead k hk]; exact one_ne_zero)
      hS (fun n => rec_even k hk n)
  · exact hankel_det_zero (fun m => a m (2 * k + 1)) (2 * k) S (Qo k).coeff
      (by rw [Qo_lead k hk]; exact one_ne_zero) hS (fun n => rec_odd k hk n)

end Part2Proof

/-- Part 2 of the theorem: `d(n,K,t) = 0` for `n ≥ 2k`. -/
def Part2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ K ∈ ({2 * k, 2 * k + 1} : Finset ℕ), ∀ n, 2 * k ≤ n → d n K = 0

theorem part2 : Part2 := by
  intro k hk K hK n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hK
  rw [d, hankel, if_neg (by omega)]
  exact Part2Proof.part2_core K k hk hK ((n : ℤ).toNat) (by omega)

/-- Part 3 of the theorem (not yet proved in Lean): the formulas (3.3) and (3.4) for `1 ≤ r ≤ k-1`. -/
def Part3 : Prop :=
  ∀ k r : ℕ, 1 ≤ r → r + 1 ≤ k →
    d (k + r) (2 * k) = X ^ (k + r) * (X - 1) ^ (r ^ 2) * hankel af (2 * r) ((k : ℤ) - 2 - r) ∧
    d (k + r) (2 * k + 1) = X ^ (k + r) * (X - 1) ^ (r ^ 2) *
      hankel nar r (((k : ℤ) - 2 - r) / 2) * hankel nar (r + 1) (((k : ℤ) - 3 - r) / 2)

/-- `Statement` from Parts 2 and 3 (Part 1 is proved). -/
theorem statement_of_parts (h2 : Part2) (h3 : Part3) : Statement := by
  refine ⟨fun k hk K hK => ⟨fun n hn => ?_, fun n hn => h2 k hk K hK n hn⟩, h3⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hK
  exact part1 k K n (by omega) hn

/-- Parts 1 and 2 are proved, so `Statement` follows from Part 3 alone. -/
theorem statement_of_part3 (h3 : Part3) : Statement := statement_of_parts part2 h3


end CiglerStripHankel

/-! ## Part 3: Hankel duality, the `x = 0` expansion, Narayana -/

namespace CiglerStripHankel.Part3Proof

open Polynomial Matrix

theorem det_antitri_sq {F : Type*} [CommRing F] (L : ℕ) (J : Matrix (Fin L) (Fin L) F)
    (h1 : ∀ i j : Fin L, (i : ℕ) + j + 1 < L → J i j = 0)
    (h2 : ∀ i j : Fin L, (i : ℕ) + j + 1 = L → J i j = 1) : J.det * J.det = 1 := by
  have hT : (J.submatrix id Fin.revPerm).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ (fun i j h => by
      have hij : i < j := OrderDual.toDual_lt_toDual.mp h
      simp only [Matrix.submatrix_apply, id, Fin.revPerm_apply]
      exact h1 _ _ (by rw [Fin.val_rev]; omega))]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [Matrix.submatrix_apply, id, Fin.revPerm_apply]
    exact h2 _ _ (by rw [Fin.val_rev]; omega)
  rw [Matrix.det_permute'] at hT
  have hs : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin L)) : ℤ) : F) *
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin L)) : ℤ) : F) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  calc J.det * J.det = (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin L)) : ℤ) : F) * J.det) *
        (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin L)) : ℤ) : F) * J.det) := by
          linear_combination (-(J.det * J.det)) * hs
    _ = 1 := by
      have : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin L)) : ℤ) : F) * J.det = 1 := hT
      rw [this, one_mul]

/-- Complementary Hankel-minor duality in matrix form. -/
theorem dual_det {F : Type*} [CommRing F] (n L : ℕ)
    (G : Matrix (Fin (n + L)) (Fin (n + L)) F) (Y : Matrix (Fin (n + L)) (Fin L) F)
    (h0 : ∀ (i : Fin n) (j : Fin L), (G * Y) (Fin.castAdd L i) j = 0)
    (h1 : ∀ i j : Fin L, (i : ℕ) + j + 1 < L → (G * Y) (Fin.natAdd n i) j = 0)
    (h2 : ∀ i j : Fin L, (i : ℕ) + j + 1 = L → (G * Y) (Fin.natAdd n i) j = 1) :
    (Matrix.of fun i j : Fin n => G (Fin.castAdd L i) (Fin.castAdd L j)).det =
      G.det * (Y.transpose * G * Y).det := by
  classical
  let e : Fin n ⊕ Fin L ≃ Fin (n + L) := finSumFinEquiv
  let A : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => G (Fin.castAdd L i) (Fin.castAdd L j)
  let C : Matrix (Fin L) (Fin n) F := Matrix.of fun i j => G (Fin.natAdd n i) (Fin.castAdd L j)
  let J : Matrix (Fin L) (Fin L) F := Matrix.of fun i j => (G * Y) (Fin.natAdd n i) j
  let Y₁ : Matrix (Fin n) (Fin L) F := Matrix.of fun i j => Y (Fin.castAdd L i) j
  let Y₂ : Matrix (Fin L) (Fin L) F := Matrix.of fun i j => Y (Fin.natAdd n i) j
  let T : Matrix (Fin n ⊕ Fin L) (Fin n ⊕ Fin L) F := Matrix.fromBlocks 1 Y₁ 0 Y₂
  have hGT : G.submatrix e e * T = Matrix.fromBlocks A 0 C J := by
    ext a b
    rcases b with b | b
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [T, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero, Matrix.one_apply, mul_ite, mul_one, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rcases a with a | a <;> simp [e, A, C]
    · have : (G.submatrix e e * T) a (Sum.inr b) = (G * Y) (e a) b := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mul_apply, Fin.sum_univ_add]
        simp [T, Y₁, Y₂, e]
      rw [this]
      rcases a with a | a
      · simpa [e] using h0 a b
      · simp [e, J]
  have hdet1 : G.det * Y₂.det = A.det * J.det := by
    have h := congrArg Matrix.det hGT
    rw [Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at h
    exact h
  have hN : Y.transpose * G * Y = Y₂.transpose * J := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]
    simp only [Matrix.transpose_apply, h0, mul_zero, Finset.sum_const_zero, zero_add]
    rfl
  have hJ := det_antitri_sq L J (fun i j h => h1 i j h) (fun i j h => h2 i j h)
  change A.det = _
  rw [hN, Matrix.det_mul, Matrix.det_transpose]
  linear_combination (-A.det) * hJ - J.det * hdet1


section Ell

variable {F : Type*} [Field F]

/-- The residue functional `ℓ_Q(g) = [x^{-1}] g/Q`, as the top coefficient of `g mod Q`. -/
noncomputable def ell (Q g : F[X]) : F := (g %ₘ Q).coeff (Q.natDegree - 1)

theorem ell_add (Q f g : F[X]) : ell Q (f + g) = ell Q f + ell Q g := by
  simp [ell, add_modByMonic]

theorem ell_sub (Q f g : F[X]) : ell Q (f - g) = ell Q f - ell Q g := by
  simp [ell, sub_modByMonic]

theorem ell_C_mul (Q f : F[X]) (c : F) : ell Q (C c * f) = c * ell Q f := by
  rw [ell, ← smul_eq_C_mul, smul_modByMonic, coeff_smul, smul_eq_mul, ell]

theorem ell_sum {ι : Type*} (s : Finset ι) (Q : F[X]) (f : ι → F[X]) :
    ell Q (∑ i ∈ s, f i) = ∑ i ∈ s, ell Q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ell]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ell_add, ih]

theorem ell_congr {Q f g : F[X]} (hQ : Q.Monic) (h : Q ∣ f - g) : ell Q f = ell Q g := by
  rw [ell, ell, modByMonic_eq_of_dvd_sub hQ h]

theorem ell_Q_mul {Q : F[X]} (hQ : Q.Monic) (h : F[X]) : ell Q (Q * h) = 0 := by
  rw [ell, (modByMonic_eq_zero_iff_dvd hQ).mpr (dvd_mul_right Q h), coeff_zero]

theorem ell_low {Q g : F[X]} (hQ : Q.Monic) (hg : g.natDegree < Q.natDegree) :
    ell Q g = g.coeff (Q.natDegree - 1) := by
  rw [ell, (modByMonic_eq_self_iff hQ).mpr (degree_lt_degree hg)]

theorem ell_low' {Q g : F[X]} (hQ : Q.Monic) (hg : g.degree < Q.degree) :
    ell Q g = g.coeff (Q.natDegree - 1) := by
  rw [ell, (modByMonic_eq_self_iff hQ).mpr hg]

/-- `ℓ_Q(g) = ℓ_{QQ'}(g Q')`. -/
theorem ell_mul_right {Q Q' : F[X]} (hQ : Q.Monic) (hQ' : Q'.Monic) (hM : 1 ≤ Q.natDegree) (g : F[X]) :
    ell Q g = ell (Q * Q') (g * Q') := by
  have hQQ : (Q * Q').Monic := hQ.mul hQ'
  have hdeg : (Q * Q').natDegree = Q.natDegree + Q'.natDegree := hQ.natDegree_mul hQ'
  have hr : (g %ₘ Q).natDegree ≤ Q.natDegree - 1 := by
    have := natDegree_modByMonic_lt g hQ (by rintro rfl; simp at hM)
    omega
  rw [ell_congr hQQ (show Q * Q' ∣ g * Q' - (g %ₘ Q) * Q' from ⟨g /ₘ Q, by
    have := modByMonic_add_div g Q
    linear_combination (-Q') * this⟩)]
  rw [ell_low hQQ (by
    rw [hdeg]
    calc ((g %ₘ Q) * Q').natDegree ≤ (g %ₘ Q).natDegree + Q'.natDegree := natDegree_mul_le
      _ < Q.natDegree + Q'.natDegree := by omega), hdeg,
    show Q.natDegree + Q'.natDegree - 1 = (Q.natDegree - 1) + Q'.natDegree by omega,
    coeff_mul_add_eq_of_natDegree_le hr le_rfl, hQ'.coeff_natDegree, mul_one, ell]

/-- Moments `μ_n = ℓ_Q(P x^n)`. -/
noncomputable def mom (Q P : F[X]) (n : ℕ) : F := ell Q (P * X ^ n)

theorem mom_rec {Q : F[X]} (hQ : Q.Monic) (P : F[X]) (n : ℕ) :
    ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * mom Q P (n + i) = 0 := by
  have h : Q * (P * X ^ n) = ∑ i ∈ Finset.range (Q.natDegree + 1), C (Q.coeff i) * (P * X ^ (n + i)) := by
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have := ell_Q_mul hQ (P * X ^ n)
  rw [h, ell_sum] at this
  simpa [mom, ell_C_mul] using this

/-- Two solutions of a monic order-`M` recurrence that agree below `M` agree everywhere. -/
theorem rec_unique {R : Type*} [CommRing R] (M : ℕ) (q : ℕ → R) (hq : q M = 1) (c c' : ℕ → R)
    (hc : ∀ n, ∑ i ∈ Finset.range (M + 1), q i * c (n + i) = 0)
    (hc' : ∀ n, ∑ i ∈ Finset.range (M + 1), q i * c' (n + i) = 0)
    (h0 : ∀ n < M, c n = c' n) : ∀ n, c n = c' n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < M
    · exact h0 n hn
    · have e1 := hc (n - M)
      have e2 := hc' (n - M)
      rw [Finset.sum_range_succ, hq, one_mul, show n - M + M = n by omega] at e1 e2
      have : ∑ i ∈ Finset.range M, q i * c (n - M + i) = ∑ i ∈ Finset.range M, q i * c' (n - M + i) :=
        Finset.sum_congr rfl fun i hi => by
          rw [ih _ (by simp at hi; omega)]
      linear_combination e1 - e2 - this

/-- Lemma 2's comparison step: `P/Q - P'/Q' = c x^e/(QQ')` forces equal moments for small `n`. -/
theorem mom_compare {Q Q' P P' : F[X]} (hQ : Q.Monic) (hQ' : Q'.Monic) (hM : 1 ≤ Q.natDegree)
    (hM' : 1 ≤ Q'.natDegree) (c : F) (e : ℕ) (h : P * Q' - P' * Q = C c * X ^ e) (n : ℕ)
    (hn : n + e + 1 < Q.natDegree + Q'.natDegree) : mom Q P n = mom Q' P' n := by
  have h1 := ell_mul_right hQ hQ' hM (P * X ^ n)
  have h2 := ell_mul_right hQ' hQ hM' (P' * X ^ n)
  rw [mul_comm Q' Q] at h2
  have hQQ : (Q * Q').Monic := hQ.mul hQ'
  have hdeg : (Q * Q').natDegree = Q.natDegree + Q'.natDegree := hQ.natDegree_mul hQ'
  have key : ell (Q * Q') (P * X ^ n * Q') - ell (Q * Q') (P' * X ^ n * Q) = 0 := by
    rw [← ell_sub, show P * X ^ n * Q' - P' * X ^ n * Q = C c * X ^ (n + e) by
      rw [pow_add]; linear_combination X ^ n * h, ell_C_mul,
      ell_low hQQ (by rw [hdeg, natDegree_X_pow]; omega), coeff_X_pow, if_neg (by rw [hdeg]; omega),
      mul_zero]
  unfold mom
  rw [h1, h2]
  linear_combination key

theorem isCoprime_X_pow {Q : F[X]} (hQ0 : Q.coeff 0 ≠ 0) (m : ℕ) : IsCoprime Q (X ^ m) := by
  refine IsCoprime.pow_right ?_
  obtain ⟨Q₁, hQ₁⟩ := X_dvd_sub_C (p := Q)
  refine ⟨C (Q.coeff 0)⁻¹, -(C (Q.coeff 0)⁻¹ * Q₁), ?_⟩
  have : C (Q.coeff 0)⁻¹ * C (Q.coeff 0) = 1 := by rw [← C_mul, inv_mul_cancel₀ hQ0, C_1]
  linear_combination C (Q.coeff 0)⁻¹ * hQ₁ + this

/-- The `x = 0` side: if `x^m V ≡ U (mod Q)` then `ℓ_Q(V) = -[x^{m-1}](U/Q)`. -/
theorem ell_zero_side {Q : F[X]} (hQ : Q.Monic) (hQ0 : Q.coeff 0 ≠ 0) (hM1 : 1 ≤ Q.natDegree) {m : ℕ}
    (hm : 1 ≤ m)
    {U V : F[X]} (hU : U.natDegree + 1 < Q.natDegree + m) (hcong : Q ∣ X ^ m * V - U) :
    ell Q V = -PowerSeries.coeff (m - 1) ((U : PowerSeries F) * (Q : PowerSeries F)⁻¹) := by
  set M := Q.natDegree
  have hQc : PowerSeries.constantCoeff (Q : PowerSeries F) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe]
  set c : PowerSeries F := (U : PowerSeries F) * (Q : PowerSeries F)⁻¹
  set T : F[X] := PowerSeries.trunc m c
  set D : F[X] := U - Q * T
  have hQc' : (Q : PowerSeries F) * c = U := by
    rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hQc, mul_one]
  have hD : X ^ m ∣ D := by
    rw [X_pow_dvd_iff]
    intro d hd
    have : (Q * T).coeff d = U.coeff d := by
      rw [← Polynomial.coeff_coe, Polynomial.coe_mul, ← Polynomial.coeff_coe, ← hQc',
        PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [T, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos (show p.2 < m by omega)]
    simp [D, this]
  obtain ⟨Rem, hRem⟩ := hD
  have hTdeg : T.natDegree ≤ m - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [PowerSeries.coeff_trunc, if_neg (by omega)]
  have hRc : ∀ j, Rem.coeff j = D.coeff (j + m) := fun j => by
    rw [hRem, coeff_X_pow_mul]
  have hDdeg : ∀ j, M + m - 1 < j → D.coeff j = 0 := by
    intro j hj
    simp only [D, coeff_sub]
    rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt]
    · simp
    · calc (Q * T).natDegree ≤ Q.natDegree + T.natDegree := natDegree_mul_le
        _ < j := by omega
  have hRdeg : Rem.natDegree < M := by
    have : Rem.natDegree ≤ M - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hRc]
      exact hDdeg _ (by omega)
    omega
  have hV : ell Q V = ell Q Rem := by
    refine ell_congr hQ ?_
    have h3 : Q ∣ X ^ m * (V - Rem) := by
      have : X ^ m * (V - Rem) = (X ^ m * V - U) + Q * T := by
        have : X ^ m * Rem = U - Q * T := hRem.symm
        linear_combination (-1 : F[X]) * this
      rw [this]
      exact dvd_add hcong (dvd_mul_right _ _)
    exact (isCoprime_X_pow hQ0 m).dvd_of_dvd_mul_left h3
  rw [hV, ell_low hQ hRdeg, hRc, show M - 1 + m = M + (m - 1) by omega]
  simp only [D, coeff_sub]
  rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_mul_add_eq_of_natDegree_le le_rfl hTdeg,
    hQ.coeff_natDegree, one_mul, PowerSeries.coeff_trunc, if_pos (by omega)]
  ring

end Ell


section Series

open PowerSeries in
theorem table_unique {R : Type*} [CommRing R] (b lam : ℕ → R) (C : ℕ → PowerSeries R)
    (h0 : C 0 = 1 + PowerSeries.X * (PowerSeries.C (b 0) * C 0 + PowerSeries.C (lam 1) * C 1))
    (hk : ∀ k, C (k + 1) = PowerSeries.X * (C k + PowerSeries.C (b (k + 1)) * C (k + 1) +
      PowerSeries.C (lam (k + 2)) * C (k + 2))) :
    ∀ n k, PowerSeries.coeff n (C k) = CiglerStripHankel.S b lam n k := by
  intro n
  induction n with
  | zero =>
    intro k
    rcases k with _ | k
    · rw [h0]; simp [CiglerStripHankel.S]
    · rw [hk]; simp [CiglerStripHankel.S]
  | succ n ih =>
    intro k
    rcases k with _ | k
    · rw [h0, map_add, PowerSeries.coeff_succ_X_mul]
      simp [CiglerStripHankel.S, ih, PowerSeries.coeff_C_mul]
    · rw [hk, PowerSeries.coeff_succ_X_mul]
      simp [CiglerStripHankel.S, ih, PowerSeries.coeff_C_mul]

theorem S_map {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (b lam : ℕ → R) :
    ∀ n k, CiglerStripHankel.S (fun i => f (b i)) (fun i => f (lam i)) n k = f (CiglerStripHankel.S b lam n k) := by
  intro n
  induction n with
  | zero => intro k; simp only [CiglerStripHankel.S]; split_ifs <;> simp
  | succ n ih =>
    intro k
    rcases k with _ | k
    · simp only [CiglerStripHankel.S, ih, map_add, map_mul]
    · simp only [CiglerStripHankel.S, ih, map_add, map_mul]

variable {R : Type*} [CommRing R]

/-- `Φ f = 1 + X² f (f - c)`. -/
noncomputable def Phi (c : R) (f : PowerSeries R) : PowerSeries R :=
  1 + PowerSeries.X ^ 2 * (f * (f - PowerSeries.C c))

noncomputable def iter (c : R) : ℕ → PowerSeries R
  | 0 => 1
  | j + 1 => Phi c (iter c j)

theorem Phi_sub (c : R) (f f' : PowerSeries R) :
    Phi c f - Phi c f' = PowerSeries.X ^ 2 * ((f - f') * (f + f' - PowerSeries.C c)) := by
  unfold Phi; ring

theorem iter_step (c : R) : ∀ j, PowerSeries.X ^ (2 * j + 2) ∣ iter c (j + 1) - iter c j
  | 0 => ⟨1 - PowerSeries.C c, by simp [iter, Phi]⟩
  | j + 1 => by
    obtain ⟨w, hw⟩ := iter_step c j
    refine ⟨w * (iter c (j + 1) + iter c j - PowerSeries.C c), ?_⟩
    rw [show iter c (j + 1 + 1) = Phi c (iter c (j + 1)) from rfl,
      show iter c (j + 1) = Phi c (iter c j) from rfl, Phi_sub]
    rw [show Phi c (iter c j) = iter c (j + 1) from rfl, hw]
    ring

theorem iter_coeff_succ (c : R) (n j : ℕ) (h : n < 2 * j + 2) :
    PowerSeries.coeff n (iter c (j + 1)) = PowerSeries.coeff n (iter c j) := by
  have := (PowerSeries.X_pow_dvd_iff.mp (iter_step c j)) n h
  rw [map_sub, sub_eq_zero] at this
  exact this

theorem iter_coeff_stab (c : R) (n : ℕ) : ∀ j, PowerSeries.coeff n (iter c (n + j)) = PowerSeries.coeff n (iter c n)
  | 0 => rfl
  | j + 1 => by
    rw [← add_assoc, iter_coeff_succ c n (n + j) (by omega), iter_coeff_stab c n j]

theorem iter_coeff_up (c : R) (n j : ℕ) (h : n ≤ 2 * j + 1) :
    ∀ e, PowerSeries.coeff n (iter c (j + e)) = PowerSeries.coeff n (iter c j)
  | 0 => rfl
  | e + 1 => by rw [← add_assoc, iter_coeff_succ c n (j + e) (by omega), iter_coeff_up c n j h e]

theorem iter_coeff_stab' (c : R) (n j : ℕ) (h : n ≤ 2 * j + 1) :
    PowerSeries.coeff n (iter c j) = PowerSeries.coeff n (iter c n) := by
  rcases le_or_gt n j with hnj | hnj
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnj
    exact iter_coeff_stab c n d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hnj
    exact (iter_coeff_up c _ j h (d + 1)).symm

/-- The power-series root `f = 1 + X² f (f - c)`. -/
noncomputable def root (c : R) : PowerSeries R := PowerSeries.mk fun n => PowerSeries.coeff n (iter c n)

theorem root_sub_iter (c : R) (j : ℕ) : PowerSeries.X ^ (j + 1) ∣ root c - iter c j := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [map_sub, root, PowerSeries.coeff_mk, iter_coeff_stab' c n j (by omega), sub_self]

theorem eq_of_X_pow_dvd (f : PowerSeries R) (h : ∀ j, PowerSeries.X ^ (j + 1) ∣ f) : f = 0 := by
  ext n
  rw [map_zero]
  exact PowerSeries.X_pow_dvd_iff.mp (h n) n (by omega)

theorem root_eq (c : R) : root c = 1 + PowerSeries.X ^ 2 * (root c * (root c - PowerSeries.C c)) := by
  have : Phi c (root c) - root c = 0 := by
    refine eq_of_X_pow_dvd _ fun j => ?_
    have h1 : Phi c (root c) - root c = (Phi c (root c) - Phi c (iter c j)) +
        (iter c (j + 1) - iter c j) - (root c - iter c j) := by
      rw [show iter c (j + 1) = Phi c (iter c j) from rfl]; ring
    rw [h1, Phi_sub]
    refine dvd_sub (dvd_add ?_ ?_) (root_sub_iter c j)
    · exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (root_sub_iter c j) _) _
    · exact (pow_dvd_pow _ (by omega)).trans (iter_step c j)
  rw [sub_eq_zero] at this
  exact this.symm

end Series

section Columns

variable {F : Type*} [Field F] (t : F)

noncomputable def lqF (k : ℕ) : F := if k % 2 = 1 then t else 1
noncomputable def b0F (c : F) (k : ℕ) : F := if k = 0 then c else 0

/-- The Narayana series `m = 1 + X² m (m - (1 - t))`. -/
noncomputable def mN : PowerSeries F := root (1 - t)
noncomputable def mN' : PowerSeries F := (1 - PowerSeries.X ^ 2 * mN t)⁻¹
noncomputable def qN : PowerSeries F := PowerSeries.X ^ 2 * mN t * mN' t

theorem mN_eq : mN t = 1 + PowerSeries.X ^ 2 * (mN t * (mN t - PowerSeries.C (1 - t))) := root_eq _

theorem inv_cancel_of_one {f : PowerSeries F} (h : PowerSeries.constantCoeff f = 1) : f * f⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [h]; exact one_ne_zero)

theorem mN'_mul : (1 - PowerSeries.X ^ 2 * mN t) * mN' t = 1 :=
  inv_cancel_of_one (by simp)

theorem e1 : mN' t = 1 + qN t := by
  have h := mN'_mul t
  unfold qN
  linear_combination h

theorem e2 : mN t = 1 + PowerSeries.C t * qN t := by
  have h := mN'_mul t
  have hq := mN_eq t
  unfold qN
  have hC : PowerSeries.C (1 - t) = 1 - PowerSeries.C t := by rw [map_sub, map_one]
  rw [hC] at hq
  linear_combination (mN' t) * hq - (mN t - 1) * h

noncomputable def colN (k : ℕ) : PowerSeries F :=
  if k % 2 = 0 then mN t * qN t ^ (k / 2) else PowerSeries.X * mN t * mN' t * qN t ^ (k / 2)

theorem colN_even (j : ℕ) : colN t (2 * j) = mN t * qN t ^ j := by
  simp [colN, show 2 * j / 2 = j by omega]
theorem colN_odd (j : ℕ) : colN t (2 * j + 1) = PowerSeries.X * mN t * mN' t * qN t ^ j := by
  simp [colN, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega]

theorem lqF_odd (j : ℕ) : lqF t (2 * j + 1) = t := by simp [lqF, show (2 * j + 1) % 2 = 1 by omega]
theorem lqF_even (j : ℕ) : lqF t (2 * j) = 1 := by simp [lqF]

theorem table_colN (c : F) (κ : PowerSeries F) (hκ : κ * (1 - PowerSeries.C c * PowerSeries.X * mN t) = 1) :
    ∀ n k, PowerSeries.coeff n (κ * colN t k) = CiglerStripHankel.S (b0F c) (lqF t) n k := by
  have E1 := e1 t
  have E2 := e2 t
  refine table_unique _ _ (fun k => κ * colN t k) ?_ ?_
  · have c0 := colN_even t 0
    have c1 := colN_odd t 0
    have l1 : lqF t 1 = t := lqF_odd t 0
    have b0 : b0F c 0 = c := if_pos rfl
    simp only [mul_zero, zero_add, pow_zero, mul_one] at c0 c1
    simp only [c0, c1, l1, b0]
    unfold qN at E2
    linear_combination κ * E2 + hκ
  · intro k
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [colN_even, colN_odd, show 2 * j + 2 = 2 * (j + 1) by ring, colN_even, lqF_even]
      simp only [b0F, if_neg (show 2 * j + 1 ≠ 0 by omega), map_zero, zero_mul, add_zero, map_one, one_mul]
      unfold qN at E1 ⊢
      linear_combination (κ * PowerSeries.X * mN t * (PowerSeries.X ^ 2 * mN t * mN' t) ^ j) * E1
    · rw [colN_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, colN_even,
        show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by ring, colN_odd, lqF_odd]
      simp only [b0F, if_neg (show 2 * (j + 1) ≠ 0 by omega), map_zero, zero_mul, add_zero]
      unfold qN at E2 ⊢
      linear_combination (κ * (PowerSeries.X ^ 2 * mN t * mN' t) ^ (j + 1)) * E2

theorem coeff_mN (n : ℕ) : PowerSeries.coeff n (mN t) = CiglerStripHankel.S (b0F 0) (lqF t) n 0 := by
  have := table_colN t 0 1 (by simp) n 0
  rwa [one_mul, show (0 : ℕ) = 2 * 0 from rfl, colN_even, pow_zero, mul_one] at this

/-- `m / (1 - c X m)` is the moment series of the table with `b₀ = c`. -/
theorem coeff_mN_div (c : F) (n : ℕ) :
    PowerSeries.coeff n (mN t * (1 - PowerSeries.C c * PowerSeries.X * mN t)⁻¹) =
      CiglerStripHankel.S (b0F c) (lqF t) n 0 := by
  have := table_colN t c (1 - PowerSeries.C c * PowerSeries.X * mN t)⁻¹
    (by rw [mul_comm]; exact inv_cancel_of_one (by simp)) n 0
  rwa [show (0 : ℕ) = 2 * 0 from rfl, colN_even, pow_zero, mul_one, mul_comm] at this

theorem S_sign {R : Type*} [CommRing R] (lam : ℕ → R) : ∀ n k,
    CiglerStripHankel.S (fun k => if k = 0 then (-1 : R) else 0) lam n k =
      (-1) ^ (n + k) * CiglerStripHankel.S (fun k => if k = 0 then (1 : R) else 0) lam n k := by
  intro n
  induction n with
  | zero => intro k; simp only [CiglerStripHankel.S]; split_ifs with h <;> simp [h]
  | succ n ih =>
    intro k
    rcases k with _ | k
    · simp only [CiglerStripHankel.S, ih, if_pos]
      ring
    · simp only [CiglerStripHankel.S, ih, if_neg (Nat.succ_ne_zero _), zero_mul, add_zero]
      ring

theorem S_parity {R : Type*} [CommRing R] (lam : ℕ → R) : ∀ n k, (n + k) % 2 = 1 →
    CiglerStripHankel.S (fun _ => (0 : R)) lam n k = 0 := by
  intro n
  induction n with
  | zero => intro k hk; simp only [CiglerStripHankel.S]; split_ifs with h <;> simp_all
  | succ n ih =>
    intro k hk
    rcases k with _ | k
    · simp only [CiglerStripHankel.S, zero_mul, zero_add]
      rw [ih 1 (by omega), mul_zero]
    · simp only [CiglerStripHankel.S, zero_mul, add_zero]
      rw [ih k (by omega), ih (k + 2) (by omega), mul_zero, add_zero]

end Columns

section Duality

variable {F : Type*} [Field F]

theorem ell_expand (Q h g : F[X]) (M : ℕ) (hg : g.natDegree < M) :
    ∑ a ∈ Finset.range M, g.coeff a * ell Q (h * X ^ a) = ell Q (h * g) := by
  conv_rhs => rw [g.as_sum_range' M hg]
  rw [Finset.mul_sum, ell_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show h * (monomial a) (g.coeff a) = C (g.coeff a) * (h * X ^ a) by rw [← C_mul_X_pow_eq_monomial]; ring,
    ell_C_mul]

theorem ell_X_pow {Q : F[X]} (hQ : Q.Monic) (e : ℕ) (he : e < Q.natDegree) :
    ell Q (X ^ e) = if e = Q.natDegree - 1 then 1 else 0 := by
  rw [ell_low hQ (by rw [natDegree_X_pow]; exact he), coeff_X_pow]
  split_ifs <;> first | rfl | omega

/-- Complementary Hankel minors of the moments of `P/Q` and of `R/Q`, `P R ≡ 1 (mod Q)`. -/
theorem duality (Q P R : F[X]) (hQ : Q.Monic) (n L : ℕ) (hdeg : Q.natDegree = n + L)
    (hQ1 : 1 ≤ Q.natDegree) (hPR : Q ∣ P * R - 1) :
    (Matrix.of fun a b : Fin n => mom Q P (a + b)).det =
      (Matrix.of fun a b : Fin (n + L) => mom Q P (a + b)).det *
        (Matrix.of fun a b : Fin L => mom Q R (a + b)).det := by
  obtain ⟨w, hw⟩ := hPR
  have hQne : Q ≠ 1 := by rintro rfl; simp at hQ1
  let G : Matrix (Fin (n + L)) (Fin (n + L)) F := Matrix.of fun a b => mom Q P (a + b)
  let Y : Matrix (Fin (n + L)) (Fin L) F := Matrix.of fun a b => ((R * X ^ (b : ℕ)) %ₘ Q).coeff a
  have hlt : ∀ g : F[X], (g %ₘ Q).natDegree < n + L := fun g => hdeg ▸ natDegree_modByMonic_lt g hQ hQne
  have hmod : ∀ g : F[X], g %ₘ Q = g - Q * (g /ₘ Q) := fun g => by
    have := modByMonic_add_div g Q; linear_combination this
  have hGY : ∀ (a : Fin (n + L)) (b : Fin L), (G * Y) a b = ell Q (X ^ ((a : ℕ) + b)) := by
    intro a b
    rw [Matrix.mul_apply]
    simp only [G, Y, Matrix.of_apply, mom]
    rw [Fin.sum_univ_eq_sum_range (fun s => ell Q (P * X ^ ((a : ℕ) + s)) * ((R * X ^ (b : ℕ)) %ₘ Q).coeff s)]
    have := ell_expand Q (P * X ^ (a : ℕ)) ((R * X ^ (b : ℕ)) %ₘ Q) (n + L) (hlt _)
    rw [show (∑ s ∈ Finset.range (n + L), ell Q (P * X ^ ((a : ℕ) + s)) * ((R * X ^ (b : ℕ)) %ₘ Q).coeff s) =
        ∑ s ∈ Finset.range (n + L), ((R * X ^ (b : ℕ)) %ₘ Q).coeff s * ell Q (P * X ^ (a : ℕ) * X ^ s) from
      Finset.sum_congr rfl fun s _ => by rw [pow_add, ← mul_assoc]; exact mul_comm _ _, this]
    refine ell_congr hQ ⟨X ^ (a : ℕ) * (X ^ (b : ℕ) * w - P * ((R * X ^ (b : ℕ)) /ₘ Q)), ?_⟩
    rw [hmod, pow_add]
    linear_combination X ^ (a : ℕ) * X ^ (b : ℕ) * hw
  have hYGY : ∀ a b : Fin L, (Y.transpose * G * Y) a b = mom Q R (a + b) := by
    intro a b
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have h1 : ∀ c : Fin (n + L), (G * Y) c b =
        ell Q ((P * ((R * X ^ (b : ℕ)) %ₘ Q)) * X ^ (c : ℕ)) := by
      intro c
      rw [Matrix.mul_apply]
      simp only [G, Y, Matrix.of_apply, mom]
      rw [Fin.sum_univ_eq_sum_range (fun s => ell Q (P * X ^ ((c : ℕ) + s)) * ((R * X ^ (b : ℕ)) %ₘ Q).coeff s)]
      have := ell_expand Q (P * X ^ (c : ℕ)) ((R * X ^ (b : ℕ)) %ₘ Q) (n + L) (hlt _)
      rw [show (∑ s ∈ Finset.range (n + L), ell Q (P * X ^ ((c : ℕ) + s)) * ((R * X ^ (b : ℕ)) %ₘ Q).coeff s) =
          ∑ s ∈ Finset.range (n + L), ((R * X ^ (b : ℕ)) %ₘ Q).coeff s * ell Q (P * X ^ (c : ℕ) * X ^ s) from
        Finset.sum_congr rfl fun s _ => by rw [pow_add, ← mul_assoc]; exact mul_comm _ _, this]
      congr 1
      ring
    simp only [Matrix.transpose_apply, h1]
    simp only [Y, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun s => ((R * X ^ (a : ℕ)) %ₘ Q).coeff s *
      ell Q ((P * ((R * X ^ (b : ℕ)) %ₘ Q)) * X ^ s)), ell_expand _ _ _ _ (hlt _), mom]
    refine ell_congr hQ ⟨?_, ?_⟩
    · exact X ^ ((a : ℕ) + b) * R * w - P * (R * X ^ (b : ℕ)) * ((R * X ^ (a : ℕ)) /ₘ Q) -
        P * ((R * X ^ (b : ℕ)) /ₘ Q) * (R * X ^ (a : ℕ)) +
        P * Q * ((R * X ^ (b : ℕ)) /ₘ Q) * ((R * X ^ (a : ℕ)) /ₘ Q)
    · rw [hmod, hmod, pow_add]
      linear_combination X ^ (a : ℕ) * X ^ (b : ℕ) * R * hw
  have key := dual_det n L G Y
    (fun i j => by
      have := i.isLt; have := j.isLt
      rw [hGY, ell_X_pow hQ _ (by rw [hdeg, Fin.coe_castAdd]; omega),
        if_neg (by rw [hdeg, Fin.coe_castAdd]; omega)])
    (fun i j h => by
      have := i.isLt; have := j.isLt
      rw [hGY, ell_X_pow hQ _ (by rw [hdeg, Fin.coe_natAdd]; omega),
        if_neg (by rw [hdeg, Fin.coe_natAdd]; omega)])
    (fun i j h => by
      have := i.isLt; have := j.isLt
      rw [hGY, ell_X_pow hQ _ (by rw [hdeg, Fin.coe_natAdd]; omega),
        if_pos (by rw [hdeg, Fin.coe_natAdd]; omega)])
  have hN : Y.transpose * G * Y = Matrix.of fun a b : Fin L => mom Q R (a + b) := by
    ext a b; rw [hYGY]; rfl
  rw [hN] at key
  exact key

end Duality

theorem E_map {A B : Type*} [CommRing A] [CommRing B] (ψ : A →+* B) (x t : A) :
    ∀ m, ψ (CiglerStripHankel.E x t m) = CiglerStripHankel.E (ψ x) (ψ t) m
  | 0 => by simp [CiglerStripHankel.E]
  | 1 => by simp [CiglerStripHankel.E]
  | m + 2 => by
    rw [CiglerStripHankel.E_succ_succ, CiglerStripHankel.E_succ_succ, ← E_map ψ x t (m + 1), ← E_map ψ x t m]
    simp

section ZeroSeries

variable {F : Type*} [Field F] (t u : F)

/-- `g = 1/r`, the `x = 0` root: `(1-t) g = 1 + x² g (g - 1)`. -/
noncomputable def gser : PowerSeries F := PowerSeries.C u * PowerSeries.rescale u (mN t)

theorem rescale_C' (a c : F) : PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with hn <;> simp [hn]

theorem gser_eq (hu : u * (1 - t) = 1) :
    PowerSeries.C (1 - t) * gser t u = 1 + PowerSeries.X ^ 2 * gser t u * (gser t u - 1) := by
  have h := congrArg (PowerSeries.rescale u) (mN_eq t)
  simp only [map_add, map_mul, map_pow, map_sub, map_one, PowerSeries.rescale_X, rescale_C'] at h
  have hab : PowerSeries.C u * (1 - PowerSeries.C t) = (1 : PowerSeries F) := by
    rw [← map_one PowerSeries.C, ← map_sub, ← map_mul, hu, map_one]
  have hm : PowerSeries.rescale u (mN t) = (1 - PowerSeries.C t) * gser t u := by
    unfold gser; rw [← mul_assoc, mul_comm (1 - PowerSeries.C t), hab, one_mul]
  rw [hm] at h
  rw [map_sub, map_one]
  linear_combination h + PowerSeries.X ^ 2 * gser t u * (gser t u - 1) *
    (PowerSeries.C u * (1 - PowerSeries.C t) + 1) * hab

theorem coeff_gser (d : ℕ) : PowerSeries.coeff d (gser t u) = u ^ (d + 1) * PowerSeries.coeff d (mN t) := by
  rw [gser, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, pow_succ]; ring

theorem rescale_inv (a : F) (f : PowerSeries F) (hf : PowerSeries.constantCoeff f ≠ 0) :
    PowerSeries.rescale a f⁻¹ = (PowerSeries.rescale a f)⁻¹ := by
  have h1 : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hf
  have h2 := congrArg (PowerSeries.rescale a) h1
  rw [map_mul, map_one] at h2
  have hc : PowerSeries.constantCoeff (PowerSeries.rescale a f) ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [PowerSeries.eq_inv_iff_mul_eq_one hc, mul_comm, h2]

theorem coeff_gser_div (d : ℕ) :
    PowerSeries.coeff d (gser t u * (1 + PowerSeries.X * gser t u)⁻¹) =
      u ^ (d + 1) * PowerSeries.coeff d (mN t * (1 - PowerSeries.C (-1) * PowerSeries.X * mN t)⁻¹) := by
  have hc : PowerSeries.constantCoeff (1 - PowerSeries.C (-1 : F) * PowerSeries.X * mN t) ≠ 0 := by simp
  have e : PowerSeries.rescale u (1 - PowerSeries.C (-1 : F) * PowerSeries.X * mN t) =
      1 + PowerSeries.X * gser t u := by
    simp only [map_sub, map_one, map_mul, PowerSeries.rescale_X, rescale_C', gser, map_neg]
    ring
  have : gser t u * (1 + PowerSeries.X * gser t u)⁻¹ = PowerSeries.C u *
      PowerSeries.rescale u (mN t * (1 - PowerSeries.C (-1) * PowerSeries.X * mN t)⁻¹) := by
    rw [map_mul, rescale_inv _ _ hc, e, gser, mul_assoc]
  rw [this, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, pow_succ]; ring

/-- The `W`-trick: with `V_m = g E_{m+1} - E_m`, `V_{m+1} = x² g V_m`. -/
noncomputable def Es (m : ℕ) : PowerSeries F := CiglerStripHankel.E PowerSeries.X (PowerSeries.C t) m
noncomputable def Vs (m : ℕ) : PowerSeries F := gser t u * Es t (m + 1) - Es t m

theorem Vs_succ (hu : u * (1 - t) = 1) (m : ℕ) :
    Vs t u (m + 1) = PowerSeries.X ^ 2 * gser t u * Vs t u m := by
  have hg := gser_eq t u hu
  unfold Vs Es
  rw [CiglerStripHankel.E_succ_succ]
  have hC : PowerSeries.C (1 - t) = 1 - PowerSeries.C t := by rw [map_sub, map_one]
  rw [hC] at hg
  linear_combination (CiglerStripHankel.E PowerSeries.X (PowerSeries.C t) (m + 1)) * hg

theorem Vs_pow (hu : u * (1 - t) = 1) : ∀ m, Vs t u m = (PowerSeries.X ^ 2 * gser t u) ^ m * Vs t u 0
  | 0 => by simp
  | m + 1 => by rw [Vs_succ t u hu, Vs_pow hu m]; ring

theorem odd_W (hu : u * (1 - t) = 1) (j : ℕ) :
    gser t u * (Es t (j + 2) - PowerSeries.X * Es t (j + 1)) - (Es t (j + 1) - PowerSeries.X * Es t j) =
      PowerSeries.X ^ (2 * j + 1) * (gser t u ^ j * (PowerSeries.X * gser t u - 1) * Vs t u 0) := by
  have h1 := Vs_pow t u hu (j + 1)
  have h0 := Vs_pow t u hu j
  have e1 : Vs t u (j + 1) = gser t u * Es t (j + 2) - Es t (j + 1) := rfl
  have e0 : Vs t u j = gser t u * Es t (j + 1) - Es t j := rfl
  linear_combination h1 - PowerSeries.X * h0 - e1 + PowerSeries.X * e0

theorem even_W (hu : u * (1 - t) = 1) (j : ℕ) :
    (1 + PowerSeries.X * gser t u) * (Es t (j + 1) - PowerSeries.X * Es t j) -
        gser t u * (Es t (j + 2) - PowerSeries.X ^ 2 * Es t j) =
      -(PowerSeries.X ^ (2 * j + 1) * (gser t u ^ j * (PowerSeries.X * gser t u - 1) * Vs t u 0)) := by
  have h1 := Vs_pow t u hu (j + 1)
  have h0 := Vs_pow t u hu j
  have e1 : Vs t u (j + 1) = gser t u * Es t (j + 2) - Es t (j + 1) := rfl
  have e0 : Vs t u j = gser t u * Es t (j + 1) - Es t j := rfl
  linear_combination -h1 + PowerSeries.X * h0 + e1 - PowerSeries.X * e0

theorem coeff_ratio {f g h e : PowerSeries F} (hg : PowerSeries.constantCoeff g ≠ 0) (N : ℕ)
    (hrel : f - h * g = PowerSeries.X ^ N * e) (d : ℕ) (hd : d < N) :
    PowerSeries.coeff d (f * g⁻¹) = PowerSeries.coeff d h := by
  have hgg : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hg
  have : f * g⁻¹ - h = PowerSeries.X ^ N * (e * g⁻¹) := by
    linear_combination g⁻¹ * hrel + h * hgg
  have h2 := congrArg (PowerSeries.coeff d) this
  rw [map_sub, PowerSeries.coeff_X_pow_mul', if_neg (by omega), sub_eq_zero] at h2
  exact h2

end ZeroSeries

section Strip

open CiglerStripHankel.Part2Proof

abbrev Fq := FractionRing ℤ[X]

noncomputable abbrev φ : ℤ[X] →+* Fq := algebraMap ℤ[X] Fq
noncomputable abbrev tF : Fq := φ Polynomial.X

theorem φ_inj : Function.Injective φ := IsFractionRing.injective ℤ[X] Fq

theorem tF_ne : tF ≠ 0 := by
  rw [show (0 : Fq) = φ 0 from (map_zero φ).symm]
  exact fun h => Polynomial.X_ne_zero (φ_inj h)

theorem one_sub_tF_ne : 1 - tF ≠ 0 := by
  rw [show (1 : Fq) - tF = φ (1 - Polynomial.X) by simp, show (0 : Fq) = φ 0 from (map_zero φ).symm]
  intro h
  have := φ_inj h
  have h2 : (1 - Polynomial.X : ℤ[X]).coeff 1 = 0 := by rw [this]; rfl
  rw [coeff_sub, coeff_one, coeff_X_one] at h2
  norm_num at h2

noncomputable def EF (m : ℕ) : Fq[X] := CiglerStripHankel.E (X : Fq[X]) (C tF) m

theorem expand_Ep : ∀ m, expand R 2 (Ep m) = CiglerStripHankel.E (X : R[X]) (C tt) m
  | 0 => by simp [Ep, CiglerStripHankel.E]
  | 1 => by simp [Ep, CiglerStripHankel.E]
  | m + 2 => by
    rw [CiglerStripHankel.E_succ_succ, ← expand_Ep (m + 1), ← expand_Ep m]
    simp only [Ep, map_sub, map_mul, map_add, expand_X, expand_C, map_one]
    ring

theorem map_E (m : ℕ) : (CiglerStripHankel.E (X : R[X]) (C tt) m).map φ = EF m := by
  have := E_map (Polynomial.mapRingHom φ) (X : R[X]) (C tt) m
  simp only [coe_mapRingHom, Polynomial.map_X, Polynomial.map_C] at this
  rw [this, EF]
  rfl

theorem EF_deg (m : ℕ) : (EF m).natDegree ≤ 2 * m ∧ (EF m).coeff (2 * m) = 1 := by
  rw [← map_E, ← expand_Ep]
  constructor
  · refine (natDegree_map_le).trans ?_
    rw [natDegree_expand]
    have := (Ep_deg m).1
    omega
  · rw [coeff_map, mul_comm, coeff_expand_mul (by norm_num), (Ep_deg m).2, map_one]

theorem EF_zero (m : ℕ) : (EF (m + 1)).coeff 0 = -tF * (1 - tF) ^ m := by
  rw [coeff_zero_eq_eval_zero, EF]
  have := E_map (Polynomial.evalRingHom (0 : Fq)) (X : Fq[X]) (C tF) (m + 1)
  simp only [coe_evalRingHom, eval_X, eval_C] at this
  rw [this, CiglerStripHankel.E_at_zero]

theorem monic_of {p : Fq[X]} {n : ℕ} (h1 : p.natDegree ≤ n) (h2 : p.coeff n = 1) :
    p.Monic ∧ p.natDegree = n := by
  have h3 : n ≤ p.natDegree := le_natDegree_of_ne_zero (by rw [h2]; exact one_ne_zero)
  have h4 : p.natDegree = n := le_antisymm h1 h3
  exact ⟨by rw [Monic, leadingCoeff, h4, h2], h4⟩

/-- `Q_{2k+1} = E_k - x E_{k-1}`, `P_{2k+1} = x E_{k-1}`, as functions of `k - 1`. -/
noncomputable def Qod (j : ℕ) : Fq[X] := EF (j + 1) - X * EF j
noncomputable def Pod (j : ℕ) : Fq[X] := X * EF j
/-- `Q_{2k} = E_k - x² E_{k-2}`, `P_{2k} = x (E_{k-1} + x E_{k-2})`, as functions of `k - 2`. -/
noncomputable def Qev (j : ℕ) : Fq[X] := EF (j + 2) - X ^ 2 * EF j
noncomputable def Pev (j : ℕ) : Fq[X] := X * (EF (j + 1) + X * EF j)

theorem Qod_deg (j : ℕ) : (Qod j).Monic ∧ (Qod j).natDegree = 2 * j + 2 := by
  obtain ⟨a1, a2⟩ := EF_deg (j + 1)
  obtain ⟨b1, _⟩ := EF_deg j
  refine monic_of ?_ ?_
  · refine (natDegree_sub_le _ _).trans (max_le (by omega) ((natDegree_mul_le).trans ?_))
    have : (X : Fq[X]).natDegree ≤ 1 := natDegree_X_le
    omega
  · rw [Qod, coeff_sub, show 2 * j + 2 = 2 * (j + 1) by ring, a2, show 2 * (j + 1) = (2 * j + 1) + 1 by ring,
      coeff_X_mul, coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]

theorem Qev_deg (j : ℕ) : (Qev j).Monic ∧ (Qev j).natDegree = 2 * j + 4 := by
  obtain ⟨a1, a2⟩ := EF_deg (j + 2)
  obtain ⟨b1, _⟩ := EF_deg j
  refine monic_of ?_ ?_
  · refine (natDegree_sub_le _ _).trans (max_le (by omega) ((natDegree_mul_le).trans ?_))
    rw [natDegree_X_pow]
    omega
  · rw [Qev, coeff_sub, show 2 * j + 4 = 2 * (j + 2) by ring, a2, show 2 * (j + 2) = 2 * j + 2 + 2 by ring,
      coeff_X_pow_mul, coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]

theorem Qod_zero (j : ℕ) : (Qod j).coeff 0 ≠ 0 := by
  rw [Qod, coeff_sub, coeff_X_mul_zero, sub_zero, EF_zero]
  exact mul_ne_zero (neg_ne_zero.mpr tF_ne) (pow_ne_zero _ one_sub_tF_ne)

theorem Qev_zero (j : ℕ) : (Qev j).coeff 0 ≠ 0 := by
  rw [Qev, coeff_sub, show (X : Fq[X]) ^ 2 = X * X by ring, mul_assoc, coeff_X_mul_zero, sub_zero, EF_zero]
  exact mul_ne_zero (neg_ne_zero.mpr tF_ne) (pow_ne_zero _ one_sub_tF_ne)

theorem map_Qo (j : ℕ) : (Qo (j + 1)).map φ = Qod j := by
  rw [Qo, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, expand_Ep, expand_Ep, map_E, map_E, Qod]
  rfl

theorem map_Qe (j : ℕ) : (Qe (j + 2)).map φ = Qev j := by
  rw [Qe, Pe, map_sub, map_mul, expand_X, expand_Ep, expand_Ep, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, map_E, map_E, Qev]

/-- Lemma 3 over `Fq`: `P_K · x Q_{2k-1} = t x^{2k-2} + x² E_{k-2} Q_K`. -/
theorem cong_od (j : ℕ) : Pod (j + 1) * (X * Qod j) = C tF * X ^ (2 * j + 2) + X * Pod j * Qod (j + 1) := by
  have := CiglerStripHankel.congr_odd (X : Fq[X]) (C tF) j
  simp only [Pod, Qod, EF]
  linear_combination this

theorem cong_ev (j : ℕ) : Pev j * (X * Qod j) = C tF * X ^ (2 * j + 2) + X * Pod j * Qev j := by
  have := CiglerStripHankel.congr_even (X : Fq[X]) (C tF) j
  simp only [Pev, Pod, Qod, Qev, EF]
  linear_combination this

theorem mom_X {Q P : Fq[X]} (hQ : Q.Monic) (hM : 1 ≤ Q.natDegree) (n : ℕ) :
    mom (X * Q) (X * P) n = mom Q P n := by
  rw [mom, mom, ell_mul_right hQ monic_X hM (P * X ^ n), mul_comm X Q]
  congr 1; ring

theorem af_eq_a (n K : ℕ) (h : n ≤ K) : φ (CiglerStripHankel.a n K) = φ (CiglerStripHankel.af n) := by
  rw [CiglerStripHankel.a_eq_af n K h]

/-- From the recurrence and agreement below `2k`. -/
theorem mom_of_rec (Q P : Fq[X]) (M : ℕ) (hQ : Q.Monic) (hdeg : Q.natDegree = M) (c : ℕ → Fq)
    (hc : ∀ n, ∑ i ∈ Finset.range (M + 1), Q.coeff i * c (n + i) = 0)
    (h0 : ∀ n < M, c n = mom Q P n) : ∀ n, c n = mom Q P n :=
  rec_unique M Q.coeff (by rw [← hdeg]; exact hQ.coeff_natDegree) c (mom Q P) hc
    (fun n => by have := mom_rec hQ P n; rwa [hdeg] at this) h0

theorem rec_od (j n : ℕ) :
    ∑ i ∈ Finset.range (2 * (j + 1) + 1), (Qod j).coeff i * φ (CiglerStripHankel.a (n + i) (2 * (j + 1) + 1)) = 0 := by
  have := congrArg φ (rec_odd (j + 1) (by omega) n)
  rw [map_sum, map_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← map_Qo, coeff_map]

theorem rec_ev (j n : ℕ) :
    ∑ i ∈ Finset.range (2 * (j + 2) + 1), (Qev j).coeff i * φ (CiglerStripHankel.a (n + i) (2 * (j + 2))) = 0 := by
  have := congrArg φ (rec_even (j + 2) (by omega) n)
  rw [map_sum, map_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← map_Qe, coeff_map]

theorem af_zero : CiglerStripHankel.af 0 = 1 := by simp [CiglerStripHankel.af]
theorem af_one : CiglerStripHankel.af 1 = 1 := by simp [CiglerStripHankel.af, Finset.sum_range_succ]

theorem mom_od : ∀ j n, φ (CiglerStripHankel.a n (2 * (j + 1) + 1)) = mom (Qod j) (Pod j) n
  | 0, n => by
    obtain ⟨hQ, hd⟩ := Qod_deg 0
    refine mom_of_rec (Qod 0) (Pod 0) (2 * (0 + 1)) hQ hd
      (fun n => φ (CiglerStripHankel.a n (2 * (0 + 1) + 1))) (rec_od 0) (fun n hn => ?_) n
    have hQ' : Qod 0 = X ^ 2 - X - C tF := by
      simp [Qod, EF, CiglerStripHankel.E]; ring
    interval_cases n
    · rw [af_eq_a _ _ (by omega), af_zero, map_one, mom, Pod, EF]
      simp only [CiglerStripHankel.E, mul_one, pow_zero]
      rw [ell_low hQ (by rw [hd, natDegree_X]; omega), hd, coeff_X_one]
    · rw [af_eq_a _ _ (by omega), af_one, map_one, mom, Pod, EF]
      simp only [CiglerStripHankel.E, mul_one, pow_one]
      rw [ell_congr hQ (show Qod 0 ∣ X * X - (X + C tF) from ⟨1, by rw [hQ']; ring⟩),
        ell_low hQ (by
          rw [hd]
          calc (X + C tF : Fq[X]).natDegree ≤ 1 := by compute_degree
            _ < 2 := by omega), hd]
      simp
  | j + 1, n => by
    obtain ⟨hQ, hd⟩ := Qod_deg (j + 1)
    obtain ⟨hQ', hd'⟩ := Qod_deg j
    refine mom_of_rec (Qod (j + 1)) (Pod (j + 1)) (2 * (j + 1 + 1)) hQ (by rw [hd]; ring)
      (fun n => φ (CiglerStripHankel.a n (2 * (j + 1 + 1) + 1))) (rec_od (j + 1)) (fun n hn => ?_) n
    rw [af_eq_a _ _ (by omega), ← af_eq_a n (2 * (j + 1) + 1) (by omega), mom_od j n, ← mom_X hQ' (by omega)]
    refine (mom_compare hQ (monic_X.mul hQ') (by omega)
      (by rw [monic_X.natDegree_mul hQ', natDegree_X]; omega) tF (2 * j + 2) ?_ n ?_).symm
    · rw [cong_od j]; ring
    · rw [monic_X.natDegree_mul hQ', natDegree_X, hd, hd']; omega

theorem mom_ev (j n : ℕ) : φ (CiglerStripHankel.a n (2 * (j + 2))) = mom (Qev j) (Pev j) n := by
  obtain ⟨hQ, hd⟩ := Qev_deg j
  obtain ⟨hQ', hd'⟩ := Qod_deg j
  refine mom_of_rec (Qev j) (Pev j) (2 * (j + 2)) hQ (by rw [hd]; ring)
    (fun n => φ (CiglerStripHankel.a n (2 * (j + 2)))) (rec_ev j) (fun n hn => ?_) n
  rw [af_eq_a _ _ (by omega), ← af_eq_a n (2 * (j + 1) + 1) (by omega), mom_od j n, ← mom_X hQ' (by omega)]
  refine (mom_compare hQ (monic_X.mul hQ') (by omega)
    (by rw [monic_X.natDegree_mul hQ', natDegree_X]; omega) tF (2 * j + 2) ?_ n ?_).symm
  · rw [cong_ev j]; ring
  · rw [monic_X.natDegree_mul hQ', natDegree_X, hd, hd']; omega

noncomputable abbrev uF : Fq := (1 - tF)⁻¹

theorem hu : uF * (1 - tF) = 1 := inv_mul_cancel₀ one_sub_tF_ne

theorem coe_EF (m : ℕ) : ((EF m : Fq[X]) : PowerSeries Fq) = Es tF m := by
  have := E_map (Polynomial.coeToPowerSeries.ringHom (R := Fq)) (X : Fq[X]) (C tF) m
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C] at this
  exact this

theorem cc_ne (Q : Fq[X]) (h : Q.coeff 0 ≠ 0) : PowerSeries.constantCoeff (Q : PowerSeries Fq) ≠ 0 := by
  rwa [Polynomial.constantCoeff_coe]

theorem ratio_od (j d : ℕ) (hd : d ≤ 2 * j) :
    PowerSeries.coeff d ((Qod j : PowerSeries Fq) * (Qod (j + 1) : PowerSeries Fq)⁻¹) =
      PowerSeries.coeff d (gser tF uF) := by
  refine coeff_ratio (cc_ne _ (Qod_zero _)) (2 * j + 1) (e := -(gser tF uF ^ j *
    (PowerSeries.X * gser tF uF - 1) * Vs tF uF 0)) ?_ d (by omega)
  have := odd_W tF uF hu j
  simp only [Qod, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_X, coe_EF]
  linear_combination -this

theorem ratio_ev (j d : ℕ) (hd : d ≤ 2 * j) :
    PowerSeries.coeff d ((Qod j : PowerSeries Fq) * (Qev j : PowerSeries Fq)⁻¹) =
      PowerSeries.coeff d (gser tF uF * (1 + PowerSeries.X * gser tF uF)⁻¹) := by
  have hc : PowerSeries.constantCoeff (1 + PowerSeries.X * gser tF uF) ≠ 0 := by simp
  have hinv := PowerSeries.mul_inv_cancel _ hc
  refine coeff_ratio (cc_ne _ (Qev_zero _)) (2 * j + 1) (e := -((1 + PowerSeries.X * gser tF uF)⁻¹ *
    (gser tF uF ^ j * (PowerSeries.X * gser tF uF - 1) * Vs tF uF 0))) ?_ d (by omega)
  have := even_W tF uF hu j
  simp only [Qod, Qev, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_pow, coe_EF]
  linear_combination (1 + PowerSeries.X * gser tF uF)⁻¹ * this -
    (Es tF (j + 1) - PowerSeries.X * Es tF j) * hinv

/-- The dual sequence `ν = moments of R/Q`, read off at `x = 0`. -/
theorem nu_formula (Q P : Fq[X]) (j : ℕ) (hQ : Q.Monic) (hd : Q.natDegree = 2 * j + 4) (hQ0 : Q.coeff 0 ≠ 0)
    (hkey : P * (X * Qod j) = C tF * X ^ (2 * j + 2) + X * Pod j * Q) :
    ∃ R : Fq[X], Q ∣ P * R - 1 ∧ ∀ i ≤ 2 * j, mom Q R i =
      -tF⁻¹ * PowerSeries.coeff (2 * j - i) ((Qod j : PowerSeries Fq) * (Q : PowerSeries Fq)⁻¹) := by
  obtain ⟨A, B, hAB⟩ := isCoprime_X_pow hQ0 (2 * j + 2)
  have ht : C tF⁻¹ * C tF = (1 : Fq[X]) := by rw [← C_mul, inv_mul_cancel₀ tF_ne, C_1]
  refine ⟨C tF⁻¹ * (X * Qod j) * B, ⟨-A + C tF⁻¹ * X * Pod j * B, ?_⟩, fun i hi => ?_⟩
  · linear_combination (C tF⁻¹ * B) * hkey + hAB + X ^ (2 * j + 2) * B * ht
  · have e1 : (C tF⁻¹ * X ^ (i + 1) : Fq[X]).natDegree ≤ i + 1 :=
      (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
    have h1 := natDegree_mul_le (p := C tF⁻¹ * X ^ (i + 1)) (q := Qod j)
    rw [(Qod_deg j).2] at h1
    have hU : (C tF⁻¹ * X ^ (i + 1) * Qod j).natDegree + 1 < Q.natDegree + (2 * j + 2) := by
      rw [hd]; omega
    have hcong : Q ∣ X ^ (2 * j + 2) * (C tF⁻¹ * (X * Qod j) * B * X ^ i) - C tF⁻¹ * X ^ (i + 1) * Qod j := by
      refine ⟨-(C tF⁻¹ * X ^ (i + 1) * Qod j * A), ?_⟩
      linear_combination (C tF⁻¹ * X ^ (i + 1) * Qod j) * hAB
    have := ell_zero_side hQ hQ0 (by omega) (m := 2 * j + 2) (by omega) hU hcong
    rw [mom, this]
    simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
      show 2 * j + 2 - 1 = 2 * j + 1 by omega]
    rw [show PowerSeries.C tF⁻¹ * PowerSeries.X ^ (i + 1) * (Qod j : PowerSeries Fq) * (Q : PowerSeries Fq)⁻¹ =
      PowerSeries.C tF⁻¹ * (PowerSeries.X ^ (i + 1) * ((Qod j : PowerSeries Fq) * (Q : PowerSeries Fq)⁻¹)) by ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos (by omega),
      show 2 * j + 1 - (i + 1) = 2 * j - i by omega]
    ring

theorem S0_map (n k : ℕ) : CiglerStripHankel.S (b0F 0) (lqF tF) n k =
    φ (CiglerStripHankel.S (fun _ => (0 : ℤ[X])) CiglerStripHankel.lq n k) := by
  rw [← S_map]
  congr 1
  · funext i; simp [b0F]
  · funext i; simp only [lqF, CiglerStripHankel.lq]; split_ifs <;> simp

theorem Sm_map (n k : ℕ) : CiglerStripHankel.S (b0F (-1)) (lqF tF) n k =
    φ (CiglerStripHankel.S (fun k => if k = 0 then (-1 : ℤ[X]) else 0) CiglerStripHankel.lq n k) := by
  rw [← S_map]
  congr 1
  · funext i; simp only [b0F]; split_ifs <;> simp
  · funext i; simp only [lqF, CiglerStripHankel.lq]; split_ifs <;> simp

theorem val_od (d : ℕ) : PowerSeries.coeff d (gser tF uF) =
    uF ^ (d + 1) * φ (CiglerStripHankel.S (fun _ => (0 : ℤ[X])) CiglerStripHankel.lq d 0) := by
  rw [coeff_gser, coeff_mN, S0_map]

theorem val_ev (d : ℕ) : PowerSeries.coeff d (gser tF uF * (1 + PowerSeries.X * gser tF uF)⁻¹) =
    uF ^ (d + 1) * ((-1) ^ d * φ (CiglerStripHankel.af d)) := by
  rw [coeff_gser_div, coeff_mN_div, Sm_map, S_sign, add_zero, map_mul, map_pow, map_neg, map_one]
  congr 2
  exact congrArg φ (CiglerStripHankel.S_zero_eq_af d)

theorem prod_geom {F : Type*} [Field F] (w u : F) (r : ℕ) : ∀ L : ℕ,
    (∏ a ∈ Finset.range L, w * u ^ (2 * r + 1 + a)) * ∏ b ∈ Finset.range L, u ^ b = w ^ L * u ^ (L * (2 * r + L))
  | 0 => by simp
  | L + 1 => by
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc _ = ((∏ a ∈ Finset.range L, w * u ^ (2 * r + 1 + a)) * ∏ b ∈ Finset.range L, u ^ b) *
          (w * u ^ (2 * r + 1 + L) * u ^ L) := by ring
      _ = _ := by
        rw [prod_geom w u r L, show (L + 1) * (2 * r + (L + 1)) = L * (2 * r + L) + (2 * r + 1 + L) + L by ring,
          pow_add, pow_add]
        ring

/-- Reverse the dual Hankel matrix and pull out the scalar factors. -/
theorem nu_det {F : Type*} [Field F] (ν s : ℕ → F) (w u : F) (j r L : ℕ) (hL : L + r = j + 1)
    (hν : ∀ i ≤ 2 * j, ν i = w * u ^ (2 * j - i + 1) * s (2 * j - i)) :
    (Matrix.of fun a b : Fin L => ν (a + b)).det =
      w ^ L * u ^ (L * (2 * r + L)) * (Matrix.of fun a b : Fin L => s (2 * r + a + b)).det := by
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm]
  have : (Matrix.of fun a b : Fin L => ν (a + b)).submatrix Fin.revPerm Fin.revPerm =
      Matrix.of fun a b : Fin L => (w * u ^ (2 * r + 1 + (a : ℕ))) * (u ^ (b : ℕ) * s (2 * r + a + b)) := by
    ext a b
    have ha := a.isLt
    have hb := b.isLt
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.revPerm_apply, Fin.val_rev]
    rw [hν _ (by omega), show 2 * j - (L - (a + 1) + (L - (b + 1))) = 2 * r + a + b by omega]
    rw [show 2 * r + (a : ℕ) + b + 1 = (2 * r + 1 + a) + b by ring, pow_add]
    ring
  have h1 := Matrix.det_mul_column (fun a : Fin L => w * u ^ (2 * r + 1 + (a : ℕ)))
    (Matrix.of fun a b : Fin L => u ^ (b : ℕ) * s (2 * r + a + b))
  have h2 := Matrix.det_mul_row (fun b : Fin L => u ^ (b : ℕ)) (Matrix.of fun a b : Fin L => s (2 * r + a + b))
  simp only [Matrix.of_apply] at h1 h2
  rw [this, h1, h2, ← mul_assoc,
    Fin.prod_univ_eq_prod_range (fun a => w * u ^ (2 * r + 1 + a)),
    Fin.prod_univ_eq_prod_range (fun b => u ^ b), prod_geom]

theorem phi_d (n K : ℕ) : φ (CiglerStripHankel.d n K) =
    (Matrix.of fun a b : Fin (n + 1) => φ (CiglerStripHankel.a (a + b) K)).det := by
  unfold CiglerStripHankel.d CiglerStripHankel.hankel
  rw [if_neg (by omega)]
  change φ (Matrix.det (Matrix.of fun a b : Fin (n + 1) => CiglerStripHankel.a (a + b + 0) K)) = _
  rw [RingHom.map_det]
  rfl

theorem hankel_eq (c : ℕ → ℤ[X]) (m j r L : ℕ) (hL : L + r = j + 1) :
    CiglerStripHankel.hankel c m ((j : ℤ) - r) = (Matrix.of fun a b : Fin L => c (a + b + m)).det := by
  unfold CiglerStripHankel.hankel
  rcases L with _ | L
  · rw [if_pos (by omega), Matrix.det_isEmpty]
  · rw [if_neg (by omega), show (j : ℤ) - r = ((L : ℕ) : ℤ) by omega]
    rfl

theorem det_sign {F : Type*} [Field F] (x : ℕ → F) (r L : ℕ) :
    (Matrix.of fun a b : Fin L => (-1 : F) ^ (2 * r + a + b) * x (2 * r + a + b)).det =
      (Matrix.of fun a b : Fin L => x (2 * r + a + b)).det := by
  have : (Matrix.of fun a b : Fin L => (-1 : F) ^ (2 * r + a + b) * x (2 * r + a + b)) =
      Matrix.of fun a b : Fin L => (-1 : F) ^ (a : ℕ) * ((-1) ^ (b : ℕ) * x (2 * r + a + b)) := by
    ext a b
    simp only [Matrix.of_apply, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    ring
  have h1 := Matrix.det_mul_column (fun a : Fin L => (-1 : F) ^ (a : ℕ))
    (Matrix.of fun a b : Fin L => (-1 : F) ^ (b : ℕ) * x (2 * r + a + b))
  have h2 := Matrix.det_mul_row (fun b : Fin L => (-1 : F) ^ (b : ℕ)) (Matrix.of fun a b : Fin L => x (2 * r + a + b))
  simp only [Matrix.of_apply] at h1 h2
  rw [this, h1, h2, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [← mul_pow, neg_mul_neg, one_mul, one_pow, Finset.prod_const_one]

theorem duality' (Q P R : Fq[X]) (hQ : Q.Monic) (M : ℕ) (hM : Q.natDegree = M) (hM1 : 1 ≤ M)
    (hPR : Q ∣ P * R - 1) (n L : ℕ) (h : n + L = M) :
    (Matrix.of fun a b : Fin n => mom Q P (a + b)).det =
      (Matrix.of fun a b : Fin M => mom Q P (a + b)).det *
        (Matrix.of fun a b : Fin L => mom Q R (a + b)).det := by
  subst h
  exact duality Q P R hQ n L hM (by omega) hPR

theorem scalar {F : Type*} [Field F] (t u : F) (ht : t ≠ 0) (hu : u * (1 - t) = 1) (e0 L r : ℕ) :
    t ^ (e0 + (L + r + 1)) * ((-t⁻¹) ^ L * u ^ (L * (2 * r + L))) =
      t ^ (L + r + 1 + r) * (t - 1) ^ (r ^ 2) * ((-t⁻¹) ^ (L + r) * u ^ ((L + r) ^ 2) * t ^ e0) := by
  have h1 : (t - 1) ^ (r ^ 2) * u ^ (r ^ 2) = (-1) ^ (r ^ 2) := by
    rw [← mul_pow]; congr 1; linear_combination (-1 : F) * hu
  have h2 : (-1 : F) ^ (r ^ 2) * (-1) ^ r = 1 := by
    rw [← pow_add, show r ^ 2 + r = r * (r + 1) by ring]
    exact (Nat.even_mul_succ_self r).neg_one_pow
  have h3 : (t * t⁻¹) ^ r = 1 := by rw [mul_inv_cancel₀ ht, one_pow]
  symm
  calc _ = t ^ (e0 + (L + r + 1)) * ((-t⁻¹) ^ L * u ^ (L * (2 * r + L))) *
        ((t - 1) ^ (r ^ 2) * u ^ (r ^ 2) * (-1) ^ r) * (t * t⁻¹) ^ r := by ring
    _ = _ := by rw [h1, h2, h3]; ring

theorem hankel_af' (n : ℕ) :
    (Matrix.of fun a b : Fin (n + 1) => φ (CiglerStripHankel.af (a + b))).det = tF ^ ((n + 1) ^ 2 / 4) := by
  have := congrArg φ (CiglerStripHankel.hankel_af n)
  change φ (Matrix.det (Matrix.of fun a b : Fin (n + 1) => CiglerStripHankel.af (a + b))) = _ at this
  rw [RingHom.map_det, map_pow] at this
  exact this

theorem phi_hankel (c : ℕ → ℤ[X]) (m j r L : ℕ) (hL : L + r = j + 1) :
    φ (CiglerStripHankel.hankel c m ((j : ℤ) - r)) =
      (Matrix.of fun a b : Fin L => φ (c (m + a + b))).det := by
  rw [hankel_eq c m j r L hL, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [show (a : ℕ) + b + m = m + a + b by ring]

/-- `φ d(k+r) = H_M · H_L(ν)` and the evaluation of `H_L(ν)`, combined into Part 3 for one parity. -/
theorem assemble (K j : ℕ) (Q P R : Fq[X]) (hQ : Q.Monic) (hd : Q.natDegree = 2 * j + 4)
    (hPR : Q ∣ P * R - 1) (hμ : ∀ n, φ (CiglerStripHankel.a n K) = mom Q P n)
    (s : ℕ → Fq) (hν : ∀ i ≤ 2 * j, mom Q R i = -tF⁻¹ * uF ^ (2 * j - i + 1) * s (2 * j - i))
    (D : ℕ → ℕ → Fq) (hD : ∀ r L, L + r = j + 1 →
      (Matrix.of fun a b : Fin L => s (2 * r + a + b)).det = D r L)
    (e0 : ℕ) (hD0 : D 0 (j + 1) = tF ^ e0) (hk : φ (CiglerStripHankel.d (j + 2) K) = tF ^ (e0 + (j + 2)))
    (r : ℕ) (hr : r ≤ j + 1) :
    φ (CiglerStripHankel.d (j + 2 + r) K) = tF ^ (j + 2 + r) * (tF - 1) ^ (r ^ 2) * D r (j + 1 - r) := by
  have hdk : ∀ r' L', L' + r' = j + 1 → φ (CiglerStripHankel.d (j + 2 + r') K) =
      (Matrix.of fun a b : Fin (2 * j + 4) => mom Q P (a + b)).det *
        ((-tF⁻¹) ^ L' * uF ^ (L' * (2 * r' + L')) * D r' L') := by
    intro r' L' hL'
    rw [phi_d]
    simp only [hμ]
    rw [duality' Q P R hQ (2 * j + 4) hd (by omega) hPR (j + 2 + r' + 1) L' (by omega),
      nu_det (mom Q R) s (-tF⁻¹) uF j r' L' hL' hν, hD r' L' hL']
  obtain ⟨L, hL⟩ : ∃ L, L + r = j + 1 := ⟨j + 1 - r, by omega⟩
  rw [show j + 1 - r = L by omega]
  have h1 := hdk r L hL
  have h0 := hdk 0 (j + 1) (by omega)
  rw [add_zero, hk, hD0] at h0
  have hP0 : (-tF⁻¹) ^ (j + 1) * uF ^ ((j + 1) * (2 * 0 + (j + 1))) * tF ^ e0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero tF_ne)))
      (pow_ne_zero _ (inv_ne_zero one_sub_tF_ne))) (pow_ne_zero _ tF_ne)
  refine mul_right_cancel₀ hP0 ?_
  have hs' : tF ^ (e0 + (j + 2)) * ((-tF⁻¹) ^ L * uF ^ (L * (2 * r + L))) = tF ^ (j + 2 + r) *
      (tF - 1) ^ (r ^ 2) * ((-tF⁻¹) ^ (j + 1) * uF ^ ((j + 1) * (2 * 0 + (j + 1))) * tF ^ e0) := by
    have e1 : e0 + (j + 2) = e0 + (L + r + 1) := by omega
    have e2 : j + 2 + r = L + r + 1 + r := by omega
    have e3 : j + 1 = L + r := by omega
    have e4 : (j + 1) * (2 * 0 + (j + 1)) = (L + r) ^ 2 := by rw [e3]; ring
    rw [e1, e2, e4, e3]
    exact scalar tF uF tF_ne hu e0 L r
  rw [h1]
  calc _ = ((Matrix.of fun a b : Fin (2 * j + 4) => mom Q P (a + b)).det *
        ((-tF⁻¹) ^ (j + 1) * uF ^ ((j + 1) * (2 * 0 + (j + 1))) * tF ^ e0)) *
        ((-tF⁻¹) ^ L * uF ^ (L * (2 * r + L)) * D r L) := by ring
    _ = tF ^ (e0 + (j + 2)) * ((-tF⁻¹) ^ L * uF ^ (L * (2 * r + L)) * D r L) := by rw [← h0]
    _ = (tF ^ (e0 + (j + 2)) * ((-tF⁻¹) ^ L * uF ^ (L * (2 * r + L)))) * D r L := by ring
    _ = _ := by rw [hs']; ring

theorem sq_div_four_step (j : ℕ) : (j + 2 + 1) ^ 2 / 4 = (j + 1) ^ 2 / 4 + (j + 2) := by
  rw [show (j + 2 + 1) ^ 2 = (j + 1) ^ 2 + 4 * (j + 2) by ring, Nat.add_mul_div_left _ _ (by norm_num)]

theorem hk_part1 (j K : ℕ) (hK : 2 * (j + 2) ≤ K) :
    φ (CiglerStripHankel.d (j + 2) K) = tF ^ ((j + 1) ^ 2 / 4 + (j + 2)) := by
  rw [CiglerStripHankel.part1 (j + 2) K (j + 2) hK le_rfl, map_pow, sq_div_four_step]

theorem part3_even (j r : ℕ) (hr : r ≤ j + 1) :
    CiglerStripHankel.d (j + 2 + r) (2 * (j + 2)) = X ^ (j + 2 + r) * (X - 1) ^ (r ^ 2) *
      CiglerStripHankel.hankel CiglerStripHankel.af (2 * r) ((j : ℤ) - r) := by
  obtain ⟨hQ, hd⟩ := Qev_deg j
  obtain ⟨R, hPR, hν⟩ := nu_formula (Qev j) (Pev j) j hQ hd (Qev_zero j) (cong_ev j)
  apply φ_inj
  rw [map_mul, map_mul, map_pow, map_pow, map_sub, map_one]
  refine assemble (2 * (j + 2)) j (Qev j) (Pev j) R hQ hd hPR (mom_ev j)
    (fun d => (-1) ^ d * φ (CiglerStripHankel.af d)) (fun i hi => ?_)
    (fun r L => φ (CiglerStripHankel.hankel CiglerStripHankel.af (2 * r) ((j : ℤ) - r)))
    (fun r L hL => ?_) ((j + 1) ^ 2 / 4) ?_ (hk_part1 j _ le_rfl) r hr
  · rw [hν i hi, ratio_ev j _ (by omega), val_ev]; ring
  · rw [phi_hankel _ _ j r L hL]
    exact det_sign (fun d => φ (CiglerStripHankel.af d)) r L
  · rw [phi_hankel _ _ j 0 (j + 1) (by omega)]
    simp only [mul_zero, zero_add]
    exact hankel_af' j

/-- The odd half, up to the Narayana evaluation of the remaining determinant. -/
theorem part3_odd_core (j r : ℕ) (hr : r ≤ j + 1) :
    φ (CiglerStripHankel.d (j + 2 + r) (2 * (j + 2) + 1)) = tF ^ (j + 2 + r) * (tF - 1) ^ (r ^ 2) *
      (Matrix.of fun a b : Fin (j + 1 - r) =>
        φ (CiglerStripHankel.S (fun _ => (0 : ℤ[X])) CiglerStripHankel.lq (2 * r + a + b) 0)).det := by
  obtain ⟨hQ, hd⟩ := Qod_deg (j + 1)
  obtain ⟨R, hPR, hν⟩ := nu_formula (Qod (j + 1)) (Pod (j + 1)) j hQ (by rw [hd]; ring) (Qod_zero _) (cong_od j)
  refine assemble (2 * (j + 2) + 1) j (Qod (j + 1)) (Pod (j + 1)) R hQ (by rw [hd]; ring) hPR (mom_od (j + 1))
    (fun d => φ (CiglerStripHankel.S (fun _ => (0 : ℤ[X])) CiglerStripHankel.lq d 0)) (fun i hi => ?_)
    (fun r L => (Matrix.of fun a b : Fin L =>
        φ (CiglerStripHankel.S (fun _ => (0 : ℤ[X])) CiglerStripHankel.lq (2 * r + a + b) 0)).det)
    (fun r L hL => rfl) ((j + 1) ^ 2 / 4) ?_ (hk_part1 j _ (by omega)) r hr
  · rw [hν i hi, ratio_od j _ (by omega), val_od]; ring
  · simp only [mul_zero, zero_add]
    have := congrArg φ (CiglerStripHankel.heilermann (fun _ => (0 : ℤ[X])) CiglerStripHankel.lq j)
    change φ (Matrix.det (Matrix.of fun a b : Fin (j + 1) =>
      CiglerStripHankel.S (fun _ => (0 : ℤ[X])) CiglerStripHankel.lq (a + b) 0)) = _ at this
    rw [RingHom.map_det, Finset.prod_congr rfl (fun k _ => CiglerStripHankel.Lam_lq k),
      Finset.prod_pow_eq_pow_sum, CiglerStripHankel.sum_half, ← CiglerStripHankel.sq_div_four, map_pow] at this
    exact this

theorem det_parity {F : Type*} [Field F] (y : ℕ → F) (hy : ∀ n, y (2 * n + 1) = 0) (L : ℕ) :
    (Matrix.of fun a b : Fin L => y (a + b)).det =
      (Matrix.of fun a b : Fin ((L + 1) / 2) => y (2 * a + 2 * b)).det *
        (Matrix.of fun a b : Fin (L / 2) => y (2 * a + 2 * b + 2)).det := by
  let f : Fin ((L + 1) / 2) ⊕ Fin (L / 2) → Fin L := fun p => match p with
    | Sum.inl a => ⟨2 * a, by have := a.isLt; omega⟩
    | Sum.inr b => ⟨2 * b + 1, by have := b.isLt; omega⟩
  have hinj : Function.Injective f := by
    rintro (a | a) (b | b) h <;> simp only [f, Fin.mk.injEq] at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩)
  rw [← Matrix.det_submatrix_equiv_self e]
  have : (Matrix.of fun a b : Fin L => y (a + b)).submatrix e e =
      Matrix.fromBlocks (Matrix.of fun a b : Fin ((L + 1) / 2) => y (2 * a + 2 * b)) 0 0
        (Matrix.of fun a b : Fin (L / 2) => y (2 * a + 2 * b + 2)) := by
    ext p q
    rcases p with a | a <;> rcases q with b | b
    · simp [e, f]
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      simp only [e, f, Equiv.ofBijective_apply]
      rw [show 2 * (a : ℕ) + (2 * b + 1) = 2 * (a + b) + 1 by ring, hy]
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      simp only [e, f, Equiv.ofBijective_apply]
      rw [show 2 * (a : ℕ) + 1 + 2 * b = 2 * (a + b) + 1 by ring, hy]
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₂]
      simp only [e, f, Equiv.ofBijective_apply]
      congr 1; ring
  rw [this, Matrix.det_fromBlocks_zero₂₁]

theorem hankel_P (c : ℕ → ℤ[X]) (m : ℕ) (n : ℤ) (P : ℕ) (hP : (P : ℤ) = max (n + 1) 0) :
    CiglerStripHankel.hankel c m n = (Matrix.of fun a b : Fin P => c (a + b + m)).det := by
  unfold CiglerStripHankel.hankel
  split_ifs with h
  · obtain rfl : P = 0 := by omega
    rw [Matrix.det_isEmpty]
  · obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h)
    obtain rfl : P = n' + 1 := by omega
    rfl

section Narayana

open CiglerStripHankel

noncomputable abbrev S0 : ℕ → ℕ → ℤ[X] := S (fun _ => (0 : ℤ[X])) lq

theorem S0_succ_zero (n : ℕ) : S0 (n + 1) 0 = X * S0 n 1 := by simp [S0, S, lq]
theorem S0_succ_succ (n k : ℕ) : S0 (n + 1) (k + 1) = S0 n k + lq (k + 2) * S0 n (k + 2) := by simp [S0, S]

theorem F_symm0 (α β : ℕ) : CiglerStripHankel.F α β 0 = CiglerStripHankel.F β α 0 := by
  ext j; rw [F_coeff, F_coeff, add_zero, mul_comm]

theorem Od0 (i : ℕ) : S0 1 (2 * i + 1) = CiglerStripHankel.F 0 1 (i + 1) - CiglerStripHankel.F 1 0 (i + 1) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, S0_succ_succ]
  rcases i with _ | i
  · simp [S0, S, CiglerStripHankel.F, Finset.sum_range_succ]
  · simp [S0, S, CiglerStripHankel.F, Finset.sum_range_succ, Nat.choose_eq_zero_of_lt]

theorem OdToEv (m : ℕ) (h : ∀ i, S0 (2 * m + 1) (2 * i + 1) =
    CiglerStripHankel.F m (m + 1) (i + 1) - CiglerStripHankel.F (m + 1) m (i + 1)) (i : ℕ) :
    S0 (2 * m + 2) (2 * i) = CiglerStripHankel.F (m + 1) (m + 1) i - CiglerStripHankel.F (m + 2) m i := by
  rcases i with _ | i
  · have e1 := P3 (m + 1) m
    have e2 := P3 m (m + 1)
    rw [F_symm0 m (m + 1 + 1)] at e2
    rw [F_symm0 (m + 1) m] at e1
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, Nat.mul_zero, S0_succ_zero, show (1 : ℕ) = 2 * 0 + 1 from rfl,
      h 0]
    rw [show m + 2 = m + 1 + 1 by ring]
    linear_combination -e1 + e2
  · have e1 := P1 m (m + 1) (i + 1)
    have e2 := P1 (m + 1) m (i + 1)
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, show 2 * (i + 1) = (2 * i + 1) + 1 by ring, S0_succ_succ,
      show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring, h i, h (i + 1), lq_odd, show m + 2 = m + 1 + 1 by ring]
    linear_combination -e1 + e2

theorem EvToOd (m : ℕ) (h : ∀ i, S0 (2 * m + 2) (2 * i) =
    CiglerStripHankel.F (m + 1) (m + 1) i - CiglerStripHankel.F (m + 2) m i) (i : ℕ) :
    S0 (2 * (m + 1) + 1) (2 * i + 1) =
      CiglerStripHankel.F (m + 1) (m + 1 + 1) (i + 1) - CiglerStripHankel.F (m + 1 + 1) (m + 1) (i + 1) := by
  have e1 := P2 (m + 1) (m + 1) i
  have e2 := P2 (m + 2) m i
  rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring, S0_succ_succ, show 2 * i + 2 = 2 * (i + 1) by ring,
    h i, h (i + 1), lq_even, show m + 1 + 1 = m + 2 by ring]
  linear_combination -e1 + e2

theorem Od_all : ∀ m i, S0 (2 * m + 1) (2 * i + 1) =
    CiglerStripHankel.F m (m + 1) (i + 1) - CiglerStripHankel.F (m + 1) m (i + 1)
  | 0, i => Od0 i
  | m + 1, i => EvToOd m (OdToEv m (Od_all m)) i

theorem choose_identity (m i : ℕ) :
    (m + 1) * (Nat.choose (m + 1) (i + 1) * Nat.choose (m + 1) (i + 1)) =
      Nat.choose (m + 1) (i + 1) * Nat.choose (m + 1) i +
        (m + 1) * (Nat.choose (m + 2) (i + 1) * Nat.choose m (i + 1)) := by
  rcases le_or_gt i m with him | him
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le him
    have hC := Nat.choose_succ_succ (i + s + 1) i
    have hD := Nat.choose_mul_succ_eq (i + s) (i + 1)
    have hA := Nat.choose_succ_right_eq (i + s + 1) i
    rw [show i + s + 1 - (i + 1) = s by omega] at hD
    rw [show i + s + 1 - i = s + 1 by omega] at hA
    rw [show i + s + 2 = i + s + 1 + 1 by ring, hC]
    zify at hD hA ⊢
    linear_combination (↑((i + s + 1).choose (i + 1)) : ℤ) * hA -
      (↑((i + s + 1).choose i) + ↑((i + s + 1).choose (i + 1)) : ℤ) * hD
  · rw [Nat.choose_eq_zero_of_lt (show m + 1 < i + 1 by omega), Nat.choose_eq_zero_of_lt (show m < i + 1 by omega)]
    simp

theorem nar_coeff (m k : ℕ) : (nar (m + 1)).coeff k =
    if k = 0 then 0 else ((Nat.choose (m + 1) k * Nat.choose (m + 1) (k - 1) / (m + 1) : ℕ) : ℤ) := by
  rw [nar, if_neg (Nat.succ_ne_zero m), finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_Icc]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (show m + 1 < k by omega)]; simp

theorem S0_nar (m : ℕ) : S0 (2 * m) 0 = nar m := by
  rcases m with _ | m
  · simp [S0, S, nar]
  · rw [show 2 * (m + 1) = 2 * m + 2 by ring, show (0 : ℕ) = 2 * 0 from rfl, OdToEv m (Od_all m) 0]
    ext k
    rw [nar_coeff, coeff_sub, F_coeff, F_coeff]
    rcases k with _ | i
    · simp
    · rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
      try simp only [add_zero]
      have hid := choose_identity m i
      have hle : Nat.choose (m + 2) (i + 1) * Nat.choose m (i + 1) ≤
          Nat.choose (m + 1) (i + 1) * Nat.choose (m + 1) (i + 1) :=
        Nat.le_of_mul_le_mul_left (by omega : (m + 1) * _ ≤ (m + 1) * _) (Nat.succ_pos m)
      have hdiv : Nat.choose (m + 1) (i + 1) * Nat.choose (m + 1) i / (m + 1) =
          Nat.choose (m + 1) (i + 1) * Nat.choose (m + 1) (i + 1) -
            Nat.choose (m + 2) (i + 1) * Nat.choose m (i + 1) := by
        refine Nat.div_eq_of_eq_mul_right (Nat.succ_pos m) ?_
        rw [Nat.mul_sub]; omega
      rw [hdiv, Nat.cast_sub hle]

theorem odd_det (j r : ℕ) (hr : r ≤ j + 1) :
    (Matrix.of fun a b : Fin (j + 1 - r) =>
        φ (CiglerStripHankel.S (fun _ => (0 : ℤ[X])) CiglerStripHankel.lq (2 * r + a + b) 0)).det =
      φ (hankel nar r (((j : ℤ) - r) / 2) * hankel nar (r + 1) (((j : ℤ) - 1 - r) / 2)) := by
  have hpar := det_parity (fun n => φ (S0 (2 * r + n) 0))
    (fun n => by
      rw [show S0 (2 * r + (2 * n + 1)) 0 = 0 from S_parity _ _ _ (by omega), map_zero]) (j + 1 - r)
  have e : (Matrix.of fun a b : Fin (j + 1 - r) =>
      φ (CiglerStripHankel.S (fun _ => (0 : ℤ[X])) CiglerStripHankel.lq (2 * r + a + b) 0)) =
      Matrix.of fun a b : Fin (j + 1 - r) => (fun n => φ (S0 (2 * r + n) 0)) (a + b) := by
    ext a b; simp only [Matrix.of_apply, add_assoc]
  rw [e, hpar, map_mul, hankel_P nar r _ ((j + 1 - r + 1) / 2) (by omega),
    hankel_P nar (r + 1) _ ((j + 1 - r) / 2) (by omega), RingHom.map_det, RingHom.map_det]
  congr 2
  · ext a b
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [show 2 * r + (2 * (a : ℕ) + 2 * b) = 2 * (a + b + r) by ring, S0_nar]
  · ext a b
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [show 2 * r + (2 * (a : ℕ) + 2 * b + 2) = 2 * (a + b + (r + 1)) by ring, S0_nar]

end Narayana

theorem part3 : CiglerStripHankel.Part3 := by
  intro k r hr hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  refine ⟨?_, ?_⟩
  · rw [show ((j + 2 : ℕ) : ℤ) - 2 - r = (j : ℤ) - r by push_cast; ring]
    exact part3_even j r (by omega)
  · apply φ_inj
    rw [part3_odd_core j r (by omega), odd_det j r (by omega),
      show ((j + 2 : ℕ) : ℤ) - 2 - r = (j : ℤ) - r by push_cast; ring,
      show ((j + 2 : ℕ) : ℤ) - 3 - r = (j : ℤ) - 1 - r by push_cast; ring]
    simp only [map_mul, map_pow, map_sub, map_one]
    ring

end Strip

end CiglerStripHankel.Part3Proof

theorem CiglerStripHankel.statement : CiglerStripHankel.Statement :=
  CiglerStripHankel.statement_of_part3 CiglerStripHankel.Part3Proof.part3

#print axioms CiglerStripHankel.casoratian
#print axioms CiglerStripHankel.congr_odd
#print axioms CiglerStripHankel.congr_even
#print axioms CiglerStripHankel.E_at_zero
#print axioms CiglerStripHankel.heilermann
#print axioms CiglerStripHankel.part1
#print axioms CiglerStripHankel.part2
#print axioms CiglerStripHankel.statement_of_parts
#print axioms CiglerStripHankel.statement_of_part3
#print axioms CiglerStripHankel.Part3Proof.part3
#print axioms CiglerStripHankel.statement
