-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
MathOverflow 448144 (user231922, 2023): "Sequences that sum up to possible generalization of
Euler or up/down numbers (A000111)".

If A = exp(x + m ∬ A^k) and b is the recursion on binary expansions of the question, then
  ∑_{j < 2^n} b(j,m,k) = (n+1)! [x^(n+1)] A   for all n and all integers m, k.
Negative k is read as a power of the inverse series.
-/
import Mathlib

open Finset

namespace DyadicEulerSums

/-- `ℓ(n) = ⌊log₂ n⌋`. -/
def ell (n : ℕ) : ℕ := Nat.log 2 n

/-- `f(n) = n - 2^ℓ(n)`. -/
def f (n : ℕ) : ℕ := n - 2 ^ ell n

/-- Binary weight: `wt(2n+1) = wt(n) + 1`, `wt(2n) = wt(n)`, `wt(0) = 0`. -/
def wt (n : ℕ) : ℕ := if h : n = 0 then 0 else wt (n / 2) + n % 2
termination_by n
decreasing_by omega

/-- `T(n,k) = ⌊n / 2^k⌋ mod 2`. -/
def T (n k : ℕ) : ℕ := n / 2 ^ k % 2

theorem f_lt {n : ℕ} (h : n ≠ 0) : f n < 2 ^ ell n := by
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  have h2 := Nat.pow_log_le_self 2 h
  simp only [f, ell, Nat.succ_eq_add_one, pow_succ] at *
  omega

theorem f_add {n : ℕ} (h : n ≠ 0) : f n + 2 ^ ell n = n := by
  have h2 := Nat.pow_log_le_self 2 h
  simp only [f, ell] at *
  omega

theorem T_ell {n : ℕ} (h : n ≠ 0) : T n (ell n) = 1 := by
  have h1 := f_lt h
  have h2 : n / 2 ^ ell n = 1 := by
    have h3 := f_add h
    apply Nat.div_eq_of_lt_le <;> omega
  simp [T, h2]

theorem arg_lt {n j : ℕ} (h : n ≠ 0) (hj : j ∈ range (ell n + 1)) :
    f n + 2 ^ j * (1 - T n j) < n := by
  have h1 := f_add h
  have hp : 0 < 2 ^ ell n := by positivity
  rcases (Nat.lt_succ_iff_lt_or_eq.mp (mem_range.mp hj)) with hj | rfl
  · have h2 : 2 ^ j < 2 ^ ell n := Nat.pow_lt_pow_right (by norm_num) hj
    have h3 : 2 ^ j * (1 - T n j) ≤ 2 ^ j * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  · rw [T_ell h]; omega

/-- The sequence `b(n,m,k)` of the question, with `b(0) = 1` as in its PARI program. -/
def b (m k : ℤ) (n : ℕ) : ℤ :=
  if h : n = 0 then 1 else
    m * ((ell n : ℤ) - 2 * wt n + 3) * b m k (f n) +
      ∑ j ∈ (range (ell n + 1)).attach,
        k * (1 - (T n j.1 : ℤ)) * b m k (f n + 2 ^ j.1 * (1 - T n j.1))
termination_by n
decreasing_by
  · have := f_add h; have : 0 < 2 ^ ell n := by positivity
    omega
  · exact arg_lt h j.2

theorem b_zero (m k : ℤ) : b m k 0 = 1 := by rw [b]; simp

/-- The recursion, literally as printed in the question. -/
theorem b_rec (m k : ℤ) {n : ℕ} (h : n ≠ 0) :
    b m k n = m * ((ell n : ℤ) - 2 * wt n + 3) * b m k (f n) +
      ∑ j ∈ range (ell n + 1),
        k * (1 - (T n j : ℤ)) * b m k (f n + 2 ^ j * (1 - T n j)) := by
  conv_lhs => rw [b]
  rw [dite_eq_right h, sum_attach (range (ell n + 1))
    (fun j => k * (1 - (T n j : ℤ)) * b m k (f n + 2 ^ j * (1 - T n j)))]

/-- `s(n,m,k) = ∑_{j=0}^{2^n-1} b(j,m,k)`. -/
def s (m k : ℤ) (n : ℕ) : ℤ := ∑ j ∈ range (2 ^ n), b m k j

/-! ### Binary words -/

theorem T_succ (n i : ℕ) : T n (i + 1) = T (n / 2) i := by
  simp only [T, pow_succ', Nat.div_div_eq_div_mul]

theorem T_le (n i : ℕ) : T n i ≤ 1 := by
  unfold T; omega

theorem wt_zero : wt 0 = 0 := by rw [wt]; simp

theorem wt_eq (n : ℕ) : wt n = wt (n / 2) + n % 2 := by
  by_cases h : n = 0
  · subst h; simp [wt_zero]
  · conv_lhs => rw [wt, dite_eq_right h]

theorem wt_two_mul_add_one (n : ℕ) : wt (2 * n + 1) = wt n + 1 := by
  rw [wt_eq, show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega]

theorem wt_two_mul (n : ℕ) : wt (2 * n) = wt n := by
  rw [wt_eq, show 2 * n / 2 = n by omega, show 2 * n % 2 = 0 by omega, add_zero]

theorem wt_eq_sum (n : ℕ) : ∀ j < 2 ^ n, wt j = ∑ i ∈ range n, T j i := by
  induction n with
  | zero => intro j hj; obtain rfl : j = 0 := by simpa using hj
            simp [wt_zero]
  | succ n ih =>
    intro j hj
    rw [sum_range_succ', wt_eq, ih (j / 2) (by rw [pow_succ] at hj; omega)]
    simp_rw [T_succ]
    simp [T]

theorem wt_set_bit (i : ℕ) : ∀ j, T j i = 0 → wt (j + 2 ^ i) = wt j + 1 := by
  induction i with
  | zero =>
    intro j hj
    have h : j % 2 = 0 := by simpa [T] using hj
    rw [wt_eq (j + 2 ^ 0), wt_eq j, show (j + 2 ^ 0) / 2 = j / 2 by simp; omega]
    simp; omega
  | succ i ih =>
    intro j hj
    rw [T_succ] at hj
    rw [wt_eq (j + _), wt_eq j, pow_succ, show (j + 2 ^ i * 2) / 2 = j / 2 + 2 ^ i by omega,
      ih _ hj]
    omega

theorem T_set_bit {i j : ℕ} (h : T j i = 0) : T (j + 2 ^ i) i = 1 := by
  unfold T at *
  rw [Nat.add_div_right _ (by positivity)]
  omega

theorem set_bit_lt {n i j : ℕ} (hi : i < n) (hj : j < 2 ^ n) (h : T j i = 0) :
    j + 2 ^ i < 2 ^ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi
  have hp : 0 < 2 ^ i := by positivity
  have e : 2 ^ (i + d + 1) = 2 ^ i * (2 * 2 ^ d) := by ring
  rw [e] at hj ⊢
  have h1 : j / 2 ^ i < 2 * 2 ^ d := Nat.div_lt_of_lt_mul hj
  unfold T at h
  have h2 : j / 2 ^ i + 1 < 2 * 2 ^ d := by omega
  rw [mul_comm, ← Nat.div_lt_iff_lt_mul hp, Nat.add_div_right _ hp]
  exact h2

theorem T_unset_bit {i j : ℕ} (h : T j i = 1) :
    2 ^ i ≤ j ∧ T (j - 2 ^ i) i = 0 := by
  have hp : 0 < 2 ^ i := by positivity
  have h1 : 2 ^ i ≤ j := by
    by_contra hc
    simp [T, Nat.div_eq_of_lt (not_le.mp hc)] at h
  refine ⟨h1, ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h1
  unfold T at *
  rw [Nat.add_div_right _ hp] at h
  simp; omega

theorem T_add_top {n i j : ℕ} (hi : i < n) : T (j + 2 ^ n) i = T j i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hi
  unfold T
  rw [show 2 ^ (i + d + 1) = 2 ^ i * (2 * 2 ^ d) by ring,
    Nat.add_mul_div_left _ _ (by positivity)]
  omega

theorem ell_top {n j : ℕ} (hj : j < 2 ^ n) : ell (j + 2 ^ n) = n :=
  Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)

theorem b_top (m k : ℤ) {n j : ℕ} (hj : j < 2 ^ n) :
    b m k (j + 2 ^ n) = m * ((n : ℤ) + 1 - 2 * wt j) * b m k j +
      ∑ i ∈ range n, if T j i = 0 then k * b m k (j + 2 ^ i) else 0 := by
  have hp : 0 < 2 ^ n := by positivity
  have hne : j + 2 ^ n ≠ 0 := by omega
  have hf : f (j + 2 ^ n) = j := by simp [f, ell_top hj]
  have hw : wt (j + 2 ^ n) = wt j + 1 := wt_set_bit n j (by simp [T, Nat.div_eq_of_lt hj])
  have hT : T (j + 2 ^ n) n = 1 := by simpa [ell_top hj] using T_ell hne
  rw [b_rec m k hne, hf, hw, ell_top hj, sum_range_succ, hT]
  congr 1
  · push_cast; ring
  · simp only [Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [T_add_top (mem_range.mp hi)]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (T_le j i) with h | h <;> simp [h]

section Ring

variable {R : Type*} [CommRing R]

/-- Weighted block sum `∑_{j < 2^n} b(j) t^{wt j}`. -/
def W (m k : ℤ) (t : R) (n : ℕ) : R := ∑ j ∈ range (2 ^ n), (b m k j : R) * t ^ wt j

theorem flip_bit (g : ℕ → R) {n i : ℕ} (hi : i < n) :
    (∑ j ∈ range (2 ^ n), if T j i = 0 then g (j + 2 ^ i) else 0) =
      ∑ j ∈ range (2 ^ n), (T j i : R) * g j := by
  have h : ∀ j, (T j i : R) * g j = if T j i = 1 then g j else 0 := by
    intro j
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (T_le j i) with h | h <;> simp [h]
  simp_rw [h]
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (· + 2 ^ i) (· - 2 ^ i) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_range] at hj ⊢
    exact ⟨set_bit_lt hi hj.1 hj.2, T_set_bit hj.2⟩
  · intro j hj
    simp only [mem_filter, mem_range] at hj ⊢
    exact ⟨lt_of_le_of_lt (Nat.sub_le _ _) hj.1, (T_unset_bit hj.2).2⟩
  · intro j _; simp
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    exact Nat.sub_add_cancel (T_unset_bit hj.2).1
  · intro j _; rfl

/-- One more binary digit: the block sum only sees the binary weight. -/
theorem W_succ (m k : ℤ) (t : R) (n : ℕ) :
    W m k t (n + 1) = ∑ j ∈ range (2 ^ n), (b m k j : R) * t ^ wt j *
      (1 + m * ((n : R) + 1 - 2 * wt j) * t + k * wt j) := by
  have key : (∑ j ∈ range (2 ^ n), ∑ i ∈ range n,
      if T j i = 0 then (b m k (j + 2 ^ i) : R) * t ^ wt (j + 2 ^ i) else 0) =
      ∑ j ∈ range (2 ^ n), (wt j : R) * ((b m k j : R) * t ^ wt j) := by
    rw [sum_comm, sum_congr rfl fun i hi =>
      flip_bit (fun j => (b m k j : R) * t ^ wt j) (mem_range.mp hi), sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_mul, wt_eq_sum n j (mem_range.mp hj), Nat.cast_sum]
  have top : ∀ j ∈ range (2 ^ n), (b m k (2 ^ n + j) : R) * t ^ wt (2 ^ n + j) =
      (b m k j : R) * t ^ wt j * (m * ((n : R) + 1 - 2 * wt j) * t) +
        k * ∑ i ∈ range n,
          if T j i = 0 then (b m k (j + 2 ^ i) : R) * t ^ wt (j + 2 ^ i) else 0 := by
    intro j hj
    have hj := mem_range.mp hj
    rw [add_comm (2 ^ n) j, b_top m k hj, wt_set_bit n j (by simp [T, Nat.div_eq_of_lt hj])]
    push_cast
    rw [add_mul, sum_mul, mul_sum]
    congr 1
    · ring
    · refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [wt_set_bit i j h]; ring
      · simp
  rw [W, pow_succ, mul_two, sum_range_add, sum_congr rfl top, sum_add_distrib, ← mul_sum, key,
    mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

end Ring

/-! ### Power series side -/

open PowerSeries in
/-- Formal integral with zero constant term. -/
noncomputable def integ (p : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else coeff (n - 1) p / n

/-- Integer power of a power series; negative exponents use the inverse series. -/
noncomputable def ipow (p : PowerSeries ℚ) : ℤ → PowerSeries ℚ
  | Int.ofNat n => p ^ n
  | Int.negSucc n => p⁻¹ ^ (n + 1)

/-- `A = exp(x + m ∬ A^k dx dx)` as an identity of formal power series. -/
def IsEgf (m k : ℤ) (A : PowerSeries ℚ) : Prop :=
  A = (PowerSeries.exp ℚ).subst
    (PowerSeries.X + (m : PowerSeries ℚ) * integ (integ (ipow A k)))

open PowerSeries

local notation "D" => PowerSeries.derivative (R := ℚ)

theorem D_integ (p : PowerSeries ℚ) : D (integ p) = p := by
  ext n
  have : (n : ℚ) + 1 ≠ 0 := by positivity
  simp [integ, coeff_derivative, this]

theorem constantCoeff_integ (p : PowerSeries ℚ) : constantCoeff (integ p) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [integ]

theorem D_intCast (m : ℤ) : D (m : PowerSeries ℚ) = 0 := (D).map_intCast m

theorem constantCoeff_ipow {A : PowerSeries ℚ} (h : constantCoeff A = 1) (k : ℤ) :
    constantCoeff (ipow A k) = 1 := by
  cases k <;> simp [ipow, h]

theorem D_ipow {A u : PowerSeries ℚ} (h : constantCoeff A = 1) (hD : D A = A * u) (k : ℤ) :
    D (ipow A k) = k * ipow A k * u := by
  have hinv : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A (by simp [h])
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp [ipow]
    | succ n =>
      simp only [ipow, derivative_pow, hD, Nat.add_sub_cancel, Int.ofNat_eq_natCast]
      push_cast; ring
  | negSucc n =>
    simp only [ipow, derivative_pow, derivative_inv', hD, Nat.add_sub_cancel, Int.cast_negSucc]
    push_cast
    linear_combination (-((n : PowerSeries ℚ) + 1) * A⁻¹ ^ n * A⁻¹ * u) * hinv

/-- The differential system behind the conjecture: with `u = A'/A` and `t = A^k / u²`, each term of
the block sum is differentiated into the terms of the next block. -/
theorem D_term {A u v Y : PowerSeries ℚ} (m k : ℤ) (hA : D A = A * u) (hu : D u = m * Y)
    (hY : D Y = k * Y * u) (huv : u * v = 1) (hv : D v = -v ^ 2 * D u) (n w : ℕ) :
    D (A * u ^ (n + 1) * (Y * v ^ 2) ^ w) =
      A * u ^ (n + 2) * ((Y * v ^ 2) ^ w *
        (1 + m * ((n : PowerSeries ℚ) + 1 - 2 * w) * (Y * v ^ 2) + k * w)) := by
  obtain ⟨t, ht⟩ : ∃ t, t = Y * v ^ 2 := ⟨_, rfl⟩
  have hYt : Y = u ^ 2 * t := by
    rw [ht]; linear_combination (-Y * (u * v + 1)) * huv
  have hDt : D t = u * (k * t - 2 * m * t ^ 2) := by
    rw [ht, Derivation.leibniz, derivative_pow, hv, hu, hY]
    simp only [smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    linear_combination (2 * m * Y ^ 2 * v ^ 3) * huv
  have hDtw : D (t ^ w) = w * t ^ w * u * (k - 2 * m * t) := by
    cases w with
    | zero => simp
    | succ w => rw [derivative_pow, hDt, Nat.add_sub_cancel]; push_cast; ring
  rw [← ht, Derivation.leibniz, Derivation.leibniz, hDtw, derivative_pow, hu, hA, hYt]
  simp only [smul_eq_mul, Nat.add_sub_cancel]
  push_cast; ring

section Egf

variable {m k : ℤ} {A : PowerSeries ℚ}

theorem hasSubst_arg (m : ℤ) (p : PowerSeries ℚ) :
    HasSubst (X + (m : PowerSeries ℚ) * integ p) :=
  HasSubst.of_constantCoeff_zero' (by simp [constantCoeff_integ])

theorem constantCoeff_exp_arg (m : ℤ) (p : PowerSeries ℚ) :
    constantCoeff ((PowerSeries.exp ℚ).subst (X + (m : PowerSeries ℚ) * integ p)) = 1 := by
  have h := constantCoeff_subst_of_constantCoeff_zero
    (a := X + (m : PowerSeries ℚ) * integ p) (by
      change constantCoeff (X + (m : PowerSeries ℚ) * integ p) = 0
      simp [constantCoeff_integ]) (PowerSeries.exp ℚ)
  rw [constantCoeff_exp, map_one] at h
  exact h

theorem IsEgf.const (h : IsEgf m k A) : constantCoeff A = 1 := by
  rw [h]; exact constantCoeff_exp_arg m _

theorem IsEgf.deriv (h : IsEgf m k A) : D A = A * (1 + m * integ (ipow A k)) := by
  conv_lhs => rw [h]
  rw [derivative_subst (hasSubst_arg m _), derivative_exp, ← h]
  simp [Derivation.leibniz, D_integ]

theorem iterate_D (h : IsEgf m k A) (n : ℕ) :
    (D)^[n + 1] A = A * (1 + m * integ (ipow A k)) ^ (n + 1) *
      W m k (ipow A k * (1 + m * integ (ipow A k))⁻¹ ^ 2) n := by
  set u := 1 + (m : PowerSeries ℚ) * integ (ipow A k) with hudef
  have hu : D u = m * ipow A k := by simp [hudef, Derivation.leibniz, D_integ]
  have huv : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel u (by simp [hudef, constantCoeff_integ])
  induction n with
  | zero => simp [W, b_zero, wt_zero, h.deriv, hudef]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, W_succ, W, mul_sum, mul_sum, map_sum]
    refine sum_congr rfl fun j _ => ?_
    have hb := D_term m k h.deriv hu (D_ipow h.const h.deriv k) huv (derivative_inv' u) n (wt j)
    rw [mul_left_comm, Derivation.leibniz, D_intCast, hb]
    simp only [smul_eq_mul, mul_zero, add_zero]
    ring

/-- **MathOverflow 448144.** For every solution `A` of `A = exp(x + m ∬ A^k)`, the block sum
`s(n,m,k)` is the coefficient `a(n+1,m,k) = (n+1)! [x^(n+1)] A`. -/
theorem s_eq_coeff (h : IsEgf m k A) (n : ℕ) :
    (s m k n : ℚ) = (n + 1).factorial * coeff (n + 1) A := by
  rw [← constantCoeff_iterate_derivative, iterate_D h]
  simp [W, s, h.const, constantCoeff_ipow h.const, constantCoeff_integ]

end Egf

/-! ### The series `A` exists and is unique, so `a(n,m,k)` is well defined -/

theorem coeff_congr {N : ℕ} {p q : PowerSeries ℚ} (h : X ^ N ∣ p - q) {i : ℕ} (hi : i < N) :
    coeff i p = coeff i q := by
  have := X_pow_dvd_iff.mp h i hi
  rwa [map_sub, sub_eq_zero] at this

theorem ipow_congr {N : ℕ} {p q : PowerSeries ℚ} (hp : constantCoeff p = 1)
    (hq : constantCoeff q = 1) (h : X ^ N ∣ p - q) (k : ℤ) : X ^ N ∣ ipow p k - ipow q k := by
  cases k with
  | ofNat n => exact h.trans (sub_dvd_pow_sub_pow p q n)
  | negSucc n =>
    refine Dvd.dvd.trans ?_ (sub_dvd_pow_sub_pow p⁻¹ q⁻¹ (n + 1))
    have h1 : p * p⁻¹ = 1 := PowerSeries.mul_inv_cancel p (by simp [hp])
    have h2 : q * q⁻¹ = 1 := PowerSeries.mul_inv_cancel q (by simp [hq])
    have e : p⁻¹ - q⁻¹ = (p - q) * (-(p⁻¹ * q⁻¹)) := by
      linear_combination q⁻¹ * h1 - p⁻¹ * h2
    rw [e]; exact h.mul_right _

theorem integ_congr {N : ℕ} {p q : PowerSeries ℚ} (h : X ^ N ∣ p - q) :
    X ^ (N + 1) ∣ integ p - integ q := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [map_sub, sub_eq_zero]
  cases i with
  | zero => simp [integ]
  | succ i => simp [integ, coeff_congr h (show i < N by omega)]

/-- The right-hand side `exp(x + m ∬ A^k)`. -/
noncomputable def Phi (m k : ℤ) (A : PowerSeries ℚ) : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst (X + (m : PowerSeries ℚ) * integ (integ (ipow A k)))

theorem Phi_congr (m k : ℤ) {N : ℕ} {p q : PowerSeries ℚ} (hp : constantCoeff p = 1)
    (hq : constantCoeff q = 1) (h : X ^ N ∣ p - q) : X ^ (N + 1) ∣ Phi m k p - Phi m k q := by
  have h1 := integ_congr (integ_congr (ipow_congr hp hq h k))
  have h2 : X ^ (N + 1) ∣ (X + (m : PowerSeries ℚ) * integ (integ (ipow p k))) -
      (X + (m : PowerSeries ℚ) * integ (integ (ipow q k))) := by
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    exact ((pow_dvd_pow X (by omega)).trans h1).mul_left _
  rw [X_pow_dvd_iff]
  intro i hi
  rw [map_sub, sub_eq_zero, Phi, Phi, coeff_subst' (hasSubst_arg m _),
    coeff_subst' (hasSubst_arg m _)]
  exact finsum_congr fun d => by rw [coeff_congr (h2.trans (sub_dvd_pow_sub_pow _ _ d)) hi]

theorem exists_isEgf (m k : ℤ) : ∃ A, IsEgf m k A := by
  let S : ℕ → PowerSeries ℚ := fun n => (Phi m k)^[n] 1
  have hS : ∀ n, S (n + 1) = Phi m k (S n) := fun n => Function.iterate_succ_apply' _ _ _
  have h1 : ∀ n, constantCoeff (S n) = 1 := by
    intro n
    cases n with
    | zero => simp [S]
    | succ n => rw [hS]; exact constantCoeff_exp_arg m _
  have step : ∀ n, X ^ n ∣ S (n + 1) - S n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := Phi_congr m k (h1 (n + 1)) (h1 n) ih; rwa [← hS, ← hS] at this
  have far : ∀ n d, X ^ n ∣ S (n + d) - S n := by
    intro n d
    induction d with
    | zero => simp
    | succ d ih =>
      have := dvd_add ((pow_dvd_pow X (Nat.le_add_right n d)).trans (step (n + d))) ih
      rwa [sub_add_sub_cancel] at this
  let A : PowerSeries ℚ := PowerSeries.mk fun n => coeff n (S (n + 1))
  have hA : ∀ n, X ^ n ∣ A - S n := by
    intro n
    rw [X_pow_dvd_iff]
    intro i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ n from hi)
    rw [map_sub, sub_eq_zero, coeff_congr (far (i + 1) d) (Nat.lt_succ_self i)]
    simp [A]
  have hA1 : constantCoeff A = 1 := by
    have := coeff_congr (hA 1) Nat.zero_lt_one
    simpa [h1] using this
  refine ⟨A, ?_⟩
  change A = Phi m k A
  ext i
  rw [coeff_congr (hA (i + 1)) (Nat.lt_succ_self i), hS]
  exact (coeff_congr (Phi_congr m k hA1 (h1 i) (hA i)) (Nat.lt_succ_self i)).symm

theorem existsUnique_isEgf (m k : ℤ) : ∃! A, IsEgf m k A := by
  obtain ⟨A, hA⟩ := exists_isEgf m k
  refine ⟨A, hA, fun B hB => ?_⟩
  ext n
  cases n with
  | zero => simp [hA.const, hB.const]
  | succ n =>
    have h := (s_eq_coeff hB n).symm.trans (s_eq_coeff hA n)
    exact mul_left_cancel₀ (by exact_mod_cast (n + 1).factorial_ne_zero) h

/-- The e.g.f. of the question. -/
noncomputable def egf (m k : ℤ) : PowerSeries ℚ := (existsUnique_isEgf m k).choose

/-- `a(n,m,k) = n! [xⁿ] A`. -/
noncomputable def a (m k : ℤ) (n : ℕ) : ℚ := n.factorial * coeff n (egf m k)

/-- The conjecture as printed: `s(n,m,k) = a(n+1,m,k)`. -/
theorem conjecture (m k : ℤ) (n : ℕ) : (s m k n : ℚ) = a m k (n + 1) :=
  s_eq_coeff (existsUnique_isEgf m k).choose_spec.1 n

example : (List.range 4).map (s 1 3) = [1, 2, 7, 34] := by
  decide +kernel

end DyadicEulerSums

#print axioms DyadicEulerSums.conjecture
#print axioms DyadicEulerSums.existsUnique_isEgf
#print axioms DyadicEulerSums.s_eq_coeff
#print axioms DyadicEulerSums.b_rec
