-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
Kalita–Saikia, arXiv:2612.30858, final-section conjecture: for k ≡ 1 (mod 4), N ≡ 3, 5 (mod 8),
M_k(4N) ≡ M_k(N) (mod 32); for k ≡ 4 (mod 8), N ≡ 5 (mod 8), M_k(4N) ≡ M_k(N) (mod 128).
Main theorems: `main_32`, `main_128`. Definitions `Overpartition`, `Overpartition.missing`, `M` follow the paper literally.
-/
import Mathlib

namespace OverpartitionMissingIntegers

section PartA
open PowerSeries Finset

/-- `X^j / (1 - X^j)`. -/
noncomputable def lam (j : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun n => if n ≠ 0 ∧ j ∣ n then 1 else 0

lemma lam_spec {j : ℕ} (hj : 0 < j) : lam j * (1 - X ^ j) = X ^ j := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_X_pow, lam, coeff_mk]
  by_cases h : j ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : (j ∣ j + m) ↔ j ∣ m := by simp
    rw [ite_eq_left h, coeff_mk, Nat.add_sub_cancel_left]
    by_cases hm : m = 0
    · subst hm; simp [hj.ne']
    · have h2 : j + m ≠ 0 := by omega
      have h3 : ¬ (j + m = j) := by omega
      simp [h1, hm, h3, hj.ne']
  · have h1 : n ≠ j := by omega
    have h2 : ¬ (n ≠ 0 ∧ j ∣ n) := fun ⟨h0, hd⟩ => h (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd)
    rw [ite_eq_right h2, ite_eq_right h, ite_eq_right h1, sub_zero]

/-- `E n = ∏_{i=1}^n (1 + X^i)`. -/
noncomputable def E (n : ℕ) : ℤ⟦X⟧ := ∏ i ∈ range n, (1 + X ^ (i + 1))

/-- `N j n = ∏_{i=j+1}^n (1 - X^i)`. -/
noncomputable def N (j n : ℕ) : ℤ⟦X⟧ := ∏ i ∈ Ico j n, (1 - X ^ (i + 1))

lemma E_succ (n : ℕ) : E (n + 1) = E n * (1 + X ^ (n + 1)) := prod_range_succ _ _
lemma N_succ_right {j n : ℕ} (h : j ≤ n) : N j (n + 1) = N j n * (1 - X ^ (n + 1)) :=
  prod_Ico_succ_top h _
lemma N_succ_left {j n : ℕ} (h : j < n) : N j n = (1 - X ^ (j + 1)) * N (j + 1) n :=
  prod_eq_prod_Ico_succ_bot h _
lemma N_self (n : ℕ) : N n n = 1 := by simp [N]

/-- `W n`, the finite form of Gauss's theta identity. -/
noncomputable def W (n : ℕ) : ℤ⟦X⟧ :=
  N 0 n + ∑ j ∈ range n, (-1) ^ (j + 1) * 2 * E j * N (j + 1) n * X ^ ((j + 1) * (n + 1))

/-- Truncated theta series. -/
noncomputable def th (n : ℕ) : ℤ⟦X⟧ := ∑ j ∈ range n, (-1) ^ (j + 1) * X ^ ((j + 1) ^ 2)

lemma tele (n J : ℕ) (hJ : J ≤ n) :
    N 0 n * ((1 - X ^ (n + 1)) - (1 + X ^ (n + 1))) +
      ∑ j ∈ range J, (-1) ^ (j + 1) * 2 * E j * N (j + 1) n * X ^ ((j + 1) * (n + 1)) *
        (X ^ (j + 1) * (1 - X ^ (n + 1)) - (1 + X ^ (n + 1))) =
      (-1) ^ (J + 1) * 2 * E J * N J n * X ^ ((J + 1) * (n + 1)) := by
  induction J with
  | zero => simp [E]; ring
  | succ J ih =>
    rw [sum_range_succ, ← add_assoc, ih (by omega), N_succ_left (show J < n by omega), E_succ]
    ring

lemma W_eq (n : ℕ) : W n = E n * (1 + 2 * th n) := by
  induction n with
  | zero => simp [W, E, N, th]
  | succ n ih =>
    have key : W (n + 1) = (1 + X ^ (n + 1)) * W n +
        E (n + 1) * (2 * (-1) ^ (n + 1) * X ^ ((n + 1) ^ 2)) := by
      have t := tele n n le_rfl
      rw [N_self] at t
      have e : ∀ j ∈ range n, (-1 : ℤ⟦X⟧) ^ (j + 1) * 2 * E j * N (j + 1) (n + 1) *
          X ^ ((j + 1) * (n + 1 + 1)) = (1 + X ^ (n + 1)) *
          ((-1) ^ (j + 1) * 2 * E j * N (j + 1) n * X ^ ((j + 1) * (n + 1))) +
          (-1) ^ (j + 1) * 2 * E j * N (j + 1) n * X ^ ((j + 1) * (n + 1)) *
          (X ^ (j + 1) * (1 - X ^ (n + 1)) - (1 + X ^ (n + 1))) := by
        intro j hj
        rw [N_succ_right (by have := mem_range.1 hj; omega)]
        ring
      rw [W, sum_range_succ, sum_congr rfl e, sum_add_distrib, ← mul_sum, N_self,
        N_succ_right (Nat.zero_le n), W, E_succ]
      linear_combination t
    rw [key, ih, E_succ, th, th, sum_range_succ]
    ring

lemma E_isUnit (n : ℕ) : IsUnit (E n) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [E, map_prod]

/-- `a m = ∏_{j<m} (1 - 3 X^j)/(1 - X^{j+1})`. -/
noncomputable def a (m : ℕ) : ℤ⟦X⟧ := ∏ j ∈ range m, (1 - 3 * X ^ j) * (1 + lam (j + 1))

lemma a_succ (m : ℕ) : a (m + 1) * (1 - X ^ (m + 1)) = a m * (1 - 3 * X ^ m) := by
  rw [a, prod_range_succ, ← a]
  linear_combination a m * (1 - 3 * X ^ m) * lam_spec (show 0 < m + 1 by omega)

noncomputable def G (M i : ℕ) : ℤ⟦X⟧ := ∑ m ∈ range (M + 1), (-1) ^ m * a m * X ^ ((i + 1) * m)

lemma G_step (M i : ℕ) : G M i * (1 + X ^ (i + 1)) - G M (i + 1) * (1 + 3 * X ^ (i + 1)) =
    (-1) ^ M * a M * (1 - 3 * X ^ M) * X ^ ((i + 1) * (M + 1)) := by
  induction M with
  | zero => simp [G, a]; ring
  | succ M ih =>
    have e : ∀ i, G (M + 1) i = G M i + (-1) ^ (M + 1) * a (M + 1) * X ^ ((i + 1) * (M + 1)) :=
      fun i => sum_range_succ _ _
    rw [e, e]
    linear_combination ih - (-1) ^ M * X ^ ((i + 1) * (M + 1)) * a_succ M

lemma G_far (M L : ℕ) : X ^ (L + 1) ∣ G M L - 1 := by
  rw [G, sum_range_succ']
  simp only [pow_zero, a, range_zero, prod_empty, mul_zero, mul_one, add_sub_cancel_right]
  refine dvd_sum fun m _ => Dvd.dvd.mul_left (pow_dvd_pow _ ?_) _
  nlinarith

lemma G_iter (M L : ℕ) : X ^ (M + 1) ∣ G M 0 * E L - G M L * ∏ i ∈ range L, (1 + 3 * X ^ (i + 1)) := by
  induction L with
  | zero => simp [E]
  | succ L ih =>
    have h1 : X ^ (M + 1) ∣ G M L * (1 + X ^ (L + 1)) - G M (L + 1) * (1 + 3 * X ^ (L + 1)) := by
      rw [G_step]; exact Dvd.dvd.mul_left (pow_dvd_pow _ (by nlinarith)) _
    rw [E_succ, prod_range_succ]
    have := dvd_add (ih.mul_right (1 + X ^ (L + 1)))
      (h1.mul_right (∏ i ∈ range L, (1 + 3 * X ^ (i + 1))))
    convert this using 1; ring

noncomputable def Q (n : ℕ) : ℤ⟦X⟧ := ∏ i ∈ range n, (1 + 4 * lam (i + 1))

lemma prod_three (n : ℕ) : ∏ i ∈ range n, (1 + 3 * X ^ (i + 1)) = N 0 n * Q n := by
  rw [N, Q, ← range_eq_Ico, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  linear_combination -4 * lam_spec (show 0 < i + 1 by omega)

/-- Finite form of `F = φ(-q) ∏ (1 + 4 q^j/(1-q^j))`. -/
theorem G_eq (n : ℕ) : X ^ (n + 1) ∣ G n 0 - (1 + 2 * th n) * Q n := by
  have h1 := G_iter n n
  have h2 := (G_far n n).mul_right (∏ i ∈ range n, (1 + 3 * X ^ (i + 1)))
  have h3 : X ^ (n + 1) ∣ W n - N 0 n := by
    rw [W, add_sub_cancel_left]
    exact dvd_sum fun j _ => Dvd.dvd.mul_left (pow_dvd_pow _ (by nlinarith)) _
  have h4 := dvd_sub (dvd_add h1 h2) (h3.mul_right (Q n))
  rw [← (E_isUnit n).dvd_mul_left]
  convert h4 using 1
  rw [W_eq, prod_three]; ring

lemma Q_expand (n : ℕ) : ∃ e r : ℤ⟦X⟧, Q n = 1 + 4 * (∑ i ∈ range n, lam (i + 1)) + 16 * e + 64 * r ∧
    2 * e = (∑ i ∈ range n, lam (i + 1)) ^ 2 - ∑ i ∈ range n, lam (i + 1) ^ 2 := by
  induction n with
  | zero => exact ⟨0, 0, by simp [Q], by simp⟩
  | succ n ih =>
    obtain ⟨e, r, h1, h2⟩ := ih
    refine ⟨e + (∑ i ∈ range n, lam (i + 1)) * lam (n + 1), r + e * lam (n + 1) + 4 * r * lam (n + 1), ?_, ?_⟩
    · rw [Q, prod_range_succ, ← Q, h1, sum_range_succ]; ring
    · rw [sum_range_succ, sum_range_succ]; linear_combination h2

lemma a_X (m : ℕ) : a (m + 1) * X ^ (m + 1) =
    ∏ i ∈ range (m + 1), (1 - 2 * lam (i + 1)) - ∏ i ∈ range m, (1 - 2 * lam (i + 1)) := by
  have h : ∀ m, a (m + 1) = -2 * (1 + lam (m + 1)) * ∏ i ∈ range m, (1 - 2 * lam (i + 1)) := by
    intro m
    induction m with
    | zero => simp [a]; ring
    | succ m ih =>
      rw [a, prod_range_succ, ← a, ih, prod_range_succ]
      linear_combination -6 * (1 + lam (m + 1 + 1)) * (∏ i ∈ range m, (1 - 2 * lam (i + 1))) *
        lam_spec (show 0 < m + 1 by omega)
  rw [h, prod_range_succ]
  linear_combination 2 * (∏ i ∈ range m, (1 - 2 * lam (i + 1))) * lam_spec (show 0 < m + 1 by omega)

end PartA

section PartB
open PowerSeries Finset

noncomputable def T : ℤ⟦X⟧ := PowerSeries.mk fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0
noncomputable def A : ℤ⟦X⟧ := rescale (-1) T
noncomputable def Bs : ℤ⟦X⟧ := PowerSeries.mk fun n => (#n.divisors : ℤ)
noncomputable def P2 : ℤ⟦X⟧ := PowerSeries.mk fun n => ∑ x ∈ n.divisors, ((x : ℤ) - 1)

/-- shape of the generating function -/
noncomputable def Dd (A B V R : ℤ⟦X⟧) : ℤ⟦X⟧ := (1 + 2 * A) * (1 + 4 * B + 16 * V + 64 * R)

lemma alg1 (A B V R : ℤ⟦X⟧) (t : ℕ) : ∃ Z, Dd A B V R ^ (1 + 4 * t) =
    1 + 2 * A + 4 * B + 8 * (A * B) + 16 * V +
      8 * t * (A + A ^ 2 + 2 * A ^ 3 + 2 * A ^ 4 + 2 * B) + 32 * Z := by
  have h4 : ∃ Z, Dd A B V R ^ 4 = 1 + 8 * (A + 3 * A ^ 2 + 2 * A ^ 4 + 2 * B) + 32 * Z := by
    refine ⟨(1 + 8 * (A + 3 * A ^ 2 + 4 * A ^ 3 + 2 * A ^ 4)) *
      (2 * (V + 4 * R) + 3 * (B + 4 * (V + 4 * R)) ^ 2 + 8 * (B + 4 * (V + 4 * R)) ^ 3 +
        8 * (B + 4 * (V + 4 * R)) ^ 4) + A ^ 3 + 4 * (A + 3 * A ^ 2 + 4 * A ^ 3 + 2 * A ^ 4) * B, ?_⟩
    rw [Dd]; ring
  obtain ⟨Z, hZ⟩ := h4
  have ht : ∃ Y, (Dd A B V R ^ 4) ^ t = 1 + 8 * t * (A + 3 * A ^ 2 + 2 * A ^ 4 + 2 * B) + 32 * Y := by
    induction t with
    | zero => exact ⟨0, by simp⟩
    | succ t ih =>
      obtain ⟨Y, hY⟩ := ih
      rw [pow_succ, hY, hZ]
      refine ⟨Z + Y + 2 * t * (A + 3 * A ^ 2 + 2 * A ^ 4 + 2 * B) ^ 2 +
        8 * t * (A + 3 * A ^ 2 + 2 * A ^ 4 + 2 * B) * Z +
        8 * (A + 3 * A ^ 2 + 2 * A ^ 4 + 2 * B) * Y + 32 * Y * Z, ?_⟩
      push_cast; ring
  obtain ⟨Y, hY⟩ := ht
  rw [pow_add, pow_one, pow_mul, hY]
  refine ⟨A * V + 2 * (1 + 2 * A) * R + Dd A B V R * Y +
    t * (A ^ 2 + A ^ 3 + A ^ 5 + A * B) +
    t * (1 + 2 * A) * (B + 4 * V + 16 * R) * (A + 3 * A ^ 2 + 2 * A ^ 4 + 2 * B), ?_⟩
  rw [Dd]; ring

lemma alg2 (A B V R : ℤ⟦X⟧) (t : ℕ) : ∃ Z, Dd A B V R ^ (4 + 8 * t) =
    1 + 8 * A + 24 * A ^ 2 + 32 * A ^ 3 + 16 * A ^ 4 + 16 * B + 64 * V + 96 * B ^ 2 +
      16 * t * (A + 7 * A ^ 2 + 4 * A ^ 3 + 6 * A ^ 4 + 2 * B + 4 * B ^ 2) + 128 * Z := by
  set u := A + 3 * A ^ 2 + 4 * A ^ 3 + 2 * A ^ 4 with hu
  set g := u + 2 * B + 8 * V + 12 * B ^ 2 with hg
  set F := A + 7 * A ^ 2 + 4 * A ^ 3 + 6 * A ^ 4 + 2 * B + 4 * B ^ 2 with hF
  have h4 : ∃ Z, Dd A B V R ^ 4 = 1 + 8 * g + 128 * Z := by
    refine ⟨(1 + 8 * u) * (2 * R + 6 * B * (V + 4 * R) + 12 * (V + 4 * R) ^ 2 +
      2 * (B + 4 * (V + 4 * R)) ^ 3 + 2 * (B + 4 * (V + 4 * R)) ^ 4) +
      u * (B + 4 * V + 6 * B ^ 2), ?_⟩
    rw [Dd, hg, hu]; ring
  obtain ⟨Z, hZ⟩ := h4
  have h8 : ∃ Z, (Dd A B V R ^ 4) ^ 2 = 1 + 16 * F + 128 * Z := by
    rw [hZ]
    refine ⟨2 * Z + 16 * g * Z + 128 * Z ^ 2 + V + B ^ 2 + A ^ 3 +
      2 * (A + A ^ 2) * (A ^ 2 + 2 * A ^ 3 + A ^ 4 + B + 4 * V + 6 * B ^ 2) +
      2 * (A ^ 2 + 2 * A ^ 3 + A ^ 4 + B + 4 * V + 6 * B ^ 2) ^ 2, ?_⟩
    rw [hg, hu, hF]; ring
  obtain ⟨Z', hZ'⟩ := h8
  have ht : ∃ Y, ((Dd A B V R ^ 4) ^ 2) ^ t = 1 + 16 * t * F + 128 * Y := by
    induction t with
    | zero => exact ⟨0, by simp⟩
    | succ t ih =>
      obtain ⟨Y, hY⟩ := ih
      rw [pow_succ, hY, hZ']
      refine ⟨Z' + Y + 2 * t * F ^ 2 + 16 * t * F * Z' + 16 * F * Y + 128 * Y * Z', ?_⟩
      push_cast; ring
  obtain ⟨Y, hY⟩ := ht
  have e : 4 + 8 * t = 4 + 4 * 2 * t := by ring
  rw [e, pow_add, pow_mul, pow_mul, hY, hZ]
  refine ⟨Z + Y + t * g * F + 8 * g * Y + 16 * t * Z * F + 128 * Z * Y, ?_⟩
  rw [hg, hu]; ring

/-! ### coefficients of powers of the theta series -/

def Sup (r : ℕ) (f : ℤ⟦X⟧) : Prop := ∀ n, n % 4 ≠ r % 4 → coeff n f = 0

lemma Sup.mul {r s : ℕ} {f g : ℤ⟦X⟧} (hf : Sup r f) (hg : Sup s g) : Sup (r + s) (f * g) := by
  intro n hn
  rw [coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  have := mem_antidiagonal.1 hp
  by_cases h : p.1 % 4 = r % 4
  · rw [hg p.2 (by omega), mul_zero]
  · rw [hf p.1 h, zero_mul]

noncomputable def O : ℤ⟦X⟧ := PowerSeries.mk fun n => if n % 2 = 1 ∧ IsSquare n then 1 else 0
noncomputable def T4 : ℤ⟦X⟧ := expand 4 (by norm_num) T

lemma sq_mod {n : ℕ} (h : IsSquare n) : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 4 := by
  obtain ⟨r, rfl⟩ := h
  have := Nat.mod_lt r (show 0 < 8 by norm_num)
  rw [Nat.mul_mod]; interval_cases r % 8 <;> simp

lemma sq_four {m : ℕ} : IsSquare (4 * m) ↔ IsSquare m := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨s, rfl⟩ : ∃ s, r = 2 * s := by
      rcases Nat.even_or_odd' r with ⟨s, h | rfl⟩
      · exact ⟨s, h⟩
      · exfalso
        have : 4 * m = 4 * (s * s + s) + 1 := by rw [hr]; ring
        omega
    exact ⟨s, by nlinarith⟩
  · rintro ⟨r, rfl⟩; exact ⟨2 * r, by ring⟩

lemma T_split : T = T4 + O := by
  ext n
  rw [map_add, T4, coeff_expand]
  simp only [T, O, coeff_mk]
  by_cases h : 4 ∣ n
  · obtain ⟨m, rfl⟩ := h
    have : ¬ (4 * m % 2 = 1) := by omega
    simp [sq_four, this]
  · rw [ite_eq_right h, zero_add]
    by_cases h2 : IsSquare n
    · have := sq_mod h2
      rw [ite_eq_left ⟨by omega, h2⟩, ite_eq_left ⟨by omega, h2⟩]
    · simp [h2]

lemma sup_T4 : Sup 0 T4 := by
  intro n hn
  rw [T4, coeff_expand, ite_eq_right (by omega)]

lemma sup_O : Sup 1 O := by
  intro n hn
  rw [O, coeff_mk, ite_eq_right]
  rintro ⟨h1, h2⟩
  have := sq_mod h2
  omega

lemma T4_pow (m N : ℕ) : coeff (4 * N) (T4 ^ m) = coeff N (T ^ m) := by
  rw [T4, ← map_pow, coeff_expand_mul]

lemma tau2 (N : ℕ) : coeff (4 * N) (T ^ 2) = coeff N (T ^ 2) := by
  have e : T ^ 2 = T4 ^ 2 + (T4 * O + T4 * O + O * O) := by rw [T_split]; ring
  rw [e, map_add, T4_pow, map_add, map_add, (sup_T4.mul sup_O) _ (by omega),
    (sup_O.mul sup_O) _ (by omega)]
  rw [← e]; simp

lemma tau3 (N : ℕ) : coeff (4 * N) (T ^ 3) = coeff N (T ^ 3) := by
  have e : T ^ 3 = T4 ^ 3 + (T4 * T4 * O + T4 * T4 * O + T4 * T4 * O +
    T4 * O * O + T4 * O * O + T4 * O * O + O * O * O) := by rw [T_split]; ring
  have h := congrArg (coeff (4 * N)) e
  rw [h, map_add, T4_pow]
  simp only [map_add]
  rw [((sup_T4.mul sup_T4).mul sup_O) _ (by omega), ((sup_T4.mul sup_O).mul sup_O) _ (by omega),
    ((sup_O.mul sup_O).mul sup_O) _ (by omega)]
  simp

lemma tau4 (N : ℕ) : coeff (4 * N) (T ^ 4) = coeff N (T ^ 4) + coeff (4 * N) (O ^ 4) := by
  have s1 := (sup_T4.mul sup_T4).mul (sup_T4.mul sup_O)
  have s2 := (sup_T4.mul sup_T4).mul (sup_O.mul sup_O)
  have s3 := (sup_T4.mul sup_O).mul (sup_O.mul sup_O)
  have e : T ^ 4 = T4 ^ 4 + O ^ 4 + ((4:ℤ) • (T4 * T4 * (T4 * O)) + (6:ℤ) • (T4 * T4 * (O * O)) +
    (4:ℤ) • (T4 * O * (O * O))) := by rw [T_split]; simp only [zsmul_eq_mul]; push_cast; ring
  have h := congrArg (coeff (4 * N)) e
  rw [h, map_add, map_add, T4_pow]
  simp only [map_add, map_zsmul]
  rw [s1 _ (by omega), s2 _ (by omega), s3 _ (by omega)]
  simp

lemma sq_odd_coeff (f : ℤ⟦X⟧) {N : ℕ} (hN : N % 2 = 1) : (2 : ℤ) ∣ coeff N (f ^ 2) := by
  suffices h : ((coeff N (f ^ 2) : ℤ) : ZMod 2) = 0 by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h
  rw [pow_two, coeff_mul, Int.cast_sum]
  refine sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ _
    push_cast
    rw [mul_comm ((coeff b f : ℤ) : ZMod 2), ← two_mul]
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  · rintro ⟨a, b⟩ h _ hh
    have := mem_antidiagonal.1 h
    simp only [Prod.mk.injEq] at hh this
    omega
  · rintro ⟨a, b⟩ h
    have := mem_antidiagonal.1 h
    simp only at this
    exact mem_antidiagonal.2 (by simp; omega)
  · rintro ⟨a, b⟩ _; rfl

lemma A_pow (m n : ℕ) : coeff n (A ^ m) = (-1) ^ n * coeff n (T ^ m) := by
  rw [A, ← map_pow, coeff_rescale]

lemma A_coeff (n : ℕ) : coeff n A = if n ≠ 0 ∧ IsSquare n then (-1) ^ n else 0 := by
  rw [A, coeff_rescale, T, coeff_mk]; split_ifs <;> simp

/-- `A` is the signed sum of `X^(b²)`, up to high order -/
lemma A_trunc (n : ℕ) : X ^ (n + 1) ∣ (∑ b ∈ Icc 1 n, (-1) ^ b * X ^ (b ^ 2)) - A := by
  rw [X_pow_dvd_iff]
  intro m hm
  have h1 : ∀ b, coeff m ((-1 : ℤ⟦X⟧) ^ b * X ^ (b ^ 2)) = if m = b ^ 2 then (-1) ^ b else 0 := by
    intro b
    have : (-1 : ℤ⟦X⟧) ^ b = C ((-1) ^ b) := by simp
    rw [this, coeff_C_mul, coeff_X_pow]; split_ifs <;> simp
  rw [map_sub, map_sum, sum_congr rfl fun b _ => h1 b, A_coeff]
  split_ifs with h
  · obtain ⟨h0, r, rfl⟩ := h
    have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at h0)
    rw [sum_eq_single r]
    · rw [ite_eq_left (by ring), pow_mul, sub_eq_zero]
      rcases Nat.even_or_odd r with h | h <;> simp [h.neg_one_pow]
    · intro b _ hb
      rw [ite_eq_right]
      intro h; exact hb (Nat.pow_left_injective (n := 2) (by norm_num) (by simp only; rw [← h]; ring))
    · intro h; exact absurd (mem_Icc.2 ⟨hr, by nlinarith⟩) h
  · rw [sub_zero]
    refine sum_eq_zero fun b hb => ite_eq_right ?_
    rintro rfl
    exact h ⟨by have := (mem_Icc.1 hb).1; positivity, b, by ring⟩

lemma AB_coeff (n : ℕ) : coeff n (A * Bs) = ∑ b ∈ Icc 1 n, (-1) ^ b * (#(n - b ^ 2).divisors : ℤ) := by
  have h := (A_trunc n).mul_right Bs
  rw [sub_mul, X_pow_dvd_iff] at h
  have h := h n (by omega)
  rw [map_sub, sub_eq_zero] at h
  rw [← h, sum_mul, map_sum]
  refine sum_congr rfl fun b _ => ?_
  have : (-1 : ℤ⟦X⟧) ^ b = C ((-1) ^ b) := by simp
  rw [this, mul_assoc, coeff_C_mul, coeff_X_pow_mul', Bs, coeff_mk]
  split_ifs with h
  · rfl
  · rw [Nat.sub_eq_zero_of_le (by omega)]; simp

end PartB

section PartC
open Finset

lemma card_fix {α : Type*} [DecidableEq α] (s : Finset α) (g : α → α) (hg : ∀ x ∈ s, g x ∈ s)
    (hi : ∀ x ∈ s, g (g x) = x) : (#s : ZMod 2) = #{x ∈ s | g x = x} := by
  have h : ∑ x ∈ s with ¬ g x = x, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun x _ => g x) ?_ ?_ ?_ ?_
    · intros; decide
    · intro x hx _; exact (mem_filter.1 hx).2
    · intro x hx
      have := mem_filter.1 hx
      refine mem_filter.2 ⟨hg _ this.1, fun h => this.2 ?_⟩
      rw [hi _ this.1] at h; exact h.symm
    · intro x hx; exact hi _ (mem_filter.1 hx).1
  rw [← card_filter_add_card_filter_not (fun x => g x = x)]
  push_cast
  simpa using h

/-- divisors below the square root -/
def dl (m : ℕ) : ℕ := #{x ∈ m.divisors | x * x < m}

lemma card_divisors_eq {m : ℕ} (hm : ¬ IsSquare m) : #m.divisors = 2 * dl m := by
  have h0 : m ≠ 0 := by rintro rfl; exact hm ⟨0, rfl⟩
  rw [← card_filter_add_card_filter_not (fun x => x * x < m), two_mul, dl]
  congr 1
  refine card_nbij' (fun x => m / x) (fun x => m / x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq, not_lt] at hx ⊢
    obtain ⟨⟨⟨c, rfl⟩, -⟩, h⟩ := hx
    have hx0 : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at h0)
    rw [Nat.mul_div_cancel_left _ hx0]
    refine ⟨⟨Dvd.intro_left _ rfl, h0⟩, ?_⟩
    have h1 : c ≤ x := le_of_mul_le_mul_left h hx0
    have h2 : c ≠ x := by rintro rfl; exact hm ⟨c, rfl⟩
    have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at h0)
    exact Nat.mul_lt_mul_of_pos_right (by omega) hc
  · intro x hx
    simp only [coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq, not_lt] at hx ⊢
    obtain ⟨⟨⟨c, rfl⟩, -⟩, h⟩ := hx
    have hx0 : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at h0)
    rw [Nat.mul_div_cancel_left _ hx0]
    refine ⟨⟨Dvd.intro_left _ rfl, h0⟩, ?_⟩
    have h1 : x < c := lt_of_mul_lt_mul_left h hx0.le
    exact Nat.mul_le_mul_right _ h1.le
  · intro x hx
    simp only [coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq] at hx
    exact Nat.div_div_self hx.1.1 h0
  · intro x hx
    simp only [coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq] at hx
    exact Nat.div_div_self hx.1.1 h0

/-- representations `x² + e y² = m` -/
def rep (e m : ℕ) : ℕ := #{p ∈ Icc 1 m ×ˢ Icc 1 m | p.1 ^ 2 + e * p.2 ^ 2 = m}

def tri (e : ℤ) (m : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  {t ∈ Icc (1:ℤ) m ×ˢ Icc (1:ℤ) m ×ˢ Icc (1:ℤ) m | t.1 ^ 2 + e * (t.2.1 * t.2.2) = m}

lemma mem_tri {e : ℤ} (he : 1 ≤ e) {m : ℕ} {x y z : ℤ} :
    (x, y, z) ∈ tri e m ↔ 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ x ^ 2 + e * (y * z) = m := by
  simp only [tri, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨a, _⟩, ⟨b, _⟩, c, _⟩, h⟩; exact ⟨a, b, c, h⟩
  · rintro ⟨a, b, c, h⟩
    have h1 : 1 ≤ y * z := by nlinarith
    have h2 : y * z ≤ e * (y * z) := by nlinarith
    exact ⟨⟨⟨a, by nlinarith⟩, ⟨b, by nlinarith⟩, c, by nlinarith⟩, h⟩

lemma tri_swap (e m : ℕ) (he : 1 ≤ e) : (#(tri e m) : ZMod 2) = rep e m := by
  have he' : (1:ℤ) ≤ e := by exact_mod_cast he
  rw [card_fix (tri e m) (fun t => (t.1, t.2.2, t.2.1))]
  · congr 1
    symm
    refine card_nbij (fun p => ((p.1:ℤ), (p.2:ℤ), (p.2:ℤ))) ?_ ?_ ?_
    · rintro ⟨x, y⟩ h
      simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at h ⊢
      refine ⟨(mem_tri he').2 ⟨by exact_mod_cast h.1.1.1, by exact_mod_cast h.1.2.1,
        by exact_mod_cast h.1.2.1, ?_⟩, trivial⟩
      rw [← h.2]; push_cast; ring
    · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
      simp only [Prod.mk.injEq, Nat.cast_inj] at h
      simp [h.1, h.2.1]
    · rintro ⟨x, y, z⟩ h
      simp only [coe_filter, Set.mem_ofPred_eq, Prod.mk.injEq, true_and] at h
      obtain ⟨h, rfl, -⟩ := h
      obtain ⟨hx, hy, -, h⟩ := (mem_tri he').1 h
      lift x to ℕ using by omega
      lift z to ℕ using by omega
      have h' : x ^ 2 + e * z ^ 2 = m := by
        have : ((x ^ 2 + e * z ^ 2 : ℕ) : ℤ) = m := by rw [← h]; push_cast; ring
        exact_mod_cast this
      have hx' : 1 ≤ x := by exact_mod_cast hx
      have hz' : 1 ≤ z := by exact_mod_cast hy
      refine ⟨(x, z), ?_, rfl⟩
      simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq]
      exact ⟨⟨⟨hx', by nlinarith⟩, hz', by nlinarith⟩, h'⟩
  · rintro ⟨x, y, z⟩ h
    obtain ⟨a, b, c, h⟩ := (mem_tri he').1 h
    exact (mem_tri he').2 ⟨a, c, b, by rw [← h]; ring⟩
  · rintro ⟨x, y, z⟩ _; rfl

/-- fixed points `x = y` are divisors below the square root -/
lemma tri_diag (e m : ℕ) (he : 1 ≤ e) (hd : ∀ x c, x * c = m → x < c → (e : ℤ) ∣ c - x) :
    #{t ∈ tri e m | t.1 = t.2.1} = dl m := by
  have he' : (1:ℤ) ≤ e := by exact_mod_cast he
  refine card_nbij (fun t => t.1.toNat) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ h
    simp only [coe_filter, Set.mem_ofPred_eq] at h
    obtain ⟨h, rfl⟩ := h
    obtain ⟨hx, -, hz, h⟩ := (mem_tri he').1 h
    lift x to ℕ using by omega
    lift z to ℕ using by omega
    have h' : x * (x + e * z) = m := by
      have : ((x * (x + e * z) : ℕ) : ℤ) = m := by rw [← h]; push_cast; ring
      exact_mod_cast this
    have hx' : 1 ≤ x := by exact_mod_cast hx
    have hz' : 1 ≤ z := by exact_mod_cast hz
    simp only [Int.toNat_natCast, coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq]
    have : 1 ≤ e * z := Nat.mul_pos he hz'
    exact ⟨⟨⟨_, h'.symm⟩, by nlinarith⟩, by nlinarith⟩
  · rintro ⟨x, y, z⟩ h ⟨x', y', z'⟩ h' hh
    simp only [coe_filter, Set.mem_ofPred_eq] at h h' hh
    obtain ⟨h, rfl⟩ := h
    obtain ⟨h', rfl⟩ := h'
    obtain ⟨hx, -, hz, h⟩ := (mem_tri he').1 h
    obtain ⟨hx', -, hz', h'⟩ := (mem_tri he').1 h'
    have : x = x' := by omega
    subst this
    have h3 : (e * x) * (z - z') = 0 := by linear_combination h - h'
    have h4 : (e * x : ℤ) ≠ 0 := by positivity
    have := (mul_eq_zero.1 h3).resolve_left h4
    simp; omega
  · intro x h
    simp only [coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq] at h
    obtain ⟨⟨⟨c, hc⟩, h0⟩, h⟩ := h
    have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at hc; exact h0 hc)
    have hlt : x < c := by rw [hc] at h; exact lt_of_mul_lt_mul_left h hx.le
    obtain ⟨z, hz⟩ := hd x c hc.symm hlt
    have hz1 : 1 ≤ z := by
      by_contra hcon
      have : (e:ℤ) * z ≤ 0 := by nlinarith
      omega
    refine ⟨((x:ℤ), (x:ℤ), z), ?_, by simp⟩
    simp only [coe_filter, Set.mem_ofPred_eq, and_true]
    refine (mem_tri he').2 ⟨by exact_mod_cast hx, by exact_mod_cast hx, hz1, ?_⟩
    have : (m:ℤ) = x * c := by exact_mod_cast hc
    rw [this]; linear_combination (-(x:ℤ)) * hz

def jac : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun (x, y, z) =>
  if 2 * y < x then (x - 2 * y, z + 2 * x - 2 * y, y)
  else if 2 * y < 2 * x + z then (2 * y - x, y, 2 * x - 2 * y + z)
  else if 2 * y < 3 * x + 2 * z then (3 * x - 2 * y + 2 * z, 2 * x - y + 2 * z, -2 * x + 2 * y - z)
  else if y < 2 * x + 2 * z then (-3 * x + 2 * y - 2 * z, -2 * x + 2 * y - z, 2 * x - y + 2 * z)
  else (x + 2 * z, z, y - 2 * x - 2 * z)

lemma jac_eq (x y z : ℤ) : jac (x, y, z) =
  if 2 * y < x then (x - 2 * y, z + 2 * x - 2 * y, y)
  else if 2 * y < 2 * x + z then (2 * y - x, y, 2 * x - 2 * y + z)
  else if 2 * y < 3 * x + 2 * z then (3 * x - 2 * y + 2 * z, 2 * x - y + 2 * z, -2 * x + 2 * y - z)
  else if y < 2 * x + 2 * z then (-3 * x + 2 * y - 2 * z, -2 * x + 2 * y - z, 2 * x - y + 2 * z)
  else (x + 2 * z, z, y - 2 * x - 2 * z) := rfl

lemma jac_odd {m : ℕ} (hm : m % 8 = 3) {x y z : ℤ} (h : x ^ 2 + 2 * (y * z) = m) :
    x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 := by
  have hm' : (m:ℤ) % 8 = 3 := by omega
  rcases Int.even_or_odd' x with ⟨u, rfl | rfl⟩
  · have : 4 * u ^ 2 + 2 * (y * z) = m := by rw [← h]; ring
    omega
  · obtain ⟨v, hv⟩ := Int.even_mul_succ_self u
    have h1 : 8 * v + 1 + 2 * (y * z) = m := by rw [← h]; linear_combination (-4) * hv
    have h2 : Odd (y * z) := Int.odd_iff.2 (by omega)
    have := Int.odd_mul.1 h2
    exact ⟨by omega, Int.odd_iff.1 this.1, Int.odd_iff.1 this.2⟩

lemma jackson {m : ℕ} (hm : m % 8 = 3) : (rep 2 m : ZMod 2) = dl m := by
  rw [← tri_swap 2 m (by norm_num), ← tri_diag 2 m (by norm_num), card_fix (tri (2:ℕ) m) jac]
  · congr 2
    ext ⟨x, y, z⟩
    simp only [mem_filter, and_congr_right_iff]
    intro h
    obtain ⟨hx, hy, hz, h⟩ := (mem_tri (by norm_num)).1 h
    push_cast at h
    obtain ⟨ox, oy, oz⟩ := jac_odd hm h
    have hm' : (m:ℤ) % 8 = 3 := by omega
    constructor
    · intro hh
      simp only [jac] at hh
      split_ifs at hh <;> simp only [Prod.mk.injEq] at hh
      · omega
      · omega
      · exfalso
        have : y = x + z := by omega
        subst this; omega
      · exfalso
        have : y = 2 * x + z := by omega
        subst this
        obtain ⟨p, rfl⟩ : ∃ p, x = 2 * p + 1 := ⟨x / 2, by omega⟩
        obtain ⟨q, rfl⟩ : ∃ q, z = 2 * q + 1 := ⟨z / 2, by omega⟩
        obtain ⟨w, hw⟩ := Int.even_mul_succ_self p
        have : (m : ℤ) = 8 * (w + 2 * p * q + p + q + q ^ 2 + q) + 7 := by
          rw [← h]; linear_combination 4 * hw
        omega
      · omega
    · intro hh
      change x = y at hh
      subst hh
      simp only [jac]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> omega
  · rintro ⟨x, y, z⟩ h
    obtain ⟨hx, hy, hz, h⟩ := (mem_tri (by norm_num)).1 h
    push_cast at h
    obtain ⟨ox, oy, oz⟩ := jac_odd hm h
    simp only [jac]
    split_ifs <;> refine (mem_tri (by norm_num)).2 ⟨by omega, by omega, by omega, ?_⟩ <;>
      push_cast <;> rw [← h] <;> ring
  · rintro ⟨x, y, z⟩ h
    obtain ⟨hx, hy, hz, h⟩ := (mem_tri (by norm_num)).1 h
    push_cast at h
    obtain ⟨ox, oy, oz⟩ := jac_odd hm h
    rw [jac_eq x y z]
    split_ifs <;> rw [jac_eq] <;> split_ifs <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> omega
  · intro x c hc _
    have h1 : Odd (x * c) := by rw [hc, Nat.odd_iff]; omega
    have h2 := Nat.odd_mul.1 h1
    have h3 := Nat.odd_iff.1 h2.1
    have h4 := Nat.odd_iff.1 h2.2
    push_cast; omega

def zag : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun (x, y, z) =>
  if x < y - z then (x + 2 * z, z, y - x - z)
  else if x < 2 * y then (2 * y - x, y, x - y + z)
  else (x - 2 * y, x - y + z, y)

lemma zag_eq (x y z : ℤ) : zag (x, y, z) =
  if x < y - z then (x + 2 * z, z, y - x - z)
  else if x < 2 * y then (2 * y - x, y, x - y + z)
  else (x - 2 * y, x - y + z, y) := rfl

lemma zagier {m : ℕ} (hm : m % 4 = 1) (hs : ¬ IsSquare m) : (rep 4 m : ZMod 2) = dl m := by
  have hodd : ∀ {x y z : ℤ}, x ^ 2 + 4 * (y * z) = m → x % 2 = 1 := by
    intro x y z h
    rcases Int.even_or_odd' x with ⟨u, rfl | rfl⟩
    · have : 4 * u ^ 2 + 4 * (y * z) = m := by rw [← h]; ring
      omega
    · omega
  have hbd : ∀ {x y z : ℤ}, x ^ 2 + 4 * (y * z) = m → x ≠ y - z := by
    rintro x y z h rfl
    refine hs ((Int.isSquare_natCast_iff).1 ⟨y + z, ?_⟩)
    rw [← h]; ring
  rw [← tri_swap 4 m (by norm_num), ← tri_diag 4 m (by norm_num), card_fix (tri (4:ℕ) m) zag]
  · congr 2
    ext ⟨x, y, z⟩
    simp only [mem_filter, and_congr_right_iff]
    intro h
    obtain ⟨hx, hy, hz, h⟩ := (mem_tri (by norm_num)).1 h
    push_cast at h
    have ox := hodd h
    have := hbd h
    constructor
    · intro hh
      simp only [zag] at hh
      split_ifs at hh <;> simp only [Prod.mk.injEq] at hh <;> omega
    · intro hh
      change x = y at hh
      subst hh
      simp only [zag]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> omega
  · rintro ⟨x, y, z⟩ h
    obtain ⟨hx, hy, hz, h⟩ := (mem_tri (by norm_num)).1 h
    push_cast at h
    have ox := hodd h
    have := hbd h
    simp only [zag]
    split_ifs <;> refine (mem_tri (by norm_num)).2 ⟨by omega, by omega, by omega, ?_⟩ <;>
      push_cast <;> rw [← h] <;> ring
  · rintro ⟨x, y, z⟩ h
    obtain ⟨hx, hy, hz, h⟩ := (mem_tri (by norm_num)).1 h
    push_cast at h
    have ox := hodd h
    have := hbd h
    rw [zag_eq x y z]
    split_ifs <;> rw [zag_eq] <;> split_ifs <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> omega
  · intro x c hc _
    have h1 : (x * c) % 4 = 1 := by rw [hc]; exact hm
    have h2 := Nat.mod_lt x (show 0 < 4 by norm_num)
    have h3 := Nat.mod_lt c (show 0 < 4 by norm_num)
    rw [Nat.mul_mod] at h1
    push_cast
    interval_cases hx : x % 4 <;> interval_cases hc' : c % 4 <;> omega

/-- `4N = a² + x² + 2y²` with `a, x` odd has an even number of solutions -/
lemma triple_even {N : ℕ} (hN : N % 2 = 1) (hs : ¬ IsSquare N) :
    ((∑ b ∈ Icc 1 (4 * N) with b % 2 = 1, rep 2 (4 * N - b ^ 2) : ℕ) : ZMod 2) = 0 := by
  set L := 4 * N with hL
  let U : Finset (ℕ × ℕ × ℕ) := {t ∈ Icc 1 L ×ˢ Icc 1 L ×ˢ Icc 1 L |
    t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.1 ^ 2 + t.2.1 ^ 2 + 2 * t.2.2 ^ 2 = L}
  have mU : ∀ b x y, (b, x, y) ∈ U ↔ 1 ≤ b ∧ 1 ≤ x ∧ 1 ≤ y ∧ b % 2 = 1 ∧ x % 2 = 1 ∧
      b ^ 2 + x ^ 2 + 2 * y ^ 2 = L := by
    intro b x y
    simp only [U, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, _⟩, ⟨h2, _⟩, h3, _⟩, h4, h5, h6⟩; exact ⟨h1, h2, h3, h4, h5, h6⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨⟨h1, by nlinarith⟩, ⟨h2, by nlinarith⟩, h3, by nlinarith⟩, h4, h5, h6⟩
  have h1 : ∑ b ∈ Icc 1 L with b % 2 = 1, rep 2 (L - b ^ 2) = #U := by
    rw [card_eq_sum_card_fiberwise (f := fun t => t.1) (t := (Icc 1 L).filter (· % 2 = 1))]
    · refine sum_congr rfl fun b hb => ?_
      obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
      have hb3 := (mem_Icc.1 hb1).1
      refine card_nbij (fun p => (b, p.1, p.2)) ?_ ?_ ?_
      · rintro ⟨x, y⟩ h
        simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at h ⊢
        obtain ⟨⟨⟨h1, _⟩, h2, _⟩, h3⟩ := h
        have h5 : b ^ 2 + x ^ 2 + 2 * y ^ 2 = L := by
          have : 1 ≤ x ^ 2 := Nat.one_le_pow _ _ h1
          omega
        refine ⟨(mU _ _ _).2 ⟨hb3, h1, h2, hb2, ?_, h5⟩, trivial⟩
        by_contra hx
        obtain ⟨u, rfl⟩ : ∃ u, x = 2 * u := ⟨x / 2, by omega⟩
        obtain ⟨v, rfl⟩ : ∃ v, b = 2 * v + 1 := ⟨b / 2, by omega⟩
        have : 2 * (2 * v ^ 2 + 2 * v + 2 * u ^ 2 + y ^ 2) + 1 = L := by rw [← h5]; ring
        omega
      · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h; simpa using h
      · rintro ⟨b', x, y⟩ h
        simp only [coe_filter, Set.mem_ofPred_eq] at h
        obtain ⟨h, rfl⟩ := h
        obtain ⟨_, h2, h3, _, _, h6⟩ := (mU _ _ _).1 h
        refine ⟨(x, y), ?_, rfl⟩
        simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq]
        have e : L - b' ^ 2 = x ^ 2 + 2 * y ^ 2 := by omega
        rw [e]
        exact ⟨⟨⟨h2, by nlinarith⟩, h3, by nlinarith⟩, rfl⟩
    · rintro ⟨b, x, y⟩ h
      obtain ⟨h1, _, _, h4, _, h6⟩ := (mU _ _ _).1 h
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
      exact ⟨⟨h1, by nlinarith⟩, h4⟩
  rw [h1, card_fix U (fun t => (t.2.1, t.1, t.2.2))]
  · rw [card_fix _ (fun t => (t.2.2, t.2.2, t.1))]
    · have : #{x ∈ {x ∈ U | (x.2.1, x.1, x.2.2) = x} | (x.2.2, x.2.2, x.1) = x} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro ⟨b, x, y⟩ h hh
        obtain ⟨h, -⟩ := mem_filter.1 h
        obtain ⟨_, _, _, _, _, h6⟩ := (mU _ _ _).1 h
        simp only [Prod.mk.injEq] at hh
        obtain ⟨rfl, rfl, -⟩ := hh
        exact hs ⟨y, by nlinarith⟩
      rw [this]; rfl
    · rintro ⟨b, x, y⟩ h
      obtain ⟨h, hh⟩ := mem_filter.1 h
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl, -, -⟩ := hh
      obtain ⟨h1, _, h3, h4, _, h6⟩ := (mU _ _ _).1 h
      refine mem_filter.2 ⟨(mU y y x).2 ⟨h3, h3, h1, ?_, ?_, by rw [← h6]; ring⟩, rfl⟩ <;>
      · by_contra hy
        obtain ⟨u, rfl⟩ : ∃ u, y = 2 * u := ⟨y / 2, by omega⟩
        obtain ⟨v, rfl⟩ : ∃ v, x = 2 * v + 1 := ⟨x / 2, by omega⟩
        have : 8 * (v ^ 2 + v + u ^ 2) + 2 = L := by rw [← h6]; ring
        omega
    · rintro ⟨b, x, y⟩ h
      obtain ⟨h, hh⟩ := mem_filter.1 h
      have : x = b := congrArg (fun t => t.1) hh
      subst this; rfl
  · rintro ⟨b, x, y⟩ h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (mU _ _ _).1 h
    exact (mU _ _ _).2 ⟨h2, h1, h3, h5, h4, by rw [← h6]; ring⟩
  · rintro ⟨b, x, y⟩ _; rfl

end PartC

section PartD
open PowerSeries Finset
open scoped PowerSeries.WithPiTopology

/-- An overpartition: a finite multiset of positive parts, with a set of distinct part sizes whose
first occurrence is overlined. -/
@[ext] structure Overpartition where
  parts : Multiset ℕ
  pos : ∀ i ∈ parts, 0 < i
  overlined : Finset ℕ
  overlined_sub : overlined ⊆ parts.toFinset

/-- The number being partitioned. -/
def Overpartition.size (π : Overpartition) : ℕ := π.parts.sum

/-- The number `s(π)` of missing integers: positive integers below the largest part that are not
parts (`Multiset.sup` of the empty multiset is `0`, so `s(∅) = 0`). -/
def Overpartition.missing (π : Overpartition) : ℕ :=
  #{r ∈ range π.parts.sup | 0 < r ∧ r ∉ π.parts}

/-- `𝓜_k(n)`: the number of `k`-tuples of overpartitions of total size `n` with an even total number
of missing integers, minus the number of those with an odd total. -/
noncomputable def M (k n : ℕ) : ℤ :=
  (Nat.card {π : Fin k → Overpartition // ∑ i, (π i).size = n ∧ Even (∑ i, (π i).missing)} : ℤ) -
  Nat.card {π : Fin k → Overpartition // ∑ i, (π i).size = n ∧ Odd (∑ i, (π i).missing)}

noncomputable instance : DecidableEq Overpartition := Classical.decEq _

/-- overpartitions of `n` as a finset -/
noncomputable def OP (n : ℕ) : Finset Overpartition :=
  (univ : Finset (Σ p : n.Partition, {s // s ∈ p.parts.toFinset.powerset})).image
    fun x => ⟨x.1.parts, fun _ h => x.1.parts_pos h, x.2.1, mem_powerset.1 x.2.2⟩

lemma mem_OP {n : ℕ} {π : Overpartition} : π ∈ OP n ↔ π.size = n := by
  constructor
  · intro h
    obtain ⟨x, -, rfl⟩ := mem_image.1 h
    exact x.1.parts_sum
  · intro h
    exact mem_image.2 ⟨⟨⟨π.parts, fun {i} h => π.pos i h, h⟩, ⟨π.overlined, mem_powerset.2 π.overlined_sub⟩⟩,
      mem_univ _, rfl⟩

/-- signed count for one overpartition -/
noncomputable def F : ℤ⟦X⟧ := PowerSeries.mk fun n => ∑ π ∈ OP n, (-1) ^ π.missing

lemma M_eq (k n : ℕ) : M k n = coeff n (F ^ k) := by
  let U : Finset (Fin k → Overpartition) :=
    (piAntidiag univ n).biUnion fun l => Fintype.piFinset fun i => OP (l i)
  have mU : ∀ π, π ∈ U ↔ ∑ i, (π i).size = n := by
    intro π
    simp only [U, mem_biUnion, Fintype.mem_piFinset, mem_OP, mem_piAntidiag]
    constructor
    · rintro ⟨l, ⟨h, -⟩, h2⟩; rw [← h]; exact sum_congr rfl fun i _ => h2 i
    · intro h; exact ⟨fun i => (π i).size, ⟨h, by simp⟩, fun i => rfl⟩
  have c1 : M k n = ∑ π ∈ U, (-1) ^ (∑ i, (π i).missing) := by
    rw [← sum_filter_add_sum_filter_not U (fun π => Even (∑ i, (π i).missing))]
    rw [sum_congr rfl (g := fun _ => (1:ℤ)) (fun π h => (mem_filter.1 h).2.neg_one_pow),
      sum_congr rfl (s₁ := U.filter fun π => ¬ Even (∑ i, (π i).missing)) (g := fun _ => (-1:ℤ))
        (fun π h => (Nat.not_even_iff_odd.1 (mem_filter.1 h).2).neg_one_pow)]
    rw [M, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg_one, ← sub_eq_add_neg]
    congr 2
    · exact Nat.subtype_card _ (by simp [mU])
    · exact Nat.subtype_card _ (by simp [mU])
  rw [c1, sum_biUnion]
  · have h : F ^ k = ∏ _i : Fin k, F := by simp
    rw [h, coeff_prod]
    symm
    refine sum_bij' (fun l _ => (l : Fin k → ℕ)) (fun l _ => Finsupp.equivFunOnFinite.symm l)
      ?_ ?_ ?_ ?_ ?_
    · intro l hl
      rw [mem_finsuppAntidiag] at hl
      exact mem_piAntidiag.2 ⟨hl.1, by simp⟩
    · intro l hl
      rw [mem_piAntidiag] at hl
      exact mem_finsuppAntidiag.2 ⟨hl.1, by simp⟩
    · intro l _; ext; simp
    · intro l _; ext; simp
    · intro l _
      simp only [F, coeff_mk]
      rw [prod_univ_sum]
      exact sum_congr rfl fun π _ => prod_pow_eq_pow_sum _ _ _
  · intro l _ l' _ hne
    rw [Function.onFun, disjoint_left]
    intro π h h'
    rw [Fintype.mem_piFinset] at h h'
    exact hne (funext fun i => (mem_OP.1 (h i)).symm.trans (mem_OP.1 (h' i)))

lemma sign_eq (π : Overpartition) :
    (-1 : ℤ) ^ π.missing = (-1) ^ π.parts.sup * (-1) ^ #π.parts.toFinset := by
  have h : π.missing + #π.parts.toFinset = π.parts.sup := by
    have h1 : π.parts.toFinset = {r ∈ Icc 1 π.parts.sup | r ∈ π.parts} := by
      ext r
      simp only [Multiset.mem_toFinset, mem_filter, mem_Icc]
      exact ⟨fun h => ⟨⟨π.pos r h, Multiset.le_sup h⟩, h⟩, fun h => h.2⟩
    have h2 : {r ∈ range π.parts.sup | 0 < r ∧ r ∉ π.parts} =
        {r ∈ Icc 1 π.parts.sup | ¬ r ∈ π.parts} := by
      ext r
      simp only [mem_filter, mem_range, mem_Icc]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, h1.le⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨lt_of_le_of_ne h2 ?_, h1, h3⟩
        rintro h4
        have hne : π.parts ≠ 0 := by rintro h0; rw [h0] at h4; simp at h4; omega
        exact h3 (h4 ▸ sup_mem' _ hne)
    rw [Overpartition.missing, h2, h1, add_comm, card_filter_add_card_filter_not]
    simp
  have e : ((-1:ℤ) ^ #π.parts.toFinset) * (-1) ^ #π.parts.toFinset = 1 := by
    rw [← mul_pow]; simp
  rw [← h, pow_add, mul_assoc, e, mul_one]
where
  sup_mem' (s : Multiset ℕ) (h : s ≠ 0) : s.sup ∈ s := by
    induction s using Multiset.induction_on with
    | empty => exact absurd rfl h
    | cons a s ih =>
      rw [Multiset.sup_cons]
      by_cases hs : s = 0
      · subst hs; simp
      · rcases le_total a s.sup with h1 | h1
        · rw [sup_eq_right.2 h1]; exact Multiset.mem_cons_of_mem (ih hs)
        · rw [sup_eq_left.2 h1]; exact Multiset.mem_cons_self _ _

lemma F_coeff (n : ℕ) : coeff n F =
    ∑ p : n.Partition, (-1) ^ p.parts.sup * (-2) ^ #p.parts.toFinset := by
  rw [F, coeff_mk, OP, sum_image, ← univ_sigma_univ, sum_sigma]
  · refine sum_congr rfl fun p _ => ?_
    rw [sum_congr rfl fun s _ => sign_eq _]
    simp only [sum_const, card_univ, Fintype.card_coe, card_powerset, nsmul_eq_mul]
    rw [show (-2:ℤ) = 2 * -1 by norm_num, mul_pow]
    push_cast; ring
  · rintro ⟨p, s, hs⟩ _ ⟨q, t, ht⟩ _ h
    simp only [Overpartition.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have : p = q := Nat.Partition.ext h1
    subst this; rfl


/-- partitions with parts at most `m`, weight `(-2)^(number of part sizes)` -/
noncomputable def K (m : ℕ) : ℤ⟦X⟧ := Nat.Partition.genFun fun i _ => if i ≤ m then -2 else 0

lemma K_eq (m : ℕ) : K m = ∏ i ∈ range m, (1 - 2 * lam (i + 1)) := by
  have key : ∀ i, (1 : ℤ⟦X⟧) + ∑' j, (if i + 1 ≤ m then (-2:ℤ) else 0) • X ^ ((i + 1) * (j + 1)) =
      if i < m then 1 - 2 * lam (i + 1) else 1 := by
    intro i
    split_ifs with h1 h2 h2
    · rw [sub_eq_add_neg]
      congr 1
      refine HasSum.tsum_eq ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).2 fun n => ?_)
      have e2 : -(2 * lam (i + 1)) = (-2:ℤ) • lam (i + 1) := by simp
      rw [e2]
      simp only [map_zsmul, lam, coeff_mk, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs with h
      · obtain ⟨h0, c, rfl⟩ := h
        have hc : c ≠ 0 := by rintro rfl; simp at h0
        convert hasSum_single (c - 1) _ using 1
        · rw [if_pos (by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hc)])]
        · intro b hb
          rw [if_neg]
          intro hh
          have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) hh
          omega
      · convert hasSum_zero using 1
        ext b
        rw [if_neg]
        rintro rfl
        exact h ⟨by positivity, Dvd.intro _ rfl⟩
    · omega
    · omega
    · simp
  rw [K]
  refine (Nat.Partition.hasProd_genFun _).unique ?_
  have h := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional ℕ) (s := range m)
    (f := fun i : ℕ => if i < m then 1 - 2 * lam (i + 1) else (1:ℤ⟦X⟧))
    (fun i hi => if_neg (by simpa using hi))
  rw [prod_congr rfl fun i hi => if_pos (mem_range.1 hi)] at h
  convert h using 1
  funext i
  exact key i

lemma K_coeff (m n : ℕ) : coeff n (K m) =
    ∑ p : n.Partition, if p.parts.sup ≤ m then (-2) ^ #p.parts.toFinset else 0 := by
  rw [K, Nat.Partition.coeff_genFun]
  refine sum_congr rfl fun p _ => ?_
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  split_ifs with h
  · rw [prod_congr rfl (g := fun _ => (-2:ℤ)), prod_const]
    intro i hi
    exact ite_eq_left ((Multiset.le_sup (Multiset.mem_toFinset.1 hi)).trans h)
  · obtain ⟨i, hi, h2⟩ : ∃ i ∈ p.parts, ¬ i ≤ m := by
      by_contra hc
      push Not at hc
      exact h (Multiset.sup_le.2 hc)
    exact prod_eq_zero (Multiset.mem_toFinset.2 hi) (ite_eq_right h2)

/-- the generating function by largest part -/
lemma F_series (n : ℕ) : coeff n F = coeff n
    (K 0 + ∑ m ∈ range n, (-1) ^ (m + 1) * (K (m + 1) - K m)) := by
  have hc : ∀ m, coeff n ((-1 : ℤ⟦X⟧) ^ (m + 1) * (K (m + 1) - K m)) =
      (-1) ^ (m + 1) * (coeff n (K (m + 1)) - coeff n (K m)) := by
    intro m
    have : (-1 : ℤ⟦X⟧) ^ (m + 1) = C ((-1) ^ (m + 1)) := by simp
    rw [this, coeff_C_mul, map_sub]
  rw [F_coeff, map_add, map_sum, sum_congr rfl fun m _ => hc m]
  simp only [K_coeff, ← sum_sub_distrib, mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have hs : p.parts.sup ≤ n := by
    refine Multiset.sup_le.2 fun i hi => ?_
    have := Multiset.le_sum_of_mem hi
    rwa [p.parts_sum] at this
  generalize p.parts.sup = s at hs ⊢
  generalize ((-2:ℤ) ^ #p.parts.toFinset) = w
  rcases Nat.eq_zero_or_pos s with rfl | h
  · simp
  · rw [ite_eq_right (by omega), zero_add, sum_eq_single (s - 1)]
    · rw [Nat.sub_add_cancel h, ite_eq_left le_rfl, ite_eq_right (by omega), sub_zero]
    · intro b _ hb
      by_cases h1 : s ≤ b
      · rw [ite_eq_left (by omega), ite_eq_left h1]; ring
      · rw [ite_eq_right (by omega), ite_eq_right h1]; ring
    · intro h2; exact absurd (mem_range.2 (by omega)) h2

end PartD


section PartE
open PowerSeries Finset

lemma K_succ (m : ℕ) : K (m + 1) = K m * (1 - 2 * lam (m + 1)) := by
  rw [K_eq, K_eq, prod_range_succ]

lemma a_K (m : ℕ) : a (m + 1) = -2 * K m * (1 + lam (m + 1)) := by
  induction m with
  | zero => simp [a, K_eq]; ring
  | succ m ih =>
    rw [a, prod_range_succ, ← a, ih, K_succ]
    linear_combination (-2 * K m * (1 + lam (m + 2))) * (3 * lam_spec (show 0 < m + 1 by omega))

lemma K_diff (m : ℕ) : K (m + 1) - K m = X ^ (m + 1) * a (m + 1) := by
  rw [a_K, K_succ]
  linear_combination (-2 * K m) * lam_spec (show 0 < m + 1 by omega)

lemma G_K (n : ℕ) : G n 0 = K 0 + ∑ m ∈ range n, (-1) ^ (m + 1) * (K (m + 1) - K m) := by
  induction n with
  | zero => simp [G, a, K_eq]
  | succ n ih =>
    rw [G, sum_range_succ, ← G, ih, sum_range_succ, K_diff]; ring

lemma coeff_eq_of_dvd {n : ℕ} {f g : ℤ⟦X⟧} (h : X ^ (n + 1) ∣ f - g) {m : ℕ} (hm : m ≤ n) :
    coeff m f = coeff m g := by
  rw [X_pow_dvd_iff] at h
  have := h m (by omega)
  rwa [map_sub, sub_eq_zero] at this

lemma F_G (n : ℕ) : X ^ (n + 1) ∣ F - G n 0 := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, sub_eq_zero, F_series, G_K, ← sum_range_add_sum_Ico _ (show m ≤ n by omega),
    ← add_assoc, map_add _ _ (∑ j ∈ Ico m n, _)]
  have h : X ^ (m + 1) ∣ ∑ j ∈ Ico m n, ((-1 : ℤ⟦X⟧) ^ (j + 1) * (K (j + 1) - K j)) := by
    refine dvd_sum fun j hj => ?_
    rw [K_diff]
    exact Dvd.dvd.mul_left ((pow_dvd_pow _ (by have := (mem_Ico.1 hj).1; omega)).mul_right _) _
  rw [X_pow_dvd_iff] at h
  rw [h m (by omega), add_zero]

noncomputable def Bt (n : ℕ) : ℤ⟦X⟧ := ∑ i ∈ range n, lam (i + 1)
noncomputable def St (n : ℕ) : ℤ⟦X⟧ := ∑ i ∈ range n, lam (i + 1) ^ 2

lemma Q_shape (n : ℕ) : ∃ V R : ℤ⟦X⟧, Q n = 1 + 4 * Bt n + 16 * V + 64 * R ∧
    2 * V = Bt n ^ 2 - St n := by
  induction n with
  | zero => exact ⟨0, 0, by simp [Q, Bt], by simp [Bt, St]⟩
  | succ n ih =>
    obtain ⟨V, R, h1, h2⟩ := ih
    refine ⟨V + Bt n * lam (n + 1), R + V * lam (n + 1) + 4 * R * lam (n + 1), ?_, ?_⟩
    · simp only [Q, Bt, prod_range_succ, sum_range_succ] at h1 ⊢
      rw [h1]; ring
    · simp only [Bt, St, sum_range_succ] at h2 ⊢
      linear_combination h2

lemma sum_range_dvd {n m : ℕ} (hm : m ≤ n) (hm0 : m ≠ 0) (g : ℕ → ℤ) :
    ∑ i ∈ range n, (if i + 1 ∣ m then g (i + 1) else 0) = ∑ d ∈ m.divisors, g d := by
  have e := (Finset.sum_Ico_eq_sum_range (fun j => if j ∣ m then g j else 0) 1 (n + 1)).symm
  simp only [Nat.add_sub_cancel, add_comm 1] at e
  rw [e, ← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_Ico, Nat.mem_divisors]
  constructor
  · rintro ⟨_, h⟩; exact ⟨h, hm0⟩
  · rintro ⟨h, _⟩
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
    have := Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hm0)
    exact ⟨⟨by omega, by omega⟩, h⟩

lemma lam_coeff (j m : ℕ) : coeff m (lam j) = if m ≠ 0 ∧ j ∣ m then 1 else 0 := by
  rw [lam, coeff_mk]

lemma Bt_coeff {n m : ℕ} (hm : m ≤ n) : coeff m (Bt n) = coeff m Bs := by
  rw [Bt, map_sum, Bs, coeff_mk]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp [lam_coeff]
  simp only [lam_coeff, hm0.ne', ne_eq, not_false_eq_true, true_and]
  rw [sum_range_dvd hm hm0.ne' (fun _ => 1), card_eq_sum_ones]
  push_cast; rfl

/-- `λ_j²` has coefficient `m/j - 1` at multiples `m` of `j`. -/
noncomputable def lam2 (j : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun m => if m ≠ 0 ∧ j ∣ m then ((m / j : ℕ) : ℤ) - 1 else 0

lemma lam2_eq {j : ℕ} (hj : 0 < j) : lam j ^ 2 = lam2 j := by
  have hne : (1 - X ^ j : ℤ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    simp [coeff_X_pow, hj.ne'] at this
  refine mul_right_cancel₀ hne ?_
  have e1 : lam j ^ 2 * (1 - X ^ j) = X ^ j * lam j := by
    rw [pow_two, mul_assoc, lam_spec hj, mul_comm]
  rw [e1]
  ext m
  rw [mul_sub, mul_one, map_sub, coeff_X_pow_mul', coeff_mul_X_pow', lam2, coeff_mk, lam_coeff]
  by_cases h1 : j ≤ m
  · rw [ite_eq_left_iff.2 (fun h => absurd h1 h), ite_eq_left_iff.2 (fun h => absurd h1 h), coeff_mk]
    obtain ⟨c, hc⟩ | h2 := (em (j ∣ m)).imp id id
    · subst hc
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with rfl | h
        · simp at h1; omega
        · exact h
      have e : j * c - j = j * (c - 1) := by rw [Nat.mul_sub, mul_one]
      rw [e, Nat.mul_div_cancel_left _ hj, Nat.mul_div_cancel_left _ hj]
      rcases Nat.eq_or_lt_of_le hc1 with rfl | hc2
      · simp
      · have p1 : j * (c - 1) ≠ 0 := Nat.mul_ne_zero hj.ne' (by omega)
        have p2 : j * c ≠ 0 := Nat.mul_ne_zero hj.ne' (by omega)
        rw [ite_eq_left_iff.2 (fun h => absurd ⟨p1, dvd_mul_right _ _⟩ h),
          ite_eq_left_iff.2 (fun h => absurd ⟨p2, dvd_mul_right _ _⟩ h),
          ite_eq_left_iff.2 (fun h => absurd ⟨p1, dvd_mul_right _ _⟩ h)]
        push_cast [Nat.cast_sub hc1]; ring
    · have h3 : ¬ j ∣ m - j := fun h => h2 ((Nat.dvd_sub_iff_left h1 (dvd_refl j)).1 h)
      simp [h2, h3]
  · rw [ite_eq_right_iff.2 (fun h => absurd h h1), ite_eq_right_iff.2 (fun h => absurd h h1), sub_zero]
    symm
    rw [ite_eq_right_iff]
    rintro ⟨h0, c, rfl⟩
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp at h0
    · exact absurd (Nat.le_mul_of_pos_right _ hc) h1

lemma St_coeff {n m : ℕ} (hm : m ≤ n) : coeff m (St n) = coeff m P2 := by
  rw [St, map_sum, P2, coeff_mk]
  simp only [fun i : ℕ => lam2_eq (Nat.succ_pos i), lam2, coeff_mk]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  simp only [hm0.ne', ne_eq, not_false_eq_true, true_and]
  rw [sum_range_dvd hm hm0.ne' (fun d => ((m / d : ℕ) : ℤ) - 1)]
  exact Nat.sum_div_divisors m (fun d => (d : ℤ) - 1)

lemma th_eq (n : ℕ) : th n = ∑ b ∈ Icc 1 n, (-1) ^ b * X ^ (b ^ 2) := by
  induction n with
  | zero => simp [th]
  | succ n ih => rw [th, sum_range_succ, ← th, ih, sum_Icc_succ_top (by omega)]

theorem F_shape (n : ℕ) : ∃ V R : ℤ⟦X⟧, X ^ (n + 1) ∣ F - Dd A Bs V R ∧
    ∀ m ≤ n, 2 * coeff m V = coeff m (Bs ^ 2) - coeff m P2 := by
  obtain ⟨V, R, h1, h2⟩ := Q_shape n
  have hB : X ^ (n + 1) ∣ Bt n - Bs := by
    rw [X_pow_dvd_iff]; intro m hm; rw [map_sub, Bt_coeff (by omega), sub_self]
  have hS : X ^ (n + 1) ∣ St n - P2 := by
    rw [X_pow_dvd_iff]; intro m hm; rw [map_sub, St_coeff (by omega), sub_self]
  have hA : X ^ (n + 1) ∣ th n - A := by rw [th_eq]; exact A_trunc n
  refine ⟨V, R, ?_, fun m hm => ?_⟩
  · have := dvd_add (dvd_add (F_G n) (G_eq n))
      (dvd_add ((hB.mul_left (4 * (1 + 2 * th n))))
        (hA.mul_left (2 * (1 + 4 * Bs + 16 * V + 64 * R))))
    convert this using 1
    rw [Dd, h1]; ring
  · have hB2 : X ^ (n + 1) ∣ Bt n ^ 2 - Bs ^ 2 := hB.trans (sub_dvd_pow_sub_pow _ _ 2)
    rw [← coeff_eq_of_dvd hB2 hm, ← coeff_eq_of_dvd hS hm, ← map_sub, ← h2]
    rw [show (2 : ℤ⟦X⟧) = C 2 from rfl, coeff_C_mul]

end PartE

section PartF
open PowerSeries Finset

/-- coefficients vanish off the residue class `r` mod 2 -/
def S2 (r : ℕ) (f : ℤ⟦X⟧) : Prop := ∀ n, n % 2 ≠ r % 2 → coeff n f = 0

lemma S2.mul {r s : ℕ} {f g : ℤ⟦X⟧} (hf : S2 r f) (hg : S2 s g) : S2 (r + s) (f * g) := by
  intro n hn
  rw [coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  have := mem_antidiagonal.1 hp
  by_cases h : p.1 % 2 = r % 2
  · rw [hg p.2 (by omega), mul_zero]
  · rw [hf p.1 h, zero_mul]

lemma S2.add {r : ℕ} {f g : ℤ⟦X⟧} (hf : S2 r f) (hg : S2 r g) : S2 r (f + g) := by
  intro n hn; rw [map_add, hf n hn, hg n hn, add_zero]

lemma S2.sub {r : ℕ} {f g : ℤ⟦X⟧} (hf : S2 r f) (hg : S2 r g) : S2 r (f - g) := by
  intro n hn; rw [map_sub, hf n hn, hg n hn, sub_zero]

lemma S2.two_mul {r : ℕ} {f : ℤ⟦X⟧} (hf : S2 r f) : S2 r (2 * f) := by
  intro n hn; rw [coeff_ofNat_mul, hf n hn, mul_zero]

lemma S2.eq_zero {f : ℤ⟦X⟧} (h0 : S2 0 f) (h1 : S2 1 f) : f = 0 := by
  ext n
  rw [map_zero]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact h1 n (by omega)
  · exact h0 n (by omega)

lemma S2_expand2 (f : ℤ⟦X⟧) : S2 0 (expand 2 two_ne_zero f) := by
  intro n hn; rw [coeff_expand, ite_eq_right (by omega)]

noncomputable def Tt (n : ℕ) : ℤ⟦X⟧ := ∑ b ∈ Icc 1 n, X ^ (b ^ 2)

lemma T_trunc (n : ℕ) : X ^ (n + 1) ∣ Tt n - T := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [Tt, map_sub, map_sum]
  simp only [coeff_X_pow]
  rw [T, coeff_mk]
  split_ifs with h
  · obtain ⟨h0, r, rfl⟩ := h
    have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at h0)
    rw [sum_eq_single r]
    · rw [ite_eq_left (by ring), sub_self]
    · intro b _ hb
      rw [ite_eq_right]
      intro h; exact hb (Nat.pow_left_injective (n := 2) (by norm_num) (by simp only; rw [← h]; ring))
    · intro h; exact absurd (mem_Icc.2 ⟨hr, by nlinarith⟩) h
  · rw [sub_zero]
    refine sum_eq_zero fun b hb => ite_eq_right ?_
    rintro rfl
    exact h ⟨by have := (mem_Icc.1 hb).1; positivity, b, by ring⟩

/-- the full theta series `Σ_{x ∈ ℤ} q^{x²}` -/
noncomputable def Φ : ℤ⟦X⟧ := 1 + 2 * T

noncomputable def Pt (n : ℕ) : ℤ⟦X⟧ := ∑ x ∈ Icc (-(n:ℤ)) n, X ^ (x.natAbs ^ 2)

lemma Pt_eq (n : ℕ) : Pt n = 1 + 2 * Tt n := by
  induction n with
  | zero => simp [Pt, Tt]
  | succ n ih =>
    have e : Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert ((n + 1 : ℕ) : ℤ) (insert (-((n + 1 : ℕ) : ℤ)) (Icc (-(n:ℤ)) n)) := by
      ext x; simp only [mem_insert, mem_Icc]; push_cast; omega
    rw [Pt, e, sum_insert (by simp only [mem_insert, mem_Icc]; push_cast; omega),
      sum_insert (by simp only [mem_Icc]; push_cast; omega), ← Pt, ih, Tt, Tt,
      sum_Icc_succ_top (by omega)]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    ring

lemma Phi_trunc (n : ℕ) : X ^ (n + 1) ∣ Pt n - Φ := by
  rw [Pt_eq, Φ]
  convert (T_trunc n).mul_left 2 using 1
  ring

lemma coeff_sq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (e : ι → ℕ) (m : ℕ) :
    coeff m ((∑ i ∈ s, (X : ℤ⟦X⟧) ^ (e i)) ^ 2) = (#{p ∈ s ×ˢ s | e p.1 + e p.2 = m} : ℤ) := by
  rw [sq, sum_mul_sum, ← sum_product', map_sum]
  simp only [← pow_add, coeff_X_pow]
  rw [sum_boole]
  congr 2
  ext p
  simp only [mem_filter]
  exact and_congr_right fun _ => eq_comm

noncomputable def box (n : ℕ) : Finset (ℤ × ℤ) := Icc (-(n:ℤ)) n ×ˢ Icc (-(n:ℤ)) n

lemma coeff_Phi_sq {n m : ℕ} (hm : m ≤ n) :
    coeff m (Φ ^ 2) = (#{p ∈ box n | p.1 ^ 2 + p.2 ^ 2 = (m : ℤ)} : ℤ) := by
  have h := (Phi_trunc n).trans (sub_dvd_pow_sub_pow _ _ 2)
  rw [← coeff_eq_of_dvd h hm, Pt, coeff_sq_sum, box]
  congr 2
  ext p
  simp only [mem_filter]
  refine and_congr_right fun _ => ?_
  rw [← Int.natAbs_sq p.1, ← Int.natAbs_sq p.2]
  norm_cast

lemma int_le_sq (u : ℤ) : u ≤ u ^ 2 ∧ -u ≤ u ^ 2 := by
  constructor <;> nlinarith [sq_nonneg (u - 1), sq_nonneg (u + 1)]

lemma r2_double (m : ℕ) :
    #{p ∈ box (2 * m) | p.1 ^ 2 + p.2 ^ 2 = ((2 * m : ℕ) : ℤ)} =
      #{p ∈ box (2 * m) | p.1 ^ 2 + p.2 ^ 2 = (m : ℤ)} := by
  symm
  refine card_nbij' (fun p => (p.1 + p.2, p.1 - p.2)) (fun p => ((p.1 + p.2) / 2, (p.1 - p.2) / 2))
    ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ h
    simp only [box, coe_filter, mem_product, mem_Icc, Set.mem_setOf_eq] at h ⊢
    have := int_le_sq u; have := int_le_sq v
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ?_⟩
    push_cast
    linear_combination 2 * h.2
  · rintro ⟨a, b⟩ h
    simp only [box, coe_filter, mem_product, mem_Icc, Set.mem_setOf_eq] at h ⊢
    have ha := int_le_sq a; have hb := int_le_sq b
    have hp : (a + b) % 2 = 0 := by
      have h2 := h.2
      push_cast at h2
      rcases Int.even_or_odd' a with ⟨u, rfl | rfl⟩ <;>
        rcases Int.even_or_odd' b with ⟨w, rfl | rfl⟩ <;> ring_nf at h2 ⊢ <;> omega
    obtain ⟨k, hk⟩ : ∃ k, a + b = 2 * k := ⟨(a + b) / 2, by omega⟩
    obtain ⟨l, hl⟩ : ∃ l, a - b = 2 * l := ⟨(a - b) / 2, by omega⟩
    have e1 : (a + b) / 2 = k := by omega
    have e2 : (a - b) / 2 = l := by omega
    rw [e1, e2]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ?_⟩
    have h2 := h.2
    push_cast at h2
    have ea : a = k + l := by omega
    have eb : b = k - l := by omega
    subst ea eb
    have h3 : 2 * (k ^ 2 + l ^ 2) = 2 * (m : ℤ) := by linear_combination h2
    omega
  · rintro ⟨u, v⟩ _
    simp only [Prod.mk.injEq]
    constructor <;> omega
  · rintro ⟨a, b⟩ h
    simp only [box, coe_filter, mem_product, mem_Icc, Set.mem_setOf_eq] at h
    have hp : (a + b) % 2 = 0 := by
      have h2 := h.2
      push_cast at h2
      rcases Int.even_or_odd' a with ⟨u, rfl | rfl⟩ <;>
        rcases Int.even_or_odd' b with ⟨w, rfl | rfl⟩ <;> ring_nf at h2 ⊢ <;> omega
    simp only [Prod.mk.injEq]
    constructor <;> omega

noncomputable def E2 : ℤ⟦X⟧ := expand 2 two_ne_zero (Φ ^ 2)
noncomputable def Wo : ℤ⟦X⟧ := Φ ^ 2 - E2

lemma S2_W : S2 1 Wo := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  rw [Wo, E2, map_sub, coeff_expand_mul, coeff_Phi_sq (le_refl _), coeff_Phi_sq (by omega : m ≤ 2 * m),
    r2_double, sub_self]

noncomputable def θ0 : ℤ⟦X⟧ := expand 4 (by norm_num) Φ
noncomputable def θ1 : ℤ⟦X⟧ := 2 * O

lemma Phi_split : Φ = θ0 + θ1 := by
  rw [θ0, θ1, Φ, map_add, map_one, map_mul, map_ofNat,
    show expand 4 (by norm_num) T = T4 from rfl]
  conv_lhs => rw [T_split]
  ring

lemma S2_θ0 : S2 0 θ0 := by
  intro n hn; rw [θ0, coeff_expand, ite_eq_right (by omega)]

lemma S2_θ1 : S2 1 θ1 := by
  intro n hn; rw [θ1, coeff_ofNat_mul, sup_O n (by omega), mul_zero]

lemma θ0_sq : θ0 ^ 2 = expand 2 two_ne_zero E2 := by
  rw [E2, θ0, ← map_pow]
  have := expand_mul 2 two_ne_zero 2 two_ne_zero (Φ ^ 2)
  exact this

lemma decomp : θ1 ^ 2 = E2 - θ0 ^ 2 ∧ Wo = 2 * θ0 * θ1 := by
  have hD : E2 - (θ0 ^ 2 + θ1 ^ 2) = 2 * θ0 * θ1 - Wo := by
    rw [Wo, Phi_split]; ring
  have h0 : S2 0 (E2 - (θ0 ^ 2 + θ1 ^ 2)) := by
    refine (S2_expand2 _).sub ((?_ : S2 0 (θ0 ^ 2)).add (?_ : S2 0 (θ1 ^ 2)))
    · rw [sq]; exact S2_θ0.mul S2_θ0
    · rw [sq]; exact S2_θ1.mul S2_θ1
  have h1 : S2 1 (2 * θ0 * θ1 - Wo) := by
    refine (?_ : S2 1 (2 * θ0 * θ1)).sub S2_W
    rw [mul_assoc]; exact (S2_θ0.mul S2_θ1).two_mul
  have h := S2.eq_zero h0 (hD ▸ h1)
  constructor
  · linear_combination -h
  · linear_combination hD - h

lemma S2_E2 : S2 0 E2 := S2_expand2 _

theorem theta_four {N : ℕ} (hN : N % 2 = 1) : coeff (4 * N) (θ1 ^ 4) = 2 * coeff N (Φ ^ 4) := by
  obtain ⟨h1, h2⟩ := decomp
  have e1 : θ1 ^ 4 = expand 2 two_ne_zero (Wo ^ 2) := by
    rw [show θ1 ^ 4 = (θ1 ^ 2) ^ 2 by ring, h1, θ0_sq, Wo, E2]
    simp only [map_pow, map_sub, map_mul]
  have e2 : Wo ^ 2 = 4 * expand 2 two_ne_zero (E2 * Φ ^ 2) - 4 * expand 2 two_ne_zero (E2 ^ 2) := by
    rw [h2, show (2 * θ0 * θ1) ^ 2 = 4 * θ0 ^ 2 * θ1 ^ 2 by ring, h1, θ0_sq, map_mul,
      map_pow (expand 2 two_ne_zero) E2 2, show expand 2 two_ne_zero (Φ ^ 2) = E2 from rfl]
    ring
  have hE : coeff N (E2 ^ 2) = 0 := by
    rw [sq]; exact (S2_E2.mul S2_E2) N (by omega)
  have hW : coeff N (Wo ^ 2) = 0 := by
    rw [sq]; exact (S2_W.mul S2_W) N (by omega)
  have hP : Φ ^ 2 = E2 + Wo := by rw [Wo]; ring
  rw [e1, show 4 * N = 2 * (2 * N) by ring, coeff_expand_mul, e2, map_sub, coeff_ofNat_mul,
    coeff_ofNat_mul, coeff_expand_mul, coeff_expand_mul, hE, show Φ ^ 4 = (Φ ^ 2) ^ 2 by ring, hP,
    show E2 * (E2 + Wo) = E2 ^ 2 + E2 * Wo by ring, show (E2 + Wo) ^ 2 = E2 ^ 2 + Wo ^ 2 + 2 * (E2 * Wo) by ring,
    map_add, map_add, map_add, hE, hW, coeff_ofNat_mul]
  ring

/-- Jacobi-type count: `o₄(4N) = t₁ + 3t₂ + 4t₃ + 2t₄` at `N` odd. -/
theorem odd_four {N : ℕ} (hN : N % 2 = 1) : coeff (4 * N) (O ^ 4) =
    coeff N T + 3 * coeff N (T ^ 2) + 4 * coeff N (T ^ 3) + 2 * coeff N (T ^ 4) := by
  have h := theta_four hN
  rw [θ1, Φ, show (2 * O) ^ 4 = 16 * O ^ 4 by ring,
    show (1 + 2 * T) ^ 4 = 1 + 8 * T + 24 * T ^ 2 + 32 * T ^ 3 + 16 * T ^ 4 by ring] at h
  simp only [map_add, coeff_ofNat_mul, coeff_one, if_neg (show N ≠ 0 by omega)] at h
  omega

end PartF

section PartG
open PowerSeries Finset

noncomputable abbrev dd (n : ℕ) : ℤ := (#n.divisors : ℤ)

lemma dd_zero : dd 0 = 0 := by simp [dd]

lemma dd_pow2 {u : ℕ} (hu : u % 2 = 1) (a : ℕ) : dd (2 ^ a * u) = (a + 1) * dd u := by
  have hc : Nat.Coprime (2 ^ a) u := (Nat.coprime_two_left.2 (Nat.odd_iff.2 hu)).pow_left a
  rw [dd, Nat.Coprime.card_divisors_mul hc, ← ArithmeticFunction.sigma_zero_apply (2 ^ a),
    ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two]
  push_cast; ring

lemma sq8 (b : ℕ) : (b % 2 = 1 → b ^ 2 % 8 = 1) ∧ (b % 2 = 0 → b ^ 2 % 8 = 0 ∨ b ^ 2 % 8 = 4) := by
  have h := sq_mod (n := b ^ 2) ⟨b, sq b⟩
  have h2 : b ^ 2 % 2 = (b % 2) ^ 2 % 2 := Nat.pow_mod b 2 2
  constructor
  · intro hb; rw [hb] at h2; omega
  · intro hb; rw [hb] at h2; omega

lemma not_sq_of_mod {m : ℕ} (h : m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7) :
    ¬ IsSquare m := fun hs => by have := sq_mod hs; omega

lemma dd_nonsq {m : ℕ} (hs : ¬ IsSquare m) : dd m = 2 * dl m := by
  rw [dd, card_divisors_eq hs]; push_cast; ring

lemma dl_zero : dl 0 = 0 := by simp [dl]
lemma rep_zero (e : ℕ) : rep e 0 = 0 := by simp [rep]

/-- the number of divisors has the parity of the number of square roots -/
lemma dd_mod2 {m L : ℕ} (hL : m ≤ L) : (#m.divisors : ZMod 2) = #{y ∈ Icc 1 L | y ^ 2 = m} := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : {y ∈ Icc 1 L | y ^ 2 = 0} = ∅ := by
      rw [filter_eq_empty_iff]; intro y hy; have := (mem_Icc.1 hy).1; positivity
    rw [this, Nat.divisors_zero]
  rw [card_fix m.divisors (fun x => m / x)]
  · congr 2
    ext x
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      have h3 := Nat.div_mul_cancel h1
      rw [h2] at h3
      have := Nat.pos_of_dvd_of_pos h1 hm
      refine ⟨⟨this, (Nat.le_of_dvd hm h1).trans hL⟩, by rw [sq, h3]⟩
    · rintro ⟨⟨h1, _⟩, h2⟩
      refine ⟨⟨⟨x, by rw [← h2, sq]⟩, hm.ne'⟩, ?_⟩
      rw [← h2, sq, Nat.mul_div_cancel _ h1]
  · intro x hx
    rw [Nat.mem_divisors] at hx ⊢
    exact ⟨Nat.div_dvd_of_dvd hx.1, hx.2⟩
  · intro x hx
    exact Nat.div_div_self (Nat.mem_divisors.1 hx).1 hm.ne'

lemma card_filter_prod {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    #{p ∈ s ×ˢ t | P p.1 p.2} = ∑ a ∈ s, #{b ∈ t | P a b} := by
  rw [card_filter, sum_product]
  simp only [card_filter]

lemma pairs_four {N : ℕ} (hN : N % 2 = 1) :
    #{p ∈ {c ∈ Icc 1 (2 * N) | c % 2 = 0} ×ˢ Icc 1 N | p.2 ^ 2 = N - p.1 ^ 2} = rep 4 N := by
  rw [rep]
  refine card_nbij' (fun p => (p.2, p.1 / 2)) (fun p => (2 * p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨c, y⟩ h
    simp only [coe_filter, mem_filter, mem_product, mem_Icc, Set.mem_setOf_eq] at h ⊢
    obtain ⟨⟨⟨⟨hc1, hc2⟩, hc⟩, hy1, hy2⟩, he⟩ := h
    have e : c ^ 2 = 4 * (c / 2) ^ 2 := by
      obtain ⟨z, rfl⟩ : ∃ z, c = 2 * z := ⟨c / 2, by omega⟩
      rw [Nat.mul_div_cancel_left _ (by norm_num)]; ring
    have : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ hy1
    have : c / 2 ≤ (c / 2) ^ 2 := by nlinarith
    refine ⟨⟨⟨hy1, hy2⟩, by omega, by omega⟩, by omega⟩
  · rintro ⟨x, z⟩ h
    simp only [coe_filter, mem_filter, mem_product, mem_Icc, Set.mem_setOf_eq] at h ⊢
    obtain ⟨⟨⟨hx1, hx2⟩, hz1, hz2⟩, he⟩ := h
    have : (2 * z) ^ 2 = 4 * z ^ 2 := by ring
    refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, hx1, hx2⟩, by omega⟩
  · rintro ⟨c, y⟩ h
    simp only [coe_filter, mem_filter, mem_product, mem_Icc, Set.mem_setOf_eq] at h
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  · rintro ⟨x, z⟩ _
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

lemma pairs_two {N : ℕ} (hN : N % 8 = 3) :
    #{p ∈ {c ∈ Icc 1 (2 * N) | c % 2 = 1} ×ˢ Icc 1 N | p.2 ^ 2 = (N - p.1 ^ 2) / 2} = rep 2 N := by
  rw [rep]
  refine card_nbij' id id ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨c, y⟩ h
    simp only [coe_filter, mem_filter, mem_product, mem_Icc, Set.mem_setOf_eq, id] at h ⊢
    obtain ⟨⟨⟨⟨hc1, hc2⟩, hc⟩, hy1, hy2⟩, he⟩ := h
    have h8 := (sq8 c).1 hc
    have : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ hy1
    have : c ≤ c ^ 2 := by nlinarith
    refine ⟨⟨⟨hc1, by omega⟩, hy1, hy2⟩, by omega⟩
  · rintro ⟨x, y⟩ h
    simp only [coe_filter, mem_filter, mem_product, mem_Icc, Set.mem_setOf_eq, id] at h ⊢
    obtain ⟨⟨⟨hx1, hx2⟩, hy1, hy2⟩, he⟩ := h
    have hx : x % 2 = 1 := by
      rcases Nat.even_or_odd' x with ⟨u, rfl | rfl⟩
      · have : (2 * u) ^ 2 = 4 * u ^ 2 := by ring
        omega
      · omega
    refine ⟨⟨⟨⟨hx1, by omega⟩, hx⟩, hy1, hy2⟩, by omega⟩

/-- the term-by-term comparison behind `δ(AB) ≡ d(N) (mod 4)` -/
noncomputable def hh (N c : ℕ) : ℤ :=
  if c % 2 = 0 then dd (N - c ^ 2) else if N % 8 = 3 then dd ((N - c ^ 2) / 2) else 0

lemma term {N c : ℕ} (hN : N % 8 = 3 ∨ N % 8 = 5) :
    ∃ w, dd (4 * (N - c ^ 2)) - (-1) ^ c * dd (N - c ^ 2) = 2 * hh N c + 4 * w := by
  rcases le_or_gt N (c ^ 2) with h | h
  · simp only [hh]
    rw [Nat.sub_eq_zero_of_le h]
    refine ⟨0, ?_⟩
    simp only [hh, mul_zero, Nat.zero_div, dd_zero]
    split_ifs <;> ring
  · rcases Nat.mod_two_eq_zero_or_one c with hc | hc
    · have h8 := (sq8 c).2 hc
      have hm : (N - c ^ 2) % 2 = 1 := by omega
      refine ⟨0, ?_⟩
      rw [show 4 * (N - c ^ 2) = 2 ^ 2 * (N - c ^ 2) by ring, dd_pow2 hm,
        Even.neg_one_pow (Nat.even_iff.2 hc), hh, if_pos hc]
      push_cast; ring
    · have h8 := (sq8 c).1 hc
      rw [Odd.neg_one_pow (Nat.odd_iff.2 hc), hh, if_neg (by omega)]
      rcases hN with hN | hN
      · obtain ⟨u, hu, e⟩ : ∃ u, u % 2 = 1 ∧ N - c ^ 2 = 2 * u := ⟨(N - c ^ 2) / 2, by omega, by omega⟩
        refine ⟨dd u, ?_⟩
        rw [if_pos hN, e, show 4 * (2 * u) = 2 ^ 3 * u by ring, Nat.mul_div_cancel_left _ (by norm_num),
          dd_pow2 hu, show 2 * u = 2 ^ 1 * u by ring, dd_pow2 hu]
        push_cast; ring
      · obtain ⟨u, hu, e⟩ : ∃ u, u % 2 = 1 ∧ N - c ^ 2 = 4 * u := ⟨(N - c ^ 2) / 4, by omega, by omega⟩
        refine ⟨2 * dd u, ?_⟩
        rw [if_neg (by omega), e, show 4 * (4 * u) = 2 ^ 4 * u by ring, dd_pow2 hu,
          show 4 * u = 2 ^ 2 * u by ring, dd_pow2 hu]
        push_cast; ring

lemma zmod2_dvd {a b : ℕ} (h : (a : ZMod 2) = b) : ∃ w : ℤ, (a : ℤ) = b + 2 * w := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  exact ⟨((a : ℤ) - b) / 2, by omega⟩

lemma sum_dd_mod2 {N : ℕ} (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ c ∈ S, f c ≤ N) :
    ((∑ c ∈ S, #(f c).divisors : ℕ) : ZMod 2) = #{p ∈ S ×ˢ Icc 1 N | p.2 ^ 2 = f p.1} := by
  rw [card_filter_prod S (Icc 1 N) (fun c y => y ^ 2 = f c)]
  push_cast
  exact sum_congr rfl fun c hc => dd_mod2 (hf c hc)

lemma hh_sum {N : ℕ} (hN : N % 8 = 3 ∨ N % 8 = 5) :
    ∃ w : ℤ, ∑ c ∈ Icc 1 (2 * N), hh N c = dl N + 2 * w := by
  have hs : ¬ IsSquare N := not_sq_of_mod (by omega)
  simp only [hh]
  rw [sum_ite]
  rcases hN with hN | hN
  · simp only [if_pos hN]
    have h1 : ∑ c ∈ Icc 1 (2 * N) with c % 2 = 0, dd (N - c ^ 2) =
        2 * ∑ c ∈ Icc 1 (2 * N) with c % 2 = 0, (dl (N - c ^ 2) : ℤ) := by
      rw [mul_sum]
      refine sum_congr rfl fun c hc => ?_
      have h8 := (sq8 c).2 (mem_filter.1 hc).2
      rcases le_or_gt N (c ^ 2) with h | h
      · rw [Nat.sub_eq_zero_of_le h, dd_zero, dl_zero]; simp
      · exact dd_nonsq (not_sq_of_mod (by omega))
    have hz : ((∑ c ∈ Icc 1 (2 * N) with ¬ c % 2 = 0, #((N - c ^ 2) / 2).divisors : ℕ) : ZMod 2) =
        (dl N : ZMod 2) := by
      rw [sum_dd_mod2 (N := N) _ _ (fun c _ => (Nat.div_le_self _ _).trans (Nat.sub_le _ _)),
        filter_congr (p := fun c => ¬ c % 2 = 0) (q := fun c => c % 2 = 1) (fun c _ => by omega),
        pairs_two hN, jackson hN]
    obtain ⟨w, hw⟩ := zmod2_dvd hz
    refine ⟨∑ c ∈ Icc 1 (2 * N) with c % 2 = 0, (dl (N - c ^ 2) : ℤ) + w, ?_⟩
    rw [h1]
    push_cast at hw
    rw [show ∑ c ∈ Icc 1 (2 * N) with ¬ c % 2 = 0, dd ((N - c ^ 2) / 2) =
      ∑ c ∈ Icc 1 (2 * N) with ¬ c % 2 = 0, ((#((N - c ^ 2) / 2).divisors : ℕ) : ℤ) from rfl, hw]
    ring
  · simp only [if_neg (show ¬ N % 8 = 3 by omega), sum_const_zero, add_zero]
    have hz : ((∑ c ∈ Icc 1 (2 * N) with c % 2 = 0, #(N - c ^ 2).divisors : ℕ) : ZMod 2) =
        (dl N : ZMod 2) := by
      rw [sum_dd_mod2 (N := N) _ _ (fun c _ => Nat.sub_le _ _), pairs_four (by omega),
        zagier (by omega) hs]
    obtain ⟨w, hw⟩ := zmod2_dvd hz
    refine ⟨w, ?_⟩
    push_cast at hw
    exact hw

theorem dAB {N : ℕ} (hN : N % 8 = 3 ∨ N % 8 = 5) :
    ∃ w : ℤ, coeff (4 * N) (A * Bs) - coeff N (A * Bs) = dd N + 4 * w := by
  have hs : ¬ IsSquare N := not_sq_of_mod (by omega)
  have hdN := dd_nonsq hs
  rw [AB_coeff, AB_coeff, ← sum_filter_add_sum_filter_not (Icc 1 (4 * N)) (fun b => b % 2 = 1)]
  have hodd : ∃ w1 : ℤ,
      ∑ b ∈ Icc 1 (4 * N) with b % 2 = 1, (-1 : ℤ) ^ b * (#(4 * N - b ^ 2).divisors : ℤ) = 4 * w1 := by
    have e : ∀ b ∈ (Icc 1 (4 * N)).filter (fun b => b % 2 = 1),
        (-1 : ℤ) ^ b * (#(4 * N - b ^ 2).divisors : ℤ) = -2 * (dl (4 * N - b ^ 2) : ℤ) := by
      intro b hb
      have hb1 := (mem_filter.1 hb).2
      rw [Odd.neg_one_pow (Nat.odd_iff.2 hb1)]
      have h8 := (sq8 b).1 hb1
      rcases le_or_gt (4 * N) (b ^ 2) with h | h
      · rw [Nat.sub_eq_zero_of_le h, dl_zero]; simp
      · rw [← dd, dd_nonsq (not_sq_of_mod (by omega))]; ring
    have hz : ((∑ b ∈ Icc 1 (4 * N) with b % 2 = 1, dl (4 * N - b ^ 2) : ℕ) : ZMod 2) =
        ((0 : ℕ) : ZMod 2) := by
      rw [Nat.cast_zero]
      refine Eq.trans ?_ (triple_even (by omega) hs)
      push_cast
      refine sum_congr rfl fun b hb => ?_
      have hb1 := (mem_filter.1 hb).2
      have h8 := (sq8 b).1 hb1
      rcases le_or_gt (4 * N) (b ^ 2) with h | h
      · rw [Nat.sub_eq_zero_of_le h, dl_zero, rep_zero]
      · exact (jackson (by omega)).symm
    obtain ⟨w, hw⟩ := zmod2_dvd hz
    refine ⟨-w, ?_⟩
    rw [sum_congr rfl e, ← mul_sum]
    push_cast at hw
    rw [hw]; ring
  have heven : ∑ b ∈ Icc 1 (4 * N) with ¬ b % 2 = 1, (-1 : ℤ) ^ b * (#(4 * N - b ^ 2).divisors : ℤ) =
      ∑ c ∈ Icc 1 (2 * N), dd (4 * (N - c ^ 2)) := by
    refine sum_nbij' (fun b => b / 2) (fun c => 2 * c) ?_ ?_ ?_ ?_ ?_
    · intro b hb; simp only [mem_filter, mem_Icc] at hb ⊢; omega
    · intro c hc; simp only [mem_filter, mem_Icc] at hc ⊢; omega
    · intro b hb; simp only [mem_filter, mem_Icc] at hb; omega
    · intro c _; omega
    · intro b hb
      simp only [mem_filter] at hb
      obtain ⟨c, rfl⟩ : ∃ c, b = 2 * c := ⟨b / 2, by omega⟩
      rw [Nat.mul_div_cancel_left _ (by norm_num), Even.neg_one_pow ⟨c, by ring⟩, one_mul,
        show (2 * c) ^ 2 = 4 * c ^ 2 by ring, ← Nat.mul_sub]
  have hext : ∑ c ∈ Icc 1 N, (-1 : ℤ) ^ c * (#(N - c ^ 2).divisors : ℤ) =
      ∑ c ∈ Icc 1 (2 * N), (-1 : ℤ) ^ c * dd (N - c ^ 2) := by
    refine sum_subset (Icc_subset_Icc le_rfl (by omega)) fun c hc hn => ?_
    simp only [mem_Icc, not_and, not_le] at hc hn
    have h1 := hn hc.1
    have : N < c ^ 2 := by nlinarith
    rw [Nat.sub_eq_zero_of_le this.le]; simp
  obtain ⟨w1, hw1⟩ := hodd
  choose w hw using fun c => term (N := N) (c := c) hN
  obtain ⟨w2, hw2⟩ := hh_sum hN
  refine ⟨w1 + w2 + ∑ c ∈ Icc 1 (2 * N), w c, ?_⟩
  rw [hw1, heven, hext, add_sub_assoc, ← sum_sub_distrib, sum_congr rfl fun c _ => hw c,
    sum_add_distrib, ← mul_sum, ← mul_sum, hw2, hdN]
  ring

end PartG

section PartH
open PowerSeries Finset

lemma Bs_coeff (n : ℕ) : coeff n Bs = dd n := by rw [Bs, coeff_mk]

lemma T_coeff_nonsq {n : ℕ} (h : ¬ IsSquare n) : coeff n T = 0 := by
  rw [T, coeff_mk, if_neg (fun h' => h h'.2)]

lemma P2_coeff (n : ℕ) : coeff n P2 = (∑ x ∈ n.divisors, (x : ℤ)) - dd n := by
  rw [P2, coeff_mk, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]

lemma P2_delta {N : ℕ} (hN : N % 2 = 1) : ∃ c, coeff (4 * N) P2 - coeff N P2 = 4 * c := by
  have hodd : (2 : ℤ) ∣ coeff N P2 := by
    rw [P2, coeff_mk]
    refine dvd_sum fun x hx => ?_
    have := Odd.of_dvd_nat (Nat.odd_iff.2 hN) (Nat.mem_divisors.1 hx).1
    obtain ⟨r, rfl⟩ := this
    exact ⟨r, by push_cast; ring⟩
  obtain ⟨a, ha⟩ := hodd
  have hc : Nat.Coprime 4 N := (Nat.coprime_two_left.2 (Nat.odd_iff.2 hN)).pow_left 2
  have hs : (∑ x ∈ (4 * N).divisors, (x : ℤ)) = 7 * ∑ x ∈ N.divisors, (x : ℤ) := by
    have := Nat.Coprime.sum_divisors_mul hc
    rw [show (∑ d ∈ (4 : ℕ).divisors, d) = 7 by decide] at this
    have := congrArg (Nat.cast : ℕ → ℤ) this
    push_cast at this
    exact this
  have hd : dd (4 * N) = 3 * dd N := by
    rw [show 4 * N = 2 ^ 2 * N by ring, dd_pow2 hN]; norm_num
  rw [P2_coeff] at ha
  refine ⟨3 * a + dd N, ?_⟩
  rw [P2_coeff, P2_coeff, hs, hd]
  linear_combination 6 * ha

lemma sq_count (n : ℕ) (hn : n ≠ 0) : (#{y ∈ Icc 1 n | y ^ 2 = n} : ℤ) = coeff n T := by
  rw [T, coeff_mk]
  by_cases h : IsSquare n
  · obtain ⟨r, rfl⟩ := h
    rw [if_pos ⟨hn, r, rfl⟩]
    have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have : {y ∈ Icc 1 (r * r) | y ^ 2 = r * r} = {r} := by
      ext y
      simp only [mem_filter, mem_Icc, mem_singleton]
      constructor
      · rintro ⟨_, h⟩
        exact Nat.pow_left_injective (n := 2) (by norm_num) (by simp only; rw [h]; ring)
      · rintro rfl; exact ⟨⟨hr, Nat.le_mul_self y⟩, by ring⟩
    rw [this, card_singleton]; rfl
  · rw [if_neg (fun h' => h h'.2)]
    norm_cast
    rw [card_eq_zero, filter_eq_empty_iff]
    intro y _ hy
    exact h ⟨y, by rw [← hy, sq]⟩

lemma BT_dvd (n : ℕ) : (2 : ℤ) ∣ coeff n Bs - coeff n T := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Bs, T]
  have := dd_mod2 (m := n) (L := n) le_rfl
  obtain ⟨w, hw⟩ := zmod2_dvd this
  rw [Bs_coeff, ← sq_count n hn.ne', dd, hw]
  exact ⟨w, by ring⟩

lemma dB2 (N : ℕ) : ∃ c, coeff (4 * N) (Bs ^ 2) - coeff N (Bs ^ 2) = 4 * c := by
  set C : ℤ⟦X⟧ := PowerSeries.mk fun n => (coeff n Bs - coeff n T) / 2
  have hB : Bs = T + 2 * C := by
    ext n
    rw [map_add, coeff_ofNat_mul, coeff_mk]
    have := BT_dvd n
    omega
  refine ⟨coeff (4 * N) (T * C + C ^ 2) - coeff N (T * C + C ^ 2), ?_⟩
  rw [hB, show (T + 2 * C) ^ 2 = T ^ 2 + 4 * (T * C + C ^ 2) by ring, map_add, map_add,
    coeff_ofNat_mul, coeff_ofNat_mul, tau2]
  ring

lemma t2_rep4 {N : ℕ} (hN : N % 4 = 1) : coeff N (T ^ 2) = 2 * (rep 4 N : ℤ) := by
  have h := (T_trunc N).trans (sub_dvd_pow_sub_pow _ _ 2)
  rw [← coeff_eq_of_dvd h le_rfl, Tt, coeff_sq_sum (Icc 1 N) (fun b => b ^ 2),
    ← card_filter_add_card_filter_not (p := fun p : ℕ × ℕ => p.1 % 2 = 1), filter_filter, filter_filter]
  have h1 : #{p ∈ Icc 1 N ×ˢ Icc 1 N | p.1 ^ 2 + p.2 ^ 2 = N ∧ p.1 % 2 = 1} = rep 4 N := by
    rw [rep]
    refine card_nbij' (fun p => (p.1, p.2 / 2)) (fun p => (p.1, 2 * p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [coe_filter, mem_product, mem_Icc, Set.mem_setOf_eq] at h ⊢
      obtain ⟨⟨⟨ha1, ha2⟩, hb1, hb2⟩, he, ha⟩ := h
      have h8 := (sq8 a).1 ha
      have hb : b % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb
        · exact hb
        · have := (sq8 b).1 hb; omega
      obtain ⟨z, rfl⟩ : ∃ z, b = 2 * z := ⟨b / 2, by omega⟩
      rw [Nat.mul_div_cancel_left _ (by norm_num)]
      refine ⟨⟨⟨ha1, ha2⟩, by omega, by omega⟩, by rw [← he]; ring⟩
    · rintro ⟨x, z⟩ h
      simp only [coe_filter, mem_product, mem_Icc, Set.mem_setOf_eq] at h ⊢
      obtain ⟨⟨⟨hx1, hx2⟩, hz1, hz2⟩, he⟩ := h
      have hx : x % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one x with hx | hx
        · have := (sq8 x).2 hx; omega
        · exact hx
      have : z ≤ z ^ 2 := by nlinarith
      refine ⟨⟨⟨hx1, hx2⟩, by omega, by omega⟩, by rw [← he]; ring, hx⟩
    · rintro ⟨a, b⟩ h
      simp only [coe_filter, mem_product, mem_Icc, Set.mem_setOf_eq] at h
      obtain ⟨_, he, ha⟩ := h
      have h8 := (sq8 a).1 ha
      have hb : b % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb
        · exact hb
        · have := (sq8 b).1 hb; omega
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
    · rintro ⟨x, z⟩ _
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  have h2 : #{p ∈ Icc 1 N ×ˢ Icc 1 N | p.1 ^ 2 + p.2 ^ 2 = N ∧ ¬ p.1 % 2 = 1} = rep 4 N := by
    rw [rep]
    refine card_nbij' (fun p => (p.2, p.1 / 2)) (fun p => (2 * p.2, p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [coe_filter, mem_product, mem_Icc, Set.mem_setOf_eq] at h ⊢
      obtain ⟨⟨⟨ha1, ha2⟩, hb1, hb2⟩, he, ha⟩ := h
      obtain ⟨z, rfl⟩ : ∃ z, a = 2 * z := ⟨a / 2, by omega⟩
      rw [Nat.mul_div_cancel_left _ (by norm_num)]
      refine ⟨⟨⟨hb1, hb2⟩, by omega, by omega⟩, by rw [← he]; ring⟩
    · rintro ⟨x, z⟩ h
      simp only [coe_filter, mem_product, mem_Icc, Set.mem_setOf_eq] at h ⊢
      obtain ⟨⟨⟨hx1, hx2⟩, hz1, hz2⟩, he⟩ := h
      have : z ≤ z ^ 2 := by nlinarith
      refine ⟨⟨⟨by omega, by omega⟩, hx1, hx2⟩, by rw [← he]; ring, by omega⟩
    · rintro ⟨a, b⟩ h
      simp only [coe_filter, mem_product, mem_Icc, Set.mem_setOf_eq] at h
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
    · rintro ⟨x, z⟩ _
      refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  rw [h1, h2]; push_cast; ring

/-- `M_k(4N) ≡ M_k(N) (mod 32)` for `k ≡ 1 (mod 4)`, `N ≡ 3, 5 (mod 8)` (Kalita–Saikia, conjecture (i)) -/
theorem main_32 (k N : ℕ) (hk : k % 4 = 1) (hN : N % 8 = 3 ∨ N % 8 = 5) :
    M k (4 * N) ≡ M k N [ZMOD 32] := by
  have hN2 : N % 2 = 1 := by omega
  have hs : ¬ IsSquare N := not_sq_of_mod (by omega)
  have hs4 : ¬ IsSquare (4 * N) := fun h => hs (sq_four.1 h)
  obtain ⟨V, R, hF, hV⟩ := F_shape (4 * N)
  have hD := hF.trans (sub_dvd_pow_sub_pow _ _ k)
  rw [M_eq, M_eq, coeff_eq_of_dvd hD le_rfl, coeff_eq_of_dvd hD (by omega)]
  obtain ⟨Z, hZ⟩ := alg1 A Bs V R (k / 4)
  rw [show k = 1 + 4 * (k / 4) by omega, hZ]
  set t := k / 4
  set Y := A + A ^ 2 + 2 * A ^ 3 + 2 * A ^ 4 + 2 * Bs with hY
  rw [show (8 : ℤ⟦X⟧) * (t : ℤ⟦X⟧) * Y = C (8 * (t : ℤ)) * Y by rw [map_mul, map_natCast]; rfl]
  simp only [map_add, coeff_C_mul, coeff_ofNat_mul, coeff_one, if_neg (show 4 * N ≠ 0 by omega),
    if_neg (show N ≠ 0 by omega)]
  have hA4 : coeff (4 * N) A = 0 := by rw [A_coeff, if_neg (fun h => hs4 h.2)]
  have hAN : coeff N A = 0 := by rw [A_coeff, if_neg (fun h => hs h.2)]
  have hP4 : ∀ m, coeff (4 * N) (A ^ m) = coeff (4 * N) (T ^ m) := by
    intro m; rw [A_pow, Even.neg_one_pow ⟨2 * N, by ring⟩, one_mul]
  have hPN : ∀ m, coeff N (A ^ m) = - coeff N (T ^ m) := by
    intro m; rw [A_pow, Odd.neg_one_pow (Nat.odd_iff.2 hN2)]; ring
  have hB4 : coeff (4 * N) Bs = 3 * dd N := by
    rw [Bs_coeff, show 4 * N = 2 ^ 2 * N by ring, dd_pow2 hN2]; norm_num
  have hBN := Bs_coeff N
  have hT1 : coeff N T = 0 := T_coeff_nonsq hs
  have h4 := tau4 N
  have ho := odd_four hN2
  have hy : coeff (4 * N) Y - coeff N Y =
      4 * (2 * coeff N (T ^ 2) + 3 * coeff N (T ^ 3) + 2 * coeff N (T ^ 4) + dd N) := by
    simp only [hY, map_add, coeff_ofNat_mul, hP4, hPN, hA4, hAN, tau2, tau3, hB4, hBN]
    rw [h4, ho, hT1]
    ring
  obtain ⟨w, hw⟩ := dAB hN
  obtain ⟨c, hc⟩ := P2_delta hN2
  obtain ⟨b, hb⟩ := dB2 N
  have hv : coeff (4 * N) V - coeff N V = 2 * (b - c) := by
    have e1 := hV (4 * N) le_rfl
    have e2 := hV N (by omega)
    omega
  have hdd := dd_nonsq hs
  refine Int.ModEq.symm (Int.modEq_iff_dvd.2 ⟨dl N + w + (b - c) + t * (2 * coeff N (T ^ 2) +
    3 * coeff N (T ^ 3) + 2 * coeff N (T ^ 4) + dd N) + (coeff (4 * N) Z - coeff N Z), ?_⟩)
  linear_combination 2 * hA4 - 2 * hAN + 4 * hB4 - 4 * hBN + 8 * hw + 16 * hv + 8 * (t : ℤ) * hy + 16 * hdd

/-- `M_k(4N) ≡ M_k(N) (mod 128)` for `k ≡ 4 (mod 8)`, `N ≡ 5 (mod 8)` (Kalita–Saikia, conjecture (ii)) -/
theorem main_128 (k N : ℕ) (hk : k % 8 = 4) (hN : N % 8 = 5) :
    M k (4 * N) ≡ M k N [ZMOD 128] := by
  have hN2 : N % 2 = 1 := by omega
  have hs : ¬ IsSquare N := not_sq_of_mod (by omega)
  have hs4 : ¬ IsSquare (4 * N) := fun h => hs (sq_four.1 h)
  obtain ⟨V, R, hF, hV⟩ := F_shape (4 * N)
  have hD := hF.trans (sub_dvd_pow_sub_pow _ _ k)
  rw [M_eq, M_eq, coeff_eq_of_dvd hD le_rfl, coeff_eq_of_dvd hD (by omega)]
  obtain ⟨Z, hZ⟩ := alg2 A Bs V R (k / 8)
  rw [show k = 4 + 8 * (k / 8) by omega, hZ]
  set t := k / 8
  set Y := A + 7 * A ^ 2 + 4 * A ^ 3 + 6 * A ^ 4 + 2 * Bs + 4 * Bs ^ 2 with hY
  rw [show (16 : ℤ⟦X⟧) * (t : ℤ⟦X⟧) * Y = C (16 * (t : ℤ)) * Y by rw [map_mul, map_natCast]; rfl]
  simp only [map_add, coeff_C_mul, coeff_ofNat_mul, coeff_one, if_neg (show 4 * N ≠ 0 by omega),
    if_neg (show N ≠ 0 by omega)]
  have hA4 : coeff (4 * N) A = 0 := by rw [A_coeff, if_neg (fun h => hs4 h.2)]
  have hAN : coeff N A = 0 := by rw [A_coeff, if_neg (fun h => hs h.2)]
  have hP4 : ∀ m, coeff (4 * N) (A ^ m) = coeff (4 * N) (T ^ m) := by
    intro m; rw [A_pow, Even.neg_one_pow ⟨2 * N, by ring⟩, one_mul]
  have hPN : ∀ m, coeff N (A ^ m) = - coeff N (T ^ m) := by
    intro m; rw [A_pow, Odd.neg_one_pow (Nat.odd_iff.2 hN2)]; ring
  have hB4 : coeff (4 * N) Bs = 3 * dd N := by
    rw [Bs_coeff, show 4 * N = 2 ^ 2 * N by ring, dd_pow2 hN2]; norm_num
  have hBN := Bs_coeff N
  have hT1 : coeff N T = 0 := T_coeff_nonsq hs
  have h4 := tau4 N
  have ho := odd_four hN2
  obtain ⟨b, hb⟩ := dB2 N
  have hy : coeff (4 * N) Y - coeff N Y = 32 * coeff N (T ^ 2) + 32 * coeff N (T ^ 3) +
      24 * coeff N (T ^ 4) + 4 * dd N + 16 * b := by
    simp only [hY, map_add, coeff_ofNat_mul, hP4, hPN, hA4, hAN, tau2, tau3, hB4, hBN]
    rw [h4, ho, hT1]
    linear_combination 4 * hb
  obtain ⟨c, hc⟩ := P2_delta hN2
  have hv : coeff (4 * N) V - coeff N V = 2 * (b - c) := by
    have e1 := hV (4 * N) le_rfl
    have e2 := hV N (by omega)
    omega
  have hdd := dd_nonsq hs
  obtain ⟨τ, hτ0⟩ := sq_odd_coeff (T ^ 2) hN2
  have hτ : coeff N (T ^ 4) = 2 * τ := by rw [show T ^ 4 = (T ^ 2) ^ 2 by ring]; exact hτ0
  have ht2 := t2_rep4 (N := N) (by omega)
  obtain ⟨ρ, hρ⟩ := zmod2_dvd (zagier (m := N) (by omega) hs)
  refine Int.ModEq.symm (Int.modEq_iff_dvd.2 ⟨2 * dl N + 3 * ρ + coeff N (T ^ 3) + τ + (b - c) + 3 * b +
    t * (4 * coeff N (T ^ 2) + 4 * coeff N (T ^ 3) + 6 * τ + dl N + 2 * b) +
    (coeff (4 * N) Z - coeff N Z), ?_⟩)
  linear_combination 8 * hA4 - 8 * hAN + 24 * hP4 2 - 24 * hPN 2 + 24 * tau2 N + 32 * hP4 3 -
    32 * hPN 3 + 32 * tau3 N + 16 * hP4 4 - 16 * hPN 4 + 16 * h4 + 16 * ho + 16 * hT1 +
    16 * hB4 - 16 * hBN + 64 * hv + 96 * hb + 16 * (t : ℤ) * hy + (64 + 384 * (t : ℤ)) * hτ +
    (32 + 64 * (t : ℤ)) * hdd + 96 * ht2 + 192 * hρ

end PartH

#print axioms main_32
#print axioms main_128
#print axioms M_eq
end OverpartitionMissingIntegers
