-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# OEIS A129509: Arndt's 2013 continued-fraction conjecture

The entry defines the sequence by its g.f. (1 + x + x^2 - sqrt(1 + 2x + 3x^2 - 2x^3 + x^4))/2,
where sqrt is the power series with constant term 1 (the entry's PARI and Mathematica code).
Below: `S` is any power series with `S(0) = 1` and `S^2 = D`; one exists (`sqrt_exists`) and
it is unique (`sqrt_unique`), so `C (1/2) * (P - S)` is the entry's g.f.

Arndt's conjecture (Jul 17 2013): g.f. = q^2*(1 - 1/G(0)), G(k) = 1 + q/(1 + q^2/G(k+1)).
`G(k)` does not depend on `k`, so cutting the continued fraction at depth `N` with any tail
`T` (`T(0) ≠ 0`, e.g. `T = 1`) gives `cf^[N] T`. `arndt` says the coefficients of
q^2*(1 - 1/cf^[N] T) agree with the g.f. below degree `N`: the continued fraction converges
formally to the g.f.
-/

namespace A129509

open PowerSeries

/-- 1 + x + x^2 -/
noncomputable def P : ℚ⟦X⟧ := 1 + X + X ^ 2

/-- 1 + 2x + 3x^2 - 2x^3 + x^4 -/
noncomputable def D : ℚ⟦X⟧ := 1 + 2 * X + 3 * X ^ 2 - 2 * X ^ 3 + X ^ 4

/-- One level of the continued fraction: G(k) = 1 + q/(1 + q^2/G(k+1)). -/
noncomputable def cf (G : ℚ⟦X⟧) : ℚ⟦X⟧ := 1 + X * (1 + X ^ 2 * G⁻¹)⁻¹

lemma inv_sub_inv' {φ ψ : ℚ⟦X⟧} (hφ : constantCoeff φ ≠ 0) (hψ : constantCoeff ψ ≠ 0) :
    φ⁻¹ - ψ⁻¹ = φ⁻¹ * ψ⁻¹ * (ψ - φ) := by
  have h1 := PowerSeries.mul_inv_cancel φ hφ
  have h2 := PowerSeries.mul_inv_cancel ψ hψ
  linear_combination ψ⁻¹ * h1 - φ⁻¹ * h2

lemma const_shift (G : ℚ⟦X⟧) : constantCoeff (1 + X ^ 2 * G⁻¹) ≠ 0 := by simp

lemma cf_const (G : ℚ⟦X⟧) : constantCoeff (cf G) = 1 := by simp [cf]

lemma cf_contract {G G' : ℚ⟦X⟧} (hG : constantCoeff G ≠ 0) (hG' : constantCoeff G' ≠ 0)
    {m : ℕ} (h : X ^ m ∣ G - G') : X ^ (m + 1) ∣ cf G - cf G' := by
  obtain ⟨c, hc⟩ := h
  have e : cf G - cf G' = X ^ 3 * ((1 + X ^ 2 * G⁻¹)⁻¹ * (1 + X ^ 2 * G'⁻¹)⁻¹ *
      (G'⁻¹ * G⁻¹)) * (G - G') := by
    simp only [cf]
    rw [show 1 + X * (1 + X ^ 2 * G⁻¹)⁻¹ - (1 + X * (1 + X ^ 2 * G'⁻¹)⁻¹) =
      X * ((1 + X ^ 2 * G⁻¹)⁻¹ - (1 + X ^ 2 * G'⁻¹)⁻¹) by ring,
      inv_sub_inv' (const_shift G) (const_shift G'),
      show 1 + X ^ 2 * G'⁻¹ - (1 + X ^ 2 * G⁻¹) = X ^ 2 * (G'⁻¹ - G⁻¹) by ring,
      inv_sub_inv' hG' hG]
    ring
  rw [e, hc]
  exact ⟨X ^ 2 * ((1 + X ^ 2 * G⁻¹)⁻¹ * (1 + X ^ 2 * G'⁻¹)⁻¹ * (G'⁻¹ * G⁻¹)) * c, by ring⟩

lemma iter_const (T : ℚ⟦X⟧) (hT : constantCoeff T ≠ 0) (N : ℕ) :
    constantCoeff (cf^[N] T) ≠ 0 := by
  cases N with
  | zero => exact hT
  | succ N => rw [Function.iterate_succ_apply', cf_const]; exact one_ne_zero

lemma iter_close (N k : ℕ) : X ^ N ∣ cf^[N + k] 1 - cf^[N] (1 : ℚ⟦X⟧) := by
  induction N generalizing k with
  | zero => simp
  | succ N ih =>
    rw [show N + 1 + k = (N + k) + 1 by omega, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact cf_contract (iter_const 1 (by simp) _) (iter_const 1 (by simp) _) (ih k)

lemma dvd_coeff {N m : ℕ} {φ ψ : ℚ⟦X⟧} (h : X ^ N ∣ φ - ψ) (hm : m < N) :
    coeff m φ = coeff m ψ := by
  have := X_pow_dvd_iff.mp h m hm
  rwa [map_sub, sub_eq_zero] at this

/-- The value of the continued fraction: the coefficientwise limit of its truncations. -/
noncomputable def Gs : ℚ⟦X⟧ := mk fun n => coeff n (cf^[n + 1] 1)

lemma Gs_close (N : ℕ) : X ^ N ∣ Gs - cf^[N] 1 := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, sub_eq_zero, Gs, coeff_mk]
  have h1 := iter_close (m + 1) (N - (m + 1))
  rw [show m + 1 + (N - (m + 1)) = N by omega] at h1
  exact (dvd_coeff h1 (by omega)).symm

lemma Gs_const : constantCoeff Gs = 1 := by
  have := dvd_coeff (Gs_close 1) (m := 0) (by omega)
  simpa [cf_const] using this

lemma Gs_fixed : cf Gs = Gs := by
  ext n
  have h1 : X ^ (n + 2) ∣ cf Gs - cf^[n + 2] 1 := by
    rw [Function.iterate_succ_apply']
    exact cf_contract (by rw [Gs_const]; exact one_ne_zero) (iter_const 1 (by simp) _)
      (Gs_close (n + 1))
  have h2 := iter_close (n + 1) 1
  have h3 := Gs_close (n + 1)
  rw [dvd_coeff h1 (by omega), dvd_coeff h2 (by omega), dvd_coeff h3 (by omega)]

lemma Gs_quad : (Gs - 1) * (Gs + X ^ 2) = X * Gs := by
  have e1 : Gs - 1 = X * (1 + X ^ 2 * Gs⁻¹)⁻¹ := by
    conv_lhs => rw [← Gs_fixed]
    simp [cf]
  have e2 := PowerSeries.mul_inv_cancel Gs (by rw [Gs_const]; exact one_ne_zero)
  have e3 := PowerSeries.mul_inv_cancel _ (const_shift Gs)
  linear_combination (Gs + X ^ 2) * e1 + X * Gs * e3 - X ^ 3 * (1 + X ^ 2 * Gs⁻¹)⁻¹ * e2

/-- The g.f. in closed form: A = 1 + x - G(0) (also in the entry, from Somos). -/
noncomputable def A0 : ℚ⟦X⟧ := 1 + X - Gs

lemma A0_quad : A0 * (P - A0) = X ^ 3 := by
  simp only [A0, P]; linear_combination -Gs_quad

lemma A0_const : constantCoeff A0 = 0 := by simp [A0, Gs_const]

lemma sqrt_exists : ∃ S : ℚ⟦X⟧, constantCoeff S = 1 ∧ S ^ 2 = D :=
  ⟨P - 2 * A0, by simp [P, A0_const], by
    have := A0_quad; simp only [D, P] at *; linear_combination -4 * this⟩

lemma sqrt_unique {S S' : ℚ⟦X⟧} (h0 : constantCoeff S = 1) (h : S ^ 2 = D)
    (h0' : constantCoeff S' = 1) (h' : S' ^ 2 = D) : S = S' := by
  have hne : S + S' ≠ 0 := by
    intro hz; have := congrArg constantCoeff hz; simp [h0, h0'] at this
  have : (S - S') * (S + S') = 0 := by linear_combination h - h'
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)

lemma gf_eq (S : ℚ⟦X⟧) (h0 : constantCoeff S = 1) (h : S ^ 2 = D) :
    C (1 / 2 : ℚ) * (P - S) = A0 := by
  obtain ⟨S', h0', h'⟩ := sqrt_exists
  have hS : S = P - 2 * A0 := by
    refine sqrt_unique h0 h ?_ ?_ <;> simp_all [P, A0_const]
    have := A0_quad; simp only [D, P] at *; linear_combination -4 * this
  rw [hS, show P - (P - 2 * A0) = C (2 : ℚ) * A0 by rw [map_ofNat]; ring, ← mul_assoc, ← map_mul]
  norm_num

lemma A0_eq : A0 = X ^ 2 * (1 - Gs⁻¹) := by
  have e2 := PowerSeries.mul_inv_cancel Gs (by rw [Gs_const]; exact one_ne_zero)
  simp only [A0]
  linear_combination -(Gs⁻¹ * Gs_quad) + (Gs + X ^ 2 - 1 - X) * e2

lemma trunc_close (T : ℚ⟦X⟧) (hT : constantCoeff T ≠ 0) (N : ℕ) :
    X ^ N ∣ cf^[N] T - Gs := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    conv => rhs; rw [← Gs_fixed]
    exact cf_contract (iter_const T hT N) (by rw [Gs_const]; exact one_ne_zero) ih

/-- Arndt's conjecture: the continued fraction q^2*(1 - 1/G(0)), cut at any depth `N`,
agrees with the entry's g.f. in every coefficient below `N`. -/
theorem arndt (S : ℚ⟦X⟧) (hS0 : constantCoeff S = 1) (hS : S ^ 2 = D)
    (T : ℚ⟦X⟧) (hT : constantCoeff T ≠ 0) (N n : ℕ) (hn : n < N) :
    coeff n (X ^ 2 * (1 - (cf^[N] T)⁻¹)) = coeff n (C (1 / 2 : ℚ) * (P - S)) := by
  rw [gf_eq S hS0 hS, A0_eq]
  refine dvd_coeff ?_ hn
  obtain ⟨c, hc⟩ := trunc_close T hT N
  rw [show X ^ 2 * (1 - (cf^[N] T)⁻¹) - X ^ 2 * (1 - Gs⁻¹) = X ^ 2 * (Gs⁻¹ - (cf^[N] T)⁻¹) by
    ring, inv_sub_inv' (by rw [Gs_const]; exact one_ne_zero) (iter_const T hT N), hc]
  exact ⟨X ^ 2 * (Gs⁻¹ * (cf^[N] T)⁻¹) * c, by ring⟩

/-- The first 20 listed terms. -/
def L : List ℤ := [0,0,0,1,-1,0,2,-4,3,5,-20,29,-1,-94,221,-191,-327,1454,-2282,162]

/-- The listed terms solve A*(1 + x + x^2 - A) = x^3 through degree 19. -/
lemma L_check : ∀ n < 20, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
    L.getD p.1 0 * ((if p.2 ≤ 2 then 1 else 0) - L.getD p.2 0)) = if n = 3 then (1 : ℤ) else 0 := by
  decide

lemma P_coeff (j : ℕ) : coeff j P = if j ≤ 2 then 1 else 0 := by
  rcases j with _ | _ | _ | j <;> simp [P, coeff_one, coeff_X, coeff_X_pow]

/-- The entry's g.f., as defined, reproduces the first 20 listed terms. -/
theorem data (S : ℚ⟦X⟧) (hS0 : constantCoeff S = 1) (hS : S ^ 2 = D) :
    ∀ n < 20, coeff n (C (1 / 2 : ℚ) * (P - S)) = L.getD n 0 := by
  intro n hn
  rw [gf_eq S hS0 hS]
  set Q : ℚ⟦X⟧ := mk fun n => ((L.getD n 0 : ℤ) : ℚ)
  have hQ : X ^ 20 ∣ Q * (P - Q) - X ^ 3 := by
    rw [X_pow_dvd_iff]
    intro m hm
    have := congrArg (Int.cast : ℤ → ℚ) (L_check m hm)
    push_cast at this
    rw [map_sub, coeff_mul, coeff_X_pow]
    simp only [map_sub, P_coeff, Q, coeff_mk]
    rw [this, sub_self]
  have hU : constantCoeff (P - A0 - Q) ≠ 0 := by
    rw [map_sub, map_sub, A0_const, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, P_coeff, coeff_mk]
    norm_num [L]
  have hprod : (A0 - Q) * (P - A0 - Q) = -(Q * (P - Q) - X ^ 3) := by
    linear_combination A0_quad
  have hd : X ^ 20 ∣ A0 - Q := by
    rw [show A0 - Q = (P - A0 - Q)⁻¹ * ((A0 - Q) * (P - A0 - Q)) by
      rw [mul_comm (A0 - Q), ← mul_assoc, PowerSeries.inv_mul_cancel _ hU, one_mul], hprod]
    exact (dvd_neg.mpr hQ).mul_left _
  rw [dvd_coeff hd hn, coeff_mk]

end A129509

#print axioms A129509.arndt
#print axioms A129509.data
