/-
Copyright 2026 The crx-erdos-881 Authors.
SPDX-License-Identifier: Apache-2.0

Adapted for general `w ≥ 5` from `Erdos881/Core17.lean`, `Erdos881/Core_PLANT_p2.lean`,
`Erdos881/Core_PLANT_p3core.lean`, `Erdos881/Core_stageD.lean`, and Appendix `rem:const` of
`lower-orders-proof.tex`.
-/
module

public import Erdos881Five.Params

/-!
# Remaining numerical inequalities at `w = 4` (Appendix `rem:const`)

This module proves inequalities `(N7)`, `(N8)`, `(St1)(iii)–(vi)`, `(St2)`, `(St3)`, and
steps `(b)–(d)` from Appendix `rem:const` of `lower-orders-proof.tex`, at `w = 4`.
-/

@[expose] public section

namespace Erdos881Low.Five

/-! ## Planting inequalities `(N7)` and `(N8)` at `w = 4` -/

lemma plant_hyp_bounds {i o kap : ℕ}
    (hC : C1 4 * ((1 + o) ^ (4 + 2) * (1 + kap) ^ 4) ≤ nu i) :
    100 ≤ i ∧ (1 + o) ^ 6 * (1 + kap) ^ 4 ≤ 2 ^ (i - 100) ∧ o ≤ nu i ∧ kap ≤ nu i := by
  have hprod_pos : 1 ≤ (1 + o) ^ (4 + 2) * (1 + kap) ^ 4 :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hC1 : C1 4 ≤ nu i := (Nat.le_mul_of_pos_right (C1 4) hprod_pos).trans hC
  have hi : 100 ≤ i := by
    have := (C1_le_nu_iff 4 i).mp hC1
    rwa [i0_four] at this
  have hprod : (1 + o) ^ 6 * (1 + kap) ^ 4 ≤ 2 ^ (i - 100) := by
    rw [C1_four, nu, show (2 : ℕ) ^ i = 2 ^ 100 * 2 ^ (i - 100) by
      rw [← pow_add]; congr 1; omega] at hC
    exact Nat.le_of_mul_le_mul_left hC (by positivity)
  have hle : 2 ^ (i - 100) ≤ nu i := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨hi, hprod, ?_, ?_⟩
  · have h1 : 1 + o ≤ (1 + o) ^ 6 := Nat.le_self_pow (by omega) _
    have h2 : (1 + o) ^ 6 ≤ (1 + o) ^ 6 * (1 + kap) ^ 4 :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    omega
  · have h1 : 1 + kap ≤ (1 + kap) ^ 4 := Nat.le_self_pow (by omega) _
    have h2 : (1 + kap) ^ 4 ≤ (1 + o) ^ 6 * (1 + kap) ^ 4 :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    omega

/-- `(N7)` at `w = 4` (event `P_2`, counting only codes with a planted label):
`64 * (w - 1) * (4 * (w - 1) * kap) * (o + x + (w - 1) * kap + 1)^3 ≤ lo w i`. -/
theorem ineq_N7 {w i o x kap : ℕ} (hw : w = 4)
    (hC : C1 w * ((1 + o) ^ (w + 2) * (1 + kap) ^ w) ≤ nu i)
    (hx : x ≤ A2 w * K i) :
    64 * (w - 1) * (4 * (w - 1) * kap) * (o + x + (w - 1) * kap + 1) ^ 3 ≤ lo w i := by
  subst hw
  obtain ⟨hi, -, ho, hkap⟩ := plant_hyp_bounds hC
  have hA2 : A2 4 = 312 := rfl
  rw [hA2, K_eq_two_pow] at hx
  rw [lo_four]
  have hnuK : nu i ≤ 2 ^ (10 * i) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsum : o + x + (4 - 1) * kap + 1 ≤ 2 ^ (10 * i + 9) := by
    rw [pow_add]
    have : 1 ≤ 2 ^ (10 * i) := Nat.one_le_two_pow
    omega
  have hk : 4 * (4 - 1) * kap ≤ 2 ^ (i + 4) := by
    rw [pow_add, ← nu]
    omega
  calc 64 * (4 - 1) * (4 * (4 - 1) * kap) * (o + x + (4 - 1) * kap + 1) ^ 3
      ≤ 2 ^ 8 * 2 ^ (i + 4) * (2 ^ (10 * i + 9)) ^ 3 := by
        gcongr
        norm_num
    _ = 2 ^ (8 + (i + 4) + (10 * i + 9) * 3) := by simp only [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (38 * i) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `(N8)`: `64 * (w - 1) * ((o + 1)^(w + 2) * (x + 1)^(w - 1) * ((w - 1) * kap + 1)^w) ≤ lo w i`. -/
theorem ineq_N8 {w i o x kap : ℕ} (hw : w = 4)
    (hC : C1 w * ((1 + o) ^ (w + 2) * (1 + kap) ^ w) ≤ nu i)
    (hx : x ≤ A2 w * K i) :
    64 * (w - 1) * ((o + 1) ^ (w + 2) * (x + 1) ^ (w - 1) * ((w - 1) * kap + 1) ^ w) ≤
      lo w i := by
  subst hw
  obtain ⟨hi, hprod, -, -⟩ := plant_hyp_bounds hC
  have hA2 : A2 4 = 312 := rfl
  rw [hA2, K_eq_two_pow] at hx
  rw [lo_four]
  have hx1 : x + 1 ≤ 2 ^ (10 * i + 9) := by
    rw [pow_add]
    have : 1 ≤ 2 ^ (10 * i) := Nat.one_le_two_pow
    omega
  have hk : (4 - 1) * kap + 1 ≤ 3 * (1 + kap) := by omega
  calc 64 * (4 - 1) * ((o + 1) ^ (4 + 2) * (x + 1) ^ (4 - 1) * ((4 - 1) * kap + 1) ^ 4)
      ≤ 64 * 3 * ((1 + o) ^ 6 * (2 ^ (10 * i + 9)) ^ 3 * (3 * (1 + kap)) ^ 4) := by
        rw [Nat.add_comm o 1]
        gcongr
    _ = 64 * 3 * 81 * (2 ^ (10 * i + 9)) ^ 3 * ((1 + o) ^ 6 * (1 + kap) ^ 4) := by ring
    _ ≤ 2 ^ 14 * (2 ^ (10 * i + 9)) ^ 3 * 2 ^ (i - 100) := by
        gcongr
        norm_num
    _ = 2 ^ (14 + (10 * i + 9) * 3 + (i - 100)) := by simp only [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (38 * i) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ## Stage inequalities `(St1)(iii)–(vi)`, `(St2)`, `(St3)` -/

/-- `(St1)(iii)`: `6 * o + 4 * A2 w * 1024 ^ m0 ≤ 2048 ^ (m0 + 1)`. -/
theorem ineq_St1_iii {w ia m0 o : ℕ} (hw : w = 4) (hia : i0 w ≤ ia) (hm0 : ia ≤ m0)
    (ho : 4 * o ≤ 2048 ^ ia) :
    6 * o + 4 * A2 w * 1024 ^ m0 ≤ 2048 ^ (m0 + 1) := by
  have hm0_ge : i0 w ≤ m0 := hia.trans hm0
  have h8 : 8 * A2 w ≤ 2 ^ m0 := (eight_A2_le_C1 hw).trans ((C1_le_nu_iff w m0).mpr hm0_ge)
  have h2048 : 2048 ^ ia ≤ 2048 ^ m0 := Nat.pow_le_pow_right (by norm_num) hm0
  have hmul : 8 * A2 w * 1024 ^ m0 ≤ 2048 ^ m0 := by
    calc 8 * A2 w * 1024 ^ m0 ≤ 2 ^ m0 * 1024 ^ m0 := Nat.mul_le_mul_right _ h8
      _ = 2048 ^ m0 := by rw [← mul_pow]; norm_num
  have ho6 : 6 * o ≤ 2 * 2048 ^ m0 := by omega
  have hmul2 : 2 * (4 * A2 w * 1024 ^ m0) = 8 * A2 w * 1024 ^ m0 := by ring
  rw [pow_succ']
  omega

/-- `(St1)(iv)`: `3 * o + 4 * A2 w * 1024 ^ m ≤ 2048 ^ (m + 1)`. -/
theorem ineq_St1_iv {w ia m o : ℕ} (hw : w = 4) (hia : i0 w ≤ ia) (hm : ia ≤ m)
    (ho : 4 * o ≤ 2048 ^ ia) :
    3 * o + 4 * A2 w * 1024 ^ m ≤ 2048 ^ (m + 1) := by
  have h3 := ineq_St1_iii hw hia hm ho
  omega

/-- `(St1)(v)`: `6 * o + 8 * A2 w * 1024 ^ m + 4 * A1 w * 1024 ^ (m + 1) + 4 * t ≤ 2048 ^ (m + 2)`. -/
theorem ineq_St1_v {w ia m o t : ℕ} (hw : w = 4) (hia : i0 w ≤ ia) (hm : ia ≤ m)
    (ho : 4 * o ≤ 2048 ^ ia) (ht : t ≤ 2 ^ (m + 1)) :
    6 * o + 8 * A2 w * 1024 ^ m + 4 * A1 w * 1024 ^ (m + 1) + 4 * t ≤ 2048 ^ (m + 2) := by
  have hm_ge : i0 w ≤ m := hia.trans hm
  have hm1_ge : i0 w ≤ m + 1 := by omega
  have h8m : 8 * A2 w ≤ 2 ^ m := (eight_A2_le_C1 hw).trans ((C1_le_nu_iff w m).mpr hm_ge)
  have h8m1 : 8 * A2 w ≤ 2 ^ (m + 1) := (eight_A2_le_C1 hw).trans ((C1_le_nu_iff w (m + 1)).mpr hm1_ge)
  have h2048 : 2048 ^ ia ≤ 2048 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hterm2 : 8 * A2 w * 1024 ^ m ≤ 2048 ^ m := by
    calc 8 * A2 w * 1024 ^ m ≤ 2 ^ m * 1024 ^ m := Nat.mul_le_mul_right _ h8m
      _ = 2048 ^ m := by rw [← mul_pow]; norm_num
  have hterm3 : 4 * A1 w * 1024 ^ (m + 1) ≤ 2048 ^ (m + 1) := by
    have h4A1 : 4 * A1 w ≤ 2 ^ (m + 1) := by unfold A2 at h8m1; omega
    calc 4 * A1 w * 1024 ^ (m + 1) ≤ 2 ^ (m + 1) * 1024 ^ (m + 1) := Nat.mul_le_mul_right _ h4A1
      _ = 2048 ^ (m + 1) := by rw [← mul_pow]; norm_num
  have hterm4 : 4 * t ≤ 2048 ^ (m + 1) := by
    have h1 : 4 ≤ 1024 ^ (m + 1) :=
      le_trans (by norm_num : 4 ≤ 1024 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc 4 * t ≤ 1024 ^ (m + 1) * 2 ^ (m + 1) := Nat.mul_le_mul h1 ht
      _ = 2048 ^ (m + 1) := by rw [← mul_pow]; norm_num
  have hpow1 : 2048 ^ (m + 1) = 2048 * 2048 ^ m := pow_succ' _ _
  have hpow2 : 2048 ^ (m + 2) = 2048 * 2048 ^ (m + 1) := pow_succ' _ _
  omega

/-- `(St1)(vi)`: `8192 + 4 * A2 w * 1024 ^ ib ≤ 2048 ^ ib` for `ib ≥ i0 w + 10`. -/
theorem ineq_St1_vi {w ib : ℕ} (hw : w = 4) (hib : i0 w + 10 ≤ ib) :
    8192 + 4 * A2 w * 1024 ^ ib ≤ 2048 ^ ib := by
  have hib_ge : i0 w ≤ ib := by omega
  have h8 : 8 * A2 w ≤ 2 ^ ib := (eight_A2_le_C1 hw).trans ((C1_le_nu_iff w ib).mpr hib_ge)
  have hterm2 : 8 * A2 w * 1024 ^ ib ≤ 2048 ^ ib := by
    calc 8 * A2 w * 1024 ^ ib ≤ 2 ^ ib * 1024 ^ ib := Nat.mul_le_mul_right _ h8
      _ = 2048 ^ ib := by rw [← mul_pow]; norm_num
  have h1 : 16384 ≤ 2048 ^ ib := by
    have hle : 2 ≤ ib := by unfold i0 at hib_ge; omega
    calc 16384 ≤ 2048 ^ 2 := by norm_num
      _ ≤ 2048 ^ ib := Nat.pow_le_pow_right (by norm_num) hle
  have hmul2 : 2 * (4 * A2 w * 1024 ^ ib) = 8 * A2 w * 1024 ^ ib := by ring
  omega

/-- `(St2)`: `64 * (oe + oe^2) ≤ lo w ia` whenever `1 ≤ o`, `4 * o ≤ 2048^ia`, `2 * oe ≤ 3 * o`. -/
theorem ineq_St2 {w ia o oe : ℕ} (hw : w = 4) (hia : i0 w ≤ ia) (ho1 : 1 ≤ o)
    (ho : 4 * o ≤ 2048 ^ ia) (hoe : 2 * oe ≤ 3 * o) :
    64 * (oe + oe ^ 2) ≤ lo w ia := by
  have hsq : 4 * oe ^ 2 ≤ 9 * o ^ 2 := by
    calc 4 * oe ^ 2 = (2 * oe) ^ 2 := by ring
      _ ≤ (3 * o) ^ 2 := Nat.pow_le_pow_left hoe 2
      _ = 9 * o ^ 2 := by ring
  have hoe_bound : 64 * (oe + oe ^ 2) ≤ 96 * o + 144 * o ^ 2 := by
    have h4 : 4 * (64 * (oe + oe ^ 2)) ≤ 4 * (96 * o + 144 * o ^ 2) := by
      calc 4 * (64 * (oe + oe ^ 2))
          = 128 * (2 * oe) + 64 * (4 * oe ^ 2) := by ring
        _ ≤ 128 * (3 * o) + 64 * (9 * o ^ 2) := Nat.add_le_add
            (Nat.mul_le_mul_left 128 hoe) (Nat.mul_le_mul_left 64 hsq)
        _ = 4 * (96 * o + 144 * o ^ 2) := by ring
    omega
  have ho_sq : o ≤ o ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left o ho1
  have h16 : 16 * o ^ 2 ≤ 2048 ^ (2 * ia) := by
    calc 16 * o ^ 2 = (4 * o) ^ 2 := by ring
      _ ≤ (2048 ^ ia) ^ 2 := Nat.pow_le_pow_left ho 2
      _ = 2048 ^ (2 * ia) := by rw [← pow_mul, mul_comm ia 2]
  have h240 : 240 * o ^ 2 ≤ 2 ^ (22 * ia + 4) := by
    calc 240 * o ^ 2 = 15 * (16 * o ^ 2) := by ring
      _ ≤ 16 * (2048 ^ (2 * ia)) := by omega
      _ = 2 ^ 4 * (2 ^ 11) ^ (2 * ia) := by norm_num
      _ = 2 ^ (22 * ia + 4) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hpow : 2 ^ (22 * ia + 4) ≤ lo w ia := by
    rw [lo_eq_pow]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hgamma : 38 ≤ gamma w := by unfold gamma; omega
    have hia4 : 4 ≤ ia := by unfold i0 at hia; omega
    nlinarith
  omega

/-- `(St3)`: next-state level `j ≥ i0 w` satisfying `(S7)` and `(S8)`. -/
theorem ineq_St3 {w Q q m i2 e x : ℕ} (hw : w = 4) (hQ : 1 ≤ Q) (hq : 1 ≤ q)
    (hm : i0 w ≤ m) (hi2 : m + 2 + 16 * A2 w * q ≤ i2)
    (he : 4 * e ≤ 2048 ^ (m + 2)) (hx : x ≤ A2 w * 1024 ^ i2) :
    ∃ j, i0 w ≤ j ∧ 4 * q * lo w j ≤ 3 * Q * hi w i2 ∧
      3 * Q * hi w i2 ≤ 6 * Lambda w * q * lo w j ∧ 4 * (e + x) ≤ 2048 ^ j := by
  classical
  have hgamma : 38 ≤ gamma w := by unfold gamma; omega
  have hpow_le_lo : ∀ t : ℕ, 2 ^ t ≤ lo w t := fun t => by
    rw [lo_eq_pow]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left t (by omega))
  have hex : ∃ t : ℕ, 3 * Q * hi w i2 < 4 * q * lo w t := by
    refine ⟨3 * Q * hi w i2, ?_⟩
    have h1 : 3 * Q * hi w i2 < 2 ^ (3 * Q * hi w i2) := lt_two_pow _
    have h2 : 2 ^ (3 * Q * hi w i2) ≤ lo w (3 * Q * hi w i2) := hpow_le_lo _
    have h3 : lo w (3 * Q * hi w i2) ≤ 4 * q * lo w (3 * Q * hi w i2) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  let t := Nat.find hex
  have ht : 3 * Q * hi w i2 < 4 * q * lo w t := Nat.find_spec hex
  have hmin : ∀ t' < t, ¬ 3 * Q * hi w i2 < 4 * q * lo w t' := fun t' h => Nat.find_min hex h
  have hA2 : 312 ≤ A2 w := by
    subst hw
    rfl
  have hi2_big : 4 * q ≤ i2 := by
    have : 4 * q ≤ 16 * A2 w * q := by nlinarith
    omega
  have hlo_big : 4 * q ≤ 3 * Q * hi w i2 := by
    have h1 : i2 < 2 ^ i2 := lt_two_pow i2
    have h2 : 2 ^ i2 ≤ lo w i2 := hpow_le_lo i2
    have h3 : lo w i2 ≤ hi w i2 := by
      rw [hi_eq_Lambda_lo]
      exact Nat.le_mul_of_pos_left _ (by unfold Lambda; positivity)
    have h4 : hi w i2 ≤ 3 * Q * hi w i2 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have ht0 : t ≠ 0 := by
    intro htz
    rw [htz] at ht
    have hlo0 : lo w 0 = 1 := by simp [lo]
    rw [hlo0] at ht
    omega
  obtain ⟨j, hj_eq⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  have hj_le : 4 * q * lo w j ≤ 3 * Q * hi w i2 := not_lt.mp (hmin j (by omega))
  have hhi_lt : 3 * Q * hi w i2 < 4 * q * lo w (j + 1) := by rwa [← hj_eq]
  have hj_hi : 3 * Q * hi w i2 ≤ 6 * Lambda w * q * lo w j := by
    have h1 : lo w (j + 1) = Lambda w * lo w j := by rw [← hi_eq_Lambda_lo]; rfl
    rw [h1] at hhi_lt
    have h2 : 4 * q * (Lambda w * lo w j) ≤ 6 * Lambda w * q * lo w j := by
      have : 4 * (q * Lambda w * lo w j) ≤ 6 * (q * Lambda w * lo w j) := by omega
      linarith
    omega
  have hlo_ratio : lo w i2 ≤ 2 * q * lo w j := by
    rw [hi_eq_Lambda_lo] at hhi_lt
    have h1 : lo w (j + 1) = Lambda w * lo w j := by rw [← hi_eq_Lambda_lo]; rfl
    rw [h1] at hhi_lt
    have hlam_pos : 0 < Lambda w := by unfold Lambda; positivity
    have hcancel : 3 * Q * lo w i2 < 4 * q * lo w j := by
      have e1 : 3 * Q * (Lambda w * lo w i2) = Lambda w * (3 * Q * lo w i2) := by ring
      have e2 : 4 * q * (Lambda w * lo w j) = Lambda w * (4 * q * lo w j) := by ring
      rw [e1, e2] at hhi_lt
      exact Nat.lt_of_mul_lt_mul_left hhi_lt
    have hQlo : 3 * lo w i2 ≤ 3 * Q * lo w i2 :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 3 hQ)
    have hmul3 : 3 * lo w i2 < 3 * (2 * q * lo w j) := by linarith
    exact (Nat.lt_of_mul_lt_mul_left hmul3).le
  have hdelta_bound : ∀ δ, j + δ = i2 → 2048 ^ δ ≤ 2 * q := by
    intro δ hδ
    have hlo_delta : lo w i2 = (Lambda w) ^ δ * lo w j := by
      unfold lo
      rw [← hδ, pow_add, mul_comm]
    rw [hlo_delta] at hlo_ratio
    have hlam_le : (Lambda w) ^ δ ≤ 2 * q :=
      Nat.le_of_mul_le_mul_right hlo_ratio (by unfold lo Lambda; positivity)
    have h2048_lam : 2048 ^ δ ≤ (Lambda w) ^ δ := by
      unfold Lambda
      rw [show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right δ (by omega))
    exact h2048_lam.trans hlam_le
  have h2048_ratio : 2048 ^ i2 ≤ 2 * q * 2048 ^ j := by
    rcases le_total i2 j with hij | hji
    · exact (Nat.pow_le_pow_right (by norm_num) hij).trans (Nat.le_mul_of_pos_left _ (by omega))
    · obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_le hji
      have h1 := hdelta_bound δ hδ.symm
      rw [hδ, pow_add, mul_comm (2048 ^ j) (2048 ^ δ)]
      exact Nat.mul_le_mul_right _ h1
  have hcard_j : 4 * (e + x) ≤ 2048 ^ j := by
    set d := i2 - (m + 2)
    have hi2_eq : m + 2 + d = i2 := by omega
    have hd_ge : 16 * A2 w * q ≤ d := by omega
    have hd_4q : 4 * q ≤ d := by nlinarith
    have h1 : 4 * q ≤ 2048 ^ d := by
      have hlt : d < 2 ^ d := lt_two_pow d
      have h2_2048 : 2 ^ d ≤ 2048 ^ d := Nat.pow_le_pow_left (by norm_num) d
      omega
    have h2 : 16 * A2 w * q ≤ 2 ^ i2 := by
      have hlt : i2 < 2 ^ i2 := lt_two_pow i2
      omega
    have h3 : 4 * e * (4 * q) ≤ 2048 ^ i2 := by
      calc 4 * e * (4 * q) ≤ 2048 ^ (m + 2) * 2048 ^ d := Nat.mul_le_mul he h1
        _ = 2048 ^ i2 := by rw [← pow_add, hi2_eq]
    have h4 : 4 * x * (4 * q) ≤ 2048 ^ i2 := by
      calc 4 * x * (4 * q) ≤ 4 * (A2 w * 1024 ^ i2) * (4 * q) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hx)
        _ = (16 * A2 w * q) * 1024 ^ i2 := by ring
        _ ≤ 2 ^ i2 * 1024 ^ i2 := Nat.mul_le_mul_right _ h2
        _ = 2048 ^ i2 := by rw [← mul_pow]; norm_num
    have h5 : 4 * (e + x) * (4 * q) ≤ 2048 ^ j * (4 * q) := by
      calc 4 * (e + x) * (4 * q) = 4 * e * (4 * q) + 4 * x * (4 * q) := by ring
        _ ≤ 2048 ^ i2 + 2048 ^ i2 := Nat.add_le_add h3 h4
        _ = 2 * 2048 ^ i2 := by ring
        _ ≤ 2 * (2 * q * 2048 ^ j) := Nat.mul_le_mul_left 2 h2048_ratio
        _ = 2048 ^ j * (4 * q) := by ring
    exact Nat.le_of_mul_le_mul_right h5 (by omega)
  have hj_ge : i0 w ≤ j := by
    by_contra hj_lt
    have hj_lt' : j < i0 w := not_le.mp hj_lt
    set δ := i2 - j
    have hδ : j + δ = i2 := by omega
    have hδ_le : 2048 ^ δ ≤ 2 * q := hdelta_bound δ hδ
    have hδ_lt : δ < 2048 ^ δ := by
      have h1 : δ < 2 ^ δ := lt_two_pow δ
      have h2 : 2 ^ δ ≤ 2048 ^ δ := Nat.pow_le_pow_left (by norm_num) δ
      omega
    have h16q : 2 * q < 16 * A2 w * q := by nlinarith
    have hδ_big : 2 * q < δ := by omega
    omega
  exact ⟨j, hj_ge, hj_le, hj_hi, hcard_j⟩

/-! ## Additional value-specific steps `(b)–(d)` -/

/-- Step `(b)`: `M_Q w * (D_mul w + 1) < Lambda w` at `w = 4`. -/
theorem ineq_step_b {w : ℕ} (hw : w = 4) : M_Q w * (D_mul w + 1) < Lambda w := by
  subst hw
  rw [M_Q_four]
  unfold D_mul Lambda gamma
  norm_num

/-- Step `(c1)`: `4096 ≤ 3 * Lambda w` at `w = 4`. -/
theorem ineq_step_c_1024 {w : ℕ} (hw : w = 4) : 4096 ≤ 3 * Lambda w := by
  subst hw
  unfold Lambda gamma
  norm_num

/-- Step `(c2)`: `32 * (w - 1) ≤ lo w i` at `w = 4` and `i ≥ i0 w`
(used for planting interval length `≥ 8`). -/
theorem ineq_step_c_plant {w i : ℕ} (hw : w = 4) (hi : i0 w ≤ i) :
    32 * (w - 1) ≤ lo w i := by
  have h := C1_le_lo hw hi
  subst hw
  rw [C1_four] at h
  have : (96 : ℕ) ≤ 2 ^ 100 := by norm_num
  omega

/-- Step `(d)`: `1024 * C1 w = 2 ^ (i0 w + 10)` and `8192 ≤ 2048 ^ (i0 w + 10)`. -/
theorem ineq_step_d (w : ℕ) :
    1024 * C1 w = 2 ^ (i0 w + 10) ∧ 8192 ≤ 2048 ^ (i0 w + 10) := by
  constructor
  · unfold C1
    rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, ← pow_add, add_comm]
  · have h1 : 8192 ≤ 2048 ^ 2 := by norm_num
    have h2 : 2 ≤ i0 w + 10 := by omega
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)

end Erdos881Low.Five

end