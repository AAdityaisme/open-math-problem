/-
Copyright 2026 The crx-erdos-881 Authors.
SPDX-License-Identifier: Apache-2.0

Adapted for general `w ≥ 5` from `Erdos881/Core17.lean`, `Erdos881/Core_PLANT_p2.lean`,
`Erdos881/Core_PLANT_p3core.lean`, `Erdos881/Core_stageD.lean`, and Appendix `rem:const` of
`lower-orders-proof.tex`.
-/
module

public import Erdos881Low.Params

/-!
# Remaining numerical inequalities for `w ≥ 5` (Appendix `rem:const`)

This module proves inequalities `(N7)`, `(N8)`, `(St1)(iii)–(vi)`, `(St2)`, `(St3)`, and
steps `(b)–(d)` from Appendix `rem:const` of `lower-orders-proof.tex`, for all `w ≥ 5`.
-/

@[expose] public section

namespace Erdos881Low

/-! ## Planting inequalities `(N7)` and `(N8)` -/

/-- `(N7)`: `64 * (w - 1) * (o + x + (w - 1) * kap + 1)^4 ≤ lo w i`. -/
theorem ineq_N7 {w i o x kap : ℕ} (hw : 5 ≤ w)
    (hC : C1 w * ((1 + o) ^ (w + 2) * (1 + kap) ^ w) ≤ nu i)
    (hx : x ≤ A2 w * K i) :
    64 * (w - 1) * (o + x + (w - 1) * kap + 1) ^ 4 ≤ lo w i := by
  have hprod_pos : 1 ≤ (1 + o) ^ (w + 2) * (1 + kap) ^ w :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hC1 : C1 w ≤ nu i := (Nat.le_mul_of_pos_right (C1 w) hprod_pos).trans hC
  have hi_ge : i0 w ≤ i := (C1_le_nu_iff w i).mp hC1
  have hC1_pos : 1 ≤ C1 w := by unfold C1; exact Nat.one_le_two_pow
  have hprod_le : (1 + o) ^ (w + 2) * (1 + kap) ^ w ≤ nu i :=
    (Nat.le_mul_of_pos_left _ hC1_pos).trans hC
  have ho_nu : o ≤ nu i := by
    have h1 : 1 + o ≤ (1 + o) ^ (w + 2) := Nat.le_self_pow (by omega) _
    have h2 : (1 + o) ^ (w + 2) ≤ (1 + o) ^ (w + 2) * (1 + kap) ^ w :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    exact (Nat.le_add_left o 1).trans (h1.trans (h2.trans hprod_le))
  have hkap_nu : kap ≤ nu i := by
    have h1 : 1 + kap ≤ (1 + kap) ^ w := Nat.le_self_pow (by omega) _
    have h2 : (1 + kap) ^ w ≤ (1 + o) ^ (w + 2) * (1 + kap) ^ w :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    exact (Nat.le_add_left kap 1).trans (h1.trans (h2.trans hprod_le))
  have hnu_K : nu i ≤ K i := by
    rw [K_eq_nu_pow]
    exact Nat.le_self_pow (by norm_num) _
  have hK_pos : 1 ≤ K i := K_pos i
  have ho_K : o ≤ K i := ho_nu.trans hnu_K
  have hkap_K : kap ≤ K i := hkap_nu.trans hnu_K
  have hsum : o + x + (w - 1) * kap + 1 ≤ 16 * w ^ 2 * K i := by
    have h1 : (w - 1) * kap ≤ (w - 1) * K i := Nat.mul_le_mul_left _ hkap_K
    have h2 : o + x + (w - 1) * kap + 1 ≤ (w + A2 w + 1) * K i := by
      calc o + x + (w - 1) * kap + 1
          ≤ K i + A2 w * K i + (w - 1) * K i + K i := by omega
        _ = (w + A2 w + 1) * K i := by
            have : (w - 1) * K i + K i = w * K i := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ w)]
            linarith
    have h3 : w + A2 w + 1 ≤ 16 * w ^ 2 := by
      unfold A2
      rw [A1_eq (by omega : 1 ≤ w)]
      zify [show 1 ≤ 8 * w by omega]
      nlinarith
    exact h2.trans (Nat.mul_le_mul_right _ h3)
  have hpow4 : (o + x + (w - 1) * kap + 1) ^ 4 ≤ 16 ^ 4 * w ^ 8 * (nu i) ^ 32 := by
    calc (o + x + (w - 1) * kap + 1) ^ 4
        ≤ (16 * w ^ 2 * K i) ^ 4 := Nat.pow_le_pow_left hsum 4
      _ = 16 ^ 4 * w ^ 8 * (nu i) ^ 32 := by rw [K_eq_nu_pow]; ring
  have hcoeff : 64 * (w - 1) * 16 ^ 4 * w ^ 8 < C1 w := by
    have hw2 : w < 2 ^ w := lt_two_pow w
    have h9 : w ^ 9 < (2 ^ w) ^ 9 := Nat.pow_lt_pow_left hw2 (by norm_num)
    have h1 : 64 * (w - 1) * 16 ^ 4 * w ^ 8 < 2 ^ 22 * w ^ 9 := by
      have hw1 : w - 1 < w := by omega
      have hpos : 0 < 64 * 16 ^ 4 * w ^ 8 := by positivity
      calc 64 * (w - 1) * 16 ^ 4 * w ^ 8
          = (w - 1) * (64 * 16 ^ 4 * w ^ 8) := by ring
        _ < w * (64 * 16 ^ 4 * w ^ 8) := Nat.mul_lt_mul_of_pos_right hw1 hpos
        _ = 2 ^ 22 * w ^ 9 := by ring
    have h2 : 2 ^ 22 * w ^ 9 < 2 ^ (22 + 9 * w) := by
      calc 2 ^ 22 * w ^ 9 < 2 ^ 22 * (2 ^ w) ^ 9 := Nat.mul_lt_mul_of_pos_left h9 (by positivity)
        _ = 2 ^ (22 + 9 * w) := by rw [← pow_mul, ← pow_add]; ring_nf
    have hle : 22 + 9 * w ≤ i0 w := by unfold i0; nlinarith
    have hC1_bound : 2 ^ (22 + 9 * w) ≤ C1 w := Nat.pow_le_pow_right (by norm_num) hle
    omega
  have h33 : (nu i) ^ 33 ≤ lo w i := by
    unfold nu
    rw [lo_eq_pow, ← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hgamma : 38 ≤ gamma w := by unfold gamma; omega
    nlinarith
  calc 64 * (w - 1) * (o + x + (w - 1) * kap + 1) ^ 4
      ≤ 64 * (w - 1) * (16 ^ 4 * w ^ 8 * (nu i) ^ 32) := Nat.mul_le_mul_left _ hpow4
    _ = (64 * (w - 1) * 16 ^ 4 * w ^ 8) * (nu i) ^ 32 := by ring
    _ ≤ C1 w * (nu i) ^ 32 := Nat.mul_le_mul_right _ hcoeff.le
    _ ≤ nu i * (nu i) ^ 32 := Nat.mul_le_mul_right _ hC1
    _ = (nu i) ^ 33 := by ring
    _ ≤ lo w i := h33

/-- `(N8)`: `64 * (w - 1) * ((o + 1)^(w + 2) * (x + 1)^(w - 1) * ((w - 1) * kap + 1)^w) ≤ lo w i`. -/
theorem ineq_N8 {w i o x kap : ℕ} (hw : 5 ≤ w)
    (hC : C1 w * ((1 + o) ^ (w + 2) * (1 + kap) ^ w) ≤ nu i)
    (hx : x ≤ A2 w * K i) :
    64 * (w - 1) * ((o + 1) ^ (w + 2) * (x + 1) ^ (w - 1) * ((w - 1) * kap + 1) ^ w) ≤
      lo w i := by
  have hprod_pos : 1 ≤ (1 + o) ^ (w + 2) * (1 + kap) ^ w :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hC1 : C1 w ≤ nu i := (Nat.le_mul_of_pos_right (C1 w) hprod_pos).trans hC
  have hi_ge : i0 w ≤ i := (C1_le_nu_iff w i).mp hC1
  have hK_pos : 1 ≤ K i := K_pos i
  have hx1 : x + 1 ≤ 16 * w ^ 2 * (nu i) ^ 8 := by
    have h1 : x + 1 ≤ (A2 w + 1) * K i := by
      calc x + 1 ≤ A2 w * K i + K i := by omega
        _ = (A2 w + 1) * K i := by ring
    have h2 : A2 w + 1 ≤ 16 * w ^ 2 := by
      unfold A2
      rw [A1_eq (by omega : 1 ≤ w)]
      zify [show 1 ≤ 8 * w by omega]
      nlinarith
    calc x + 1 ≤ (A2 w + 1) * K i := h1
      _ ≤ 16 * w ^ 2 * K i := Nat.mul_le_mul_right _ h2
      _ = 16 * w ^ 2 * (nu i) ^ 8 := by rw [K_eq_nu_pow]
  have hkap1 : (w - 1) * kap + 1 ≤ (w - 1) * (1 + kap) := by
    have : 1 ≤ w - 1 := by omega
    nlinarith
  have hcoeff : 64 * (w - 1) ^ (w + 1) * (16 * w ^ 2) ^ (w - 1) ≤ C1 w := by
    have hw2 : w < 2 ^ w := lt_two_pow w
    have hlt1 : w - 1 < 2 ^ w := by omega
    have hlt2 : 16 * w ^ 2 < 16 * (2 ^ w) ^ 2 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hw2 (by norm_num)) (by norm_num)
    have hpow1 : (w - 1) ^ (w + 1) < (2 ^ w) ^ (w + 1) :=
      Nat.pow_lt_pow_left hlt1 (by positivity)
    have hpow2 : (16 * w ^ 2) ^ (w - 1) < (16 * (2 ^ w) ^ 2) ^ (w - 1) :=
      Nat.pow_lt_pow_left hlt2 (by omega)
    have hmul : 64 * (w - 1) ^ (w + 1) * (16 * w ^ 2) ^ (w - 1) <
        64 * (2 ^ w) ^ (w + 1) * (16 * (2 ^ w) ^ 2) ^ (w - 1) := by
      exact Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_left hpow1 (by positivity)) hpow2
    have hexp : 64 * (2 ^ w) ^ (w + 1) * (16 * (2 ^ w) ^ 2) ^ (w - 1) =
        2 ^ (3 * w ^ 2 + 3 * w + 2) := by
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num, show (16 : ℕ) = 2 ^ 4 by norm_num, mul_pow]
      simp only [← pow_mul, ← pow_add]
      congr 1
      zify [show 1 ≤ w by omega]
      ring
    have hle : 3 * w ^ 2 + 3 * w + 2 ≤ i0 w := by unfold i0; nlinarith
    have hC1_le : 2 ^ (3 * w ^ 2 + 3 * w + 2) ≤ C1 w := Nat.pow_le_pow_right (by norm_num) hle
    omega
  have hnu_pow : (nu i) ^ (8 * w - 7) ≤ lo w i := by
    unfold nu
    rw [lo_eq_pow, ← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hgamma : 8 * w - 7 ≤ gamma w := by unfold gamma; omega
    nlinarith
  have hC1_pos : 0 < C1 w := by unfold C1; positivity
  have hmain : C1 w * (64 * (w - 1) * ((o + 1) ^ (w + 2) * (x + 1) ^ (w - 1) *
      ((w - 1) * kap + 1) ^ w)) ≤ C1 w * lo w i := by
    calc C1 w * (64 * (w - 1) * ((o + 1) ^ (w + 2) * (x + 1) ^ (w - 1) *
          ((w - 1) * kap + 1) ^ w))
        ≤ C1 w * (64 * (w - 1) * ((1 + o) ^ (w + 2) * (16 * w ^ 2 * (nu i) ^ 8) ^ (w - 1) *
            ((w - 1) * (1 + kap)) ^ w)) := by
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
          rw [Nat.add_comm o 1]
          exact Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx1 _))
            (Nat.pow_le_pow_left hkap1 _)
      _ = (64 * (w - 1) ^ (w + 1) * (16 * w ^ 2) ^ (w - 1)) *
            (C1 w * ((1 + o) ^ (w + 2) * (1 + kap) ^ w)) * ((nu i) ^ 8) ^ (w - 1) := by
          simp only [mul_pow, pow_succ']
          ring
      _ ≤ C1 w * nu i * (nu i) ^ (8 * (w - 1)) := by
          rw [← pow_mul]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hcoeff hC)
      _ = C1 w * (nu i) ^ (8 * w - 7) := by
          rw [mul_assoc, ← pow_succ']
          congr 2
          omega
      _ ≤ C1 w * lo w i := Nat.mul_le_mul_left _ hnu_pow
  exact Nat.le_of_mul_le_mul_left hmain hC1_pos

/-! ## Stage inequalities `(St1)(iii)–(vi)`, `(St2)`, `(St3)` -/

/-- `(St1)(iii)`: `6 * o + 4 * A2 w * 256 ^ m0 ≤ 512 ^ (m0 + 1)`. -/
theorem ineq_St1_iii {w ia m0 o : ℕ} (hw : 5 ≤ w) (hia : i0 w ≤ ia) (hm0 : ia ≤ m0)
    (ho : 4 * o ≤ 512 ^ ia) :
    6 * o + 4 * A2 w * 256 ^ m0 ≤ 512 ^ (m0 + 1) := by
  have hm0_ge : i0 w ≤ m0 := hia.trans hm0
  have h8 : 8 * A2 w ≤ 2 ^ m0 := (eight_A2_le_C1 hw).trans ((C1_le_nu_iff w m0).mpr hm0_ge)
  have h512 : 512 ^ ia ≤ 512 ^ m0 := Nat.pow_le_pow_right (by norm_num) hm0
  have hmul : 8 * A2 w * 256 ^ m0 ≤ 512 ^ m0 := by
    calc 8 * A2 w * 256 ^ m0 ≤ 2 ^ m0 * 256 ^ m0 := Nat.mul_le_mul_right _ h8
      _ = 512 ^ m0 := by rw [← mul_pow]; norm_num
  have ho6 : 6 * o ≤ 2 * 512 ^ m0 := by omega
  have hmul2 : 2 * (4 * A2 w * 256 ^ m0) = 8 * A2 w * 256 ^ m0 := by ring
  rw [pow_succ']
  omega

/-- `(St1)(iv)`: `3 * o + 4 * A2 w * 256 ^ m ≤ 512 ^ (m + 1)`. -/
theorem ineq_St1_iv {w ia m o : ℕ} (hw : 5 ≤ w) (hia : i0 w ≤ ia) (hm : ia ≤ m)
    (ho : 4 * o ≤ 512 ^ ia) :
    3 * o + 4 * A2 w * 256 ^ m ≤ 512 ^ (m + 1) := by
  have h3 := ineq_St1_iii hw hia hm ho
  omega

/-- `(St1)(v)`: `6 * o + 8 * A2 w * 256 ^ m + 4 * A1 w * 256 ^ (m + 1) + 4 * t ≤ 512 ^ (m + 2)`. -/
theorem ineq_St1_v {w ia m o t : ℕ} (hw : 5 ≤ w) (hia : i0 w ≤ ia) (hm : ia ≤ m)
    (ho : 4 * o ≤ 512 ^ ia) (ht : t ≤ 2 ^ (m + 1)) :
    6 * o + 8 * A2 w * 256 ^ m + 4 * A1 w * 256 ^ (m + 1) + 4 * t ≤ 512 ^ (m + 2) := by
  have hm_ge : i0 w ≤ m := hia.trans hm
  have hm1_ge : i0 w ≤ m + 1 := by omega
  have h8m : 8 * A2 w ≤ 2 ^ m := (eight_A2_le_C1 hw).trans ((C1_le_nu_iff w m).mpr hm_ge)
  have h8m1 : 8 * A2 w ≤ 2 ^ (m + 1) := (eight_A2_le_C1 hw).trans ((C1_le_nu_iff w (m + 1)).mpr hm1_ge)
  have h512 : 512 ^ ia ≤ 512 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hterm2 : 8 * A2 w * 256 ^ m ≤ 512 ^ m := by
    calc 8 * A2 w * 256 ^ m ≤ 2 ^ m * 256 ^ m := Nat.mul_le_mul_right _ h8m
      _ = 512 ^ m := by rw [← mul_pow]; norm_num
  have hterm3 : 4 * A1 w * 256 ^ (m + 1) ≤ 512 ^ (m + 1) := by
    have h4A1 : 4 * A1 w ≤ 2 ^ (m + 1) := by unfold A2 at h8m1; omega
    calc 4 * A1 w * 256 ^ (m + 1) ≤ 2 ^ (m + 1) * 256 ^ (m + 1) := Nat.mul_le_mul_right _ h4A1
      _ = 512 ^ (m + 1) := by rw [← mul_pow]; norm_num
  have hterm4 : 4 * t ≤ 512 ^ (m + 1) := by
    have h1 : 4 ≤ 256 ^ (m + 1) :=
      le_trans (by norm_num : 4 ≤ 256 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc 4 * t ≤ 256 ^ (m + 1) * 2 ^ (m + 1) := Nat.mul_le_mul h1 ht
      _ = 512 ^ (m + 1) := by rw [← mul_pow]; norm_num
  have hpow1 : 512 ^ (m + 1) = 512 * 512 ^ m := pow_succ' _ _
  have hpow2 : 512 ^ (m + 2) = 512 * 512 ^ (m + 1) := pow_succ' _ _
  omega

/-- `(St1)(vi)`: `8192 + 4 * A2 w * 256 ^ ib ≤ 512 ^ ib` for `ib ≥ i0 w + 10`. -/
theorem ineq_St1_vi {w ib : ℕ} (hw : 5 ≤ w) (hib : i0 w + 10 ≤ ib) :
    8192 + 4 * A2 w * 256 ^ ib ≤ 512 ^ ib := by
  have hib_ge : i0 w ≤ ib := by omega
  have h8 : 8 * A2 w ≤ 2 ^ ib := (eight_A2_le_C1 hw).trans ((C1_le_nu_iff w ib).mpr hib_ge)
  have hterm2 : 8 * A2 w * 256 ^ ib ≤ 512 ^ ib := by
    calc 8 * A2 w * 256 ^ ib ≤ 2 ^ ib * 256 ^ ib := Nat.mul_le_mul_right _ h8
      _ = 512 ^ ib := by rw [← mul_pow]; norm_num
  have h1 : 16384 ≤ 512 ^ ib := by
    have hle : 2 ≤ ib := by unfold i0 at hib_ge; omega
    calc 16384 ≤ 512 ^ 2 := by norm_num
      _ ≤ 512 ^ ib := Nat.pow_le_pow_right (by norm_num) hle
  have hmul2 : 2 * (4 * A2 w * 256 ^ ib) = 8 * A2 w * 256 ^ ib := by ring
  omega

/-- `(St2)`: `64 * (oe + oe^2) ≤ lo w ia` whenever `1 ≤ o`, `4 * o ≤ 512^ia`, `2 * oe ≤ 3 * o`. -/
theorem ineq_St2 {w ia o oe : ℕ} (hw : 5 ≤ w) (hia : i0 w ≤ ia) (ho1 : 1 ≤ o)
    (ho : 4 * o ≤ 512 ^ ia) (hoe : 2 * oe ≤ 3 * o) :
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
  have h16 : 16 * o ^ 2 ≤ 512 ^ (2 * ia) := by
    calc 16 * o ^ 2 = (4 * o) ^ 2 := by ring
      _ ≤ (512 ^ ia) ^ 2 := Nat.pow_le_pow_left ho 2
      _ = 512 ^ (2 * ia) := by rw [← pow_mul, mul_comm ia 2]
  have h240 : 240 * o ^ 2 ≤ 2 ^ (18 * ia + 4) := by
    calc 240 * o ^ 2 = 15 * (16 * o ^ 2) := by ring
      _ ≤ 16 * (512 ^ (2 * ia)) := by omega
      _ = 2 ^ 4 * (2 ^ 9) ^ (2 * ia) := by norm_num
      _ = 2 ^ (18 * ia + 4) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hpow : 2 ^ (18 * ia + 4) ≤ lo w ia := by
    rw [lo_eq_pow]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hgamma : 38 ≤ gamma w := by unfold gamma; omega
    have hia4 : 4 ≤ ia := by unfold i0 at hia; omega
    nlinarith
  omega

/-- `(St3)`: next-state level `j ≥ i0 w` satisfying `(S7)` and `(S8)`. -/
theorem ineq_St3 {w Q q m i2 e x : ℕ} (hw : 5 ≤ w) (hQ : 1 ≤ Q) (hq : 1 ≤ q)
    (hm : i0 w ≤ m) (hi2 : m + 2 + 16 * A2 w * q ≤ i2)
    (he : 4 * e ≤ 512 ^ (m + 2)) (hx : x ≤ A2 w * 256 ^ i2) :
    ∃ j, i0 w ≤ j ∧ 4 * q * lo w j ≤ 3 * Q * hi w i2 ∧
      3 * Q * hi w i2 ≤ 6 * Lambda w * q * lo w j ∧ 4 * (e + x) ≤ 512 ^ j := by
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
  have hA2 : 390 ≤ A2 w := by
    unfold A2
    rw [A1_eq (by omega : 1 ≤ w)]
    zify [show 1 ≤ 8 * w by omega]
    nlinarith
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
  have hdelta_bound : ∀ δ, j + δ = i2 → 512 ^ δ ≤ 2 * q := by
    intro δ hδ
    have hlo_delta : lo w i2 = (Lambda w) ^ δ * lo w j := by
      unfold lo
      rw [← hδ, pow_add, mul_comm]
    rw [hlo_delta] at hlo_ratio
    have hlam_le : (Lambda w) ^ δ ≤ 2 * q :=
      Nat.le_of_mul_le_mul_right hlo_ratio (by unfold lo Lambda; positivity)
    have h512_lam : 512 ^ δ ≤ (Lambda w) ^ δ := by
      unfold Lambda
      rw [show (512 : ℕ) = 2 ^ 9 by norm_num, ← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right δ (by omega))
    exact h512_lam.trans hlam_le
  have h512_ratio : 512 ^ i2 ≤ 2 * q * 512 ^ j := by
    rcases le_total i2 j with hij | hji
    · exact (Nat.pow_le_pow_right (by norm_num) hij).trans (Nat.le_mul_of_pos_left _ (by omega))
    · obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_le hji
      have h1 := hdelta_bound δ hδ.symm
      rw [hδ, pow_add, mul_comm (512 ^ j) (512 ^ δ)]
      exact Nat.mul_le_mul_right _ h1
  have hcard_j : 4 * (e + x) ≤ 512 ^ j := by
    set d := i2 - (m + 2)
    have hi2_eq : m + 2 + d = i2 := by omega
    have hd_ge : 16 * A2 w * q ≤ d := by omega
    have hd_4q : 4 * q ≤ d := by nlinarith
    have h1 : 4 * q ≤ 512 ^ d := by
      have hlt : d < 2 ^ d := lt_two_pow d
      have h2_512 : 2 ^ d ≤ 512 ^ d := Nat.pow_le_pow_left (by norm_num) d
      omega
    have h2 : 16 * A2 w * q ≤ 2 ^ i2 := by
      have hlt : i2 < 2 ^ i2 := lt_two_pow i2
      omega
    have h3 : 4 * e * (4 * q) ≤ 512 ^ i2 := by
      calc 4 * e * (4 * q) ≤ 512 ^ (m + 2) * 512 ^ d := Nat.mul_le_mul he h1
        _ = 512 ^ i2 := by rw [← pow_add, hi2_eq]
    have h4 : 4 * x * (4 * q) ≤ 512 ^ i2 := by
      calc 4 * x * (4 * q) ≤ 4 * (A2 w * 256 ^ i2) * (4 * q) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hx)
        _ = (16 * A2 w * q) * 256 ^ i2 := by ring
        _ ≤ 2 ^ i2 * 256 ^ i2 := Nat.mul_le_mul_right _ h2
        _ = 512 ^ i2 := by rw [← mul_pow]; norm_num
    have h5 : 4 * (e + x) * (4 * q) ≤ 512 ^ j * (4 * q) := by
      calc 4 * (e + x) * (4 * q) = 4 * e * (4 * q) + 4 * x * (4 * q) := by ring
        _ ≤ 512 ^ i2 + 512 ^ i2 := Nat.add_le_add h3 h4
        _ = 2 * 512 ^ i2 := by ring
        _ ≤ 2 * (2 * q * 512 ^ j) := Nat.mul_le_mul_left 2 h512_ratio
        _ = 512 ^ j * (4 * q) := by ring
    exact Nat.le_of_mul_le_mul_right h5 (by omega)
  have hj_ge : i0 w ≤ j := by
    by_contra hj_lt
    have hj_lt' : j < i0 w := not_le.mp hj_lt
    set δ := i2 - j
    have hδ : j + δ = i2 := by omega
    have hδ_le : 512 ^ δ ≤ 2 * q := hdelta_bound δ hδ
    have hδ_lt : δ < 512 ^ δ := by
      have h1 : δ < 2 ^ δ := lt_two_pow δ
      have h2 : 2 ^ δ ≤ 512 ^ δ := Nat.pow_le_pow_left (by norm_num) δ
      omega
    have h16q : 2 * q < 16 * A2 w * q := by nlinarith
    have hδ_big : 2 * q < δ := by omega
    omega
  exact ⟨j, hj_ge, hj_le, hj_hi, hcard_j⟩

/-! ## Additional value-specific steps `(b)–(d)` -/

/-- Step `(b)`: `M_Q w * (D_mul w + 1) < Lambda w` for `w ≥ 5`. -/
theorem ineq_step_b {w : ℕ} (hw : 5 ≤ w) : M_Q w * (D_mul w + 1) < Lambda w := by
  have hMQ : M_Q w < 2 ^ (w + 3) := by
    have h1 := M_Q_lt_eight_w (by omega : 1 ≤ w)
    have h2 : 8 * w < 8 * 2 ^ w := Nat.mul_lt_mul_of_pos_left (lt_two_pow w) (by norm_num)
    have h3 : 8 * 2 ^ w = 2 ^ (w + 3) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, add_comm]
    omega
  have hD : D_mul w + 1 < 2 ^ (w + 6) := by
    unfold D_mul
    have h2w : 2 * w + 5 < 2 ^ (w + 6) := by
      have hlt : w + 3 < 2 ^ (w + 3) := lt_two_pow (w + 3)
      have hpow : 2 ^ (w + 4) ≤ 2 ^ (w + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hexp : 2 ^ (w + 4) = 2 * 2 ^ (w + 3) := by rw [pow_succ']
      omega
    have h65 : 65 < 2 ^ (w + 6) := by
      calc 65 < 2 ^ 11 := by norm_num
        _ ≤ 2 ^ (w + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rcases le_total 64 (2 * w + 4) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have hmul : M_Q w * (D_mul w + 1) < 2 ^ (w + 3) * 2 ^ (w + 6) :=
    Nat.mul_lt_mul'' hMQ hD
  have hexp : 2 ^ (w + 3) * 2 ^ (w + 6) = 2 ^ (2 * w + 9) := by
    rw [← pow_add]; congr 1; ring
  have hlam : 2 ^ (2 * w + 9) ≤ Lambda w := by
    unfold Lambda gamma
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Step `(c1)`: `4096 ≤ 3 * Lambda w` for `w ≥ 5`. -/
theorem ineq_step_c_1024 {w : ℕ} (hw : 5 ≤ w) : 4096 ≤ 3 * Lambda w := by
  have h : 2 ^ 38 ≤ Lambda w := by
    unfold Lambda gamma
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Step `(c2)`: `32 * (w - 1) ≤ lo w i` for `w ≥ 5` and `i ≥ i0 w`
(used for planting interval length `≥ 8`). -/
theorem ineq_step_c_plant {w i : ℕ} (hw : 5 ≤ w) (hi : i0 w ≤ i) :
    32 * (w - 1) ≤ lo w i := by
  have h1 : 32 * (w - 1) < 2 ^ (w + 5) := by
    have hlt := lt_two_pow w
    have hmul : 32 * (w - 1) < 32 * 2 ^ w := Nat.mul_lt_mul_of_pos_left (by omega) (by norm_num)
    have hexp : 32 * 2 ^ w = 2 ^ (w + 5) := by
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add, add_comm]
    omega
  have h2 : 2 ^ (w + 5) ≤ C1 w := by
    unfold C1
    refine Nat.pow_le_pow_right (by norm_num) ?_
    unfold i0
    nlinarith
  exact h1.le.trans (h2.trans (C1_le_lo hw hi))

/-- Step `(d)`: `1024 * C1 w = 2 ^ (i0 w + 10)` and `8192 ≤ 512 ^ (i0 w + 10)`. -/
theorem ineq_step_d (w : ℕ) :
    1024 * C1 w = 2 ^ (i0 w + 10) ∧ 8192 ≤ 512 ^ (i0 w + 10) := by
  constructor
  · unfold C1
    rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, ← pow_add, add_comm]
  · have h1 : 8192 ≤ 512 ^ 2 := by norm_num
    have h2 : 2 ≤ i0 w + 10 := by omega
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)

end Erdos881Low

end