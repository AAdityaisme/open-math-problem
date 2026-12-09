/-
Copyright 2026 The crx-erdos-881 Authors.
SPDX-License-Identifier: Apache-2.0

Adapted for general `w ≥ 5` from `Erdos881/Core_stage*.lean`
and Section `sec:stage` (Proposition `prop:stage`, `lem:R4`, `lem:cover`) of `lower-orders-proof.tex`.
-/
module

public import Erdos881Five.StageHeads

@[expose] public section

open Finset Erdos881No

namespace Erdos881Low.Five

structure StagePreData (w T0 : ℕ) (s : State w) (b' : ℕ) (hd : StageHeadsData w T0 s b') where
  m : ℕ
  L : ℕ
  n_b : ℕ
  H : Finset ℕ
  Ts : Finset ℕ
  X1_gt : Finset ℕ
  X2 : Finset ℕ
  hm_m0 : hd.m0 + 1 ≤ m
  hm_ia : s.ia ≤ m
  L_eq : L = lo w (m + 1)
  hnb_eq : n_b = s.Q * D_mul w * L + s.b
  hnb_mod : n_b % s.Q = s.b
  hv_le_nb : s.v ≤ n_b
  hT1 : C1 w * ((1 + #(s.O ∪ hd.Heads)) ^ (w + 2) * (1 + (#(s.O ∪ hd.Heads) + #(s.O ∪ hd.Heads) ^ 2)) ^ w) ≤
    2 ^ (m + 1)
  hT3_L : 8 * (w + 2) * hd.hmax ≤ L
  hT4 : (w - 1) * (#(s.O ∪ hd.Heads) + #(s.O ∪ hd.Heads) ^ 2) + 2 * hd.Q' ≤ 2 ^ (m + 1)
  hT5 : C1 w * hd.Q' ≤ 2 ^ (m + 1)
  hH_mem : ∀ y, y ∈ H ↔ ∃ c1 ∈ s.O ∪ hd.Heads, ∃ c2 ∈ s.O ∪ hd.Heads,
    c1 ≠ s.b ∧ c2 ≠ s.b ∧ s.Q * y + c1 + c2 = n_b
  hX1_gt_z : ∀ z ∈ X1_gt, Allowed s.Q hd.Q' b' z ∧ lo w (hd.m0 + 1) < M_Q w * z ∧
    M_Q w * z ≤ M_Q w * hi w m
  hX1_gt_c : #X1_gt ≤ A2 w * 1024 ^ m
  hX1_gt_cov : ∀ u, lo w (hd.m0 + 1) ≤ u → u ≤ hi w m → IsSum w (X1_gt : Set ℕ) u
  hX2_z : ∀ z ∈ X2, Allowed s.Q hd.Q' b' z ∧ lo w (m + 1) < M_Q w * z ∧
    M_Q w * z ≤ M_Q w * hi w (m + 1)
  hX2_c : #X2 ≤ A1 w * 1024 ^ (m + 1)
  hX2_cov : ∀ u, lo w (m + 1) ≤ u → u ≤ hi w (m + 1) → u ∉ H → IsSum w (X2 : Set ℕ) u
  hS2_B2 : B2 ((oldU s.Q (s.O ∪ hd.Heads) ((hd.X1_le ∪ X1_gt) ∪ X2) : Finset ℕ) : Set ℕ)
  hXs_c : #((hd.X1_le ∪ X1_gt) ∪ X2) ≤ A2 w * K (m + 1)
  hFF_2 : FF w H (Ts ∪ hd.F) ((hd.X1_le ∪ X1_gt) ∪ X2)
  hTs_mem : ∀ (y : ℕ) (Γ : Multiset ℕ), Γ.card ≤ w + 2 → (∀ c ∈ Γ, c ∈ s.O ∪ hd.Heads) →
    s.Q * y + Γ.sum = n_b → y ∈ Ts
  hnot_nb : ¬ IsSum (w + 2)
    (((oldU s.Q (s.O ∪ hd.Heads) ((hd.X1_le ∪ X1_gt) ∪ X2) : Finset ℕ) : Set ℕ) \ {s.b}) n_b

theorem stage_pre_data {w T0 : ℕ} (hw : w = 4) {s : State w}
    (hs : IsState w T0 s) {b' : ℕ} (hd : StageHeadsData w T0 s b') :
    Nonempty (StagePreData w T0 s b' hd) := by
  classical
  have hQ0 : 0 < s.Q := isState_Q_pos hs
  have hQ1 : 1 ≤ s.Q := by omega
  let O_ext := s.O ∪ hd.Heads
  have hO_ext0 : 0 ∈ O_ext := mem_union_left _ hs.zero
  let T1 := C1 w * ((1 + #O_ext) ^ (w + 2) * (1 + (#O_ext + #O_ext ^ 2)) ^ w)
  let T2 := C1 w * (#O_ext ^ (w + 2) + #O_ext ^ 5 + 1)
  let T3 := 8 * (w + 2) * hd.hmax
  let T4 := (w - 1) * (#O_ext + #O_ext ^ 2) + 2 * hd.Q'
  let T5 := C1 w * hd.Q'
  let M_req := max T1 (max T2 (max T3 (max T4 T5)))
  let m := hd.m0 + 1 + Nat.clog 2 M_req
  have hm_m0 : hd.m0 + 1 ≤ m := by omega
  have hm_ia : s.ia ≤ m := by have := hd.hia_m0; omega
  have hm_pow : M_req ≤ 2 ^ (m + 1) := by
    have h1 : M_req ≤ 2 ^ Nat.clog 2 M_req := Nat.le_pow_clog (by norm_num) M_req
    have h2 : Nat.clog 2 M_req ≤ m + 1 := by omega
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
  have hT1 : T1 ≤ 2 ^ (m + 1) := (le_max_left _ _).trans hm_pow
  have hT2 : T2 ≤ 2 ^ (m + 1) := ((le_max_left _ _).trans (le_max_right _ _)).trans hm_pow
  have hT3 : T3 ≤ 2 ^ (m + 1) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hm_pow
  have hT4 : T4 ≤ 2 ^ (m + 1) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hm_pow
  have hT5 : T5 ≤ 2 ^ (m + 1) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hm_pow
  let L := lo w (m + 1)
  have h2m1_L : 2 ^ (m + 1) ≤ L := by
    dsimp only [L]
    rw [lo_eq_pow]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (by unfold gamma; omega))
  have hT3_L : 8 * (w + 2) * hd.hmax ≤ L := hT3.trans h2m1_L
  have hD64 : 64 ≤ D_mul w := le_max_left _ _
  let n_b := s.Q * D_mul w * L + s.b
  have hnb_mod : n_b % s.Q = s.b := by
    dsimp only [n_b]
    rw [Nat.mul_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hs.b_lt]
  have hnb_big : (w + 2) * hd.hmax < n_b := by
    have h1 : (w + 2) * hd.hmax ≤ L := by nlinarith
    have h3 : 2 * L ≤ s.Q * D_mul w * L := by
      calc 2 * L ≤ D_mul w * L := Nat.mul_le_mul_right _ (by omega)
        _ ≤ s.Q * (D_mul w * L) := Nat.le_mul_of_pos_left _ hQ0
        _ = s.Q * D_mul w * L := by ring
    have := hs.b_pos
    dsimp only [n_b]
    omega
  have hv_le_nb : s.v ≤ n_b := hd.hv_lt_hmax.le.trans (by
    have h1 : hd.hmax ≤ (w + 2) * hd.hmax := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans hnb_big.le)
  obtain ⟨H, hH_card, hH_mem⟩ := stage_H_exists hQ0 (n := n_b) (b := s.b) O_ext
  obtain ⟨Ts, hTs_card, hTs_mem, hTs_wit⟩ := stage_T_exists (w := w) hQ0 (n := n_b) O_ext hO_ext0
  have hB0_card : 4 * #(oldU s.Q O_ext hd.X1_le) ≤ 2048 ^ (hd.m0 + 1) := by
    have h1 : #(oldU s.Q O_ext hd.X1_le) ≤ #O_ext + #hd.X1_le := card_oldU_le _ _ _
    have hSt := ineq_St1_iii hw (isState_i0_le hs) hd.hia_m0 hs.card
    rw [Nat.mul_assoc 4] at hSt
    have hx := hd.hX1_le_c
    have hr : 2 * #O_ext ≤ 3 * #s.O := hd.hO_ext_ratio
    omega
  obtain ⟨X1_gt, hX1_gt_z, hX1_gt_c, hX1_gt_B2, -, hFF_X1, hX1_gt_cov⟩ :=
    prop_low (w := w) (Q := s.Q) (Q' := hd.Q') (b' := b') (ia := hd.m0 + 1) (ib := m)
      (σ := #hd.F) hw hQ1 hd.hcop hd.hQ' hm_m0 hd.hm0_F hd.F (oldU s.Q O_ext hd.X1_le) hd.X1_le ∅
      (mem_union_left _ hO_ext0) hd.hB2_ext_le (by simp) (by simp only [coe_empty]; exact bsh_empty _)
      le_rfl (by simp) hB0_card (fun g hg => mem_union_right _ (mem_image_of_mem _ hg))
      (by simpa using hd.hX1_le_c)
      hd.hFF_F_le
  let X1 := hd.X1_le ∪ X1_gt
  have hX1_B2 : B2 ((oldU s.Q O_ext X1 : Finset ℕ) : Set ℕ) := by
    dsimp only [X1]
    rw [oldU_union]
    exact hX1_gt_B2
  have hX1_le_L : ∀ z ∈ X1, z ≤ L := fun z hz => by
    rcases mem_union.mp hz with hz1 | hz2
    · exact (hd.hX1_le_hi z hz1).trans (hi_mono (by omega))
    · exact (Nat.le_of_mul_le_mul_left (hX1_gt_z z hz2).2.2 M_Q_pos).trans (by rfl)
  have hHTs_gt : ∀ y ∈ H ∪ Ts, w * L < y := fun y hy => by
    have hQy : n_b - (w + 2) * hd.hmax ≤ s.Q * y := by
      rcases mem_union.mp hy with hyH | hyT
      · obtain ⟨c1, hc1, c2, hc2, -, -, heq⟩ := (hH_mem y).mp hyH
        have hc1m := hd.hO_ext_le_hmax c1 hc1
        have hc2m := hd.hO_ext_le_hmax c2 hc2
        have h2w : 2 * hd.hmax ≤ (w + 2) * hd.hmax := Nat.mul_le_mul_right _ (by omega)
        omega
      · obtain ⟨t, ht, heq⟩ := hTs_wit y hyT
        have hsum_le : ∑ r, t r ≤ (w + 2) * hd.hmax := by
          calc ∑ r, t r ≤ ∑ _r : Fin (w + 2), hd.hmax :=
                sum_le_sum fun r _ => hd.hO_ext_le_hmax _ (ht r)
            _ = (w + 2) * hd.hmax := by simp
        omega
    have h8_le : (w + 2) * hd.hmax ≤ s.Q * L := by
      have h1 : (w + 2) * hd.hmax ≤ L := by nlinarith
      exact h1.trans (Nat.le_mul_of_pos_left _ hQ0)
    have hlt : s.Q * (w * L) < s.Q * y := by
      have hmul : s.Q * (w * L) + s.Q * L < s.Q * D_mul w * L := by
        have h1 : w + 2 ≤ D_mul w := le_trans (by omega : w + 2 ≤ 2 * w + 4) (le_max_right _ _)
        calc s.Q * (w * L) + s.Q * L = s.Q * ((w + 1) * L) := by ring
          _ < s.Q * (D_mul w * L) := by
              have hL0 : 0 < L := by unfold L lo Lambda; positivity
              exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by omega) hL0) hQ0
          _ = s.Q * D_mul w * L := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hFF_X1_all : FF w H (Ts ∪ hd.F) X1 := by
    intro u hu
    have hsub := hFF_X1 u hu
    have husum : u.sum ≤ u.card * L := by
      have h := Multiset.sum_le_card_nsmul u L fun z hz => hX1_le_L z (hu z hz)
      rwa [smul_eq_mul] at h
    refine ⟨fun hu0 huc => ?_, fun huc => ?_⟩
    · intro hy
      rcases mem_union.mp hy with hyT | hyF
      · have hgt := hHTs_gt u.sum (mem_union_right _ hyT)
        have h1 : u.card * L ≤ w * L := Nat.mul_le_mul_right L huc.le
        omega
      · exact hsub.1 hu0 huc hyF
    · intro hyH
      have hgt := hHTs_gt u.sum (mem_union_left _ hyH)
      rw [huc] at husum
      omega
  have hX1_c : #X1 ≤ 2 * A2 w * 1024 ^ m := by
    have hu := card_union_le hd.X1_le X1_gt
    have h1024 : 1024 ^ hd.m0 ≤ 1024 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hx := hd.hX1_le_c
    have h1 : A2 w * 1024 ^ hd.m0 ≤ A2 w * 1024 ^ m := Nat.mul_le_mul_left _ h1024
    dsimp only [X1]
    rw [Nat.mul_assoc]
    omega
  have hX1_lev : #X1 ≤ A1 w * K (m + 1) := by
    rw [K_eq_1024_pow, pow_succ']
    have e : 2 * A2 w * 1024 ^ m = 4 * A1 w * 1024 ^ m := by unfold A2; ring
    have h4 : 4 ≤ 1024 := by norm_num
    nlinarith
  have hOld_m1 : 2 * #(oldU s.Q O_ext X1) ≤ (nu (m + 1)) ^ 11 := by
    rw [nu_pow_11_eq_2048_pow]
    have h1 := card_oldU_le s.Q O_ext X1
    have hSt := ineq_St1_iv hw (isState_i0_le hs) hm_ia hs.card
    rw [Nat.mul_assoc 4] at hSt
    rw [Nat.mul_assoc 2] at hX1_c
    have hr : 2 * #O_ext ≤ 3 * #s.O := hd.hO_ext_ratio
    omega
  let sig2 := #O_ext ^ (w + 2) + #O_ext ^ 5
  have hC_m1 : C1 w * (sig2 + 1) ≤ nu (m + 1) := hT2
  have hH_sig : #H ≤ sig2 := by
    have hO1 : 1 ≤ #O_ext := hQ1.trans hd.hO_ext_geQ
    have h2w : #O_ext ^ 2 ≤ #O_ext ^ (w + 2) := Nat.pow_le_pow_right hO1 (by omega)
    exact hH_card.trans (h2w.trans (Nat.le_add_right _ _))
  have hTF_sig : #(Ts ∪ hd.F) ≤ sig2 :=
    (card_union_le Ts hd.F).trans (Nat.add_le_add hTs_card hd.hF_card)
  obtain ⟨X2, hX2_z, hX2_c, hX2_B2, -, hFF_2, hX2_cov⟩ :=
    prop_lev (w := w) (Q := s.Q) (Q' := hd.Q') (b' := b') (i := m + 1) (σ := sig2)
      hw hQ1 hd.hcop hd.hQ' hC_m1 H (Ts ∪ hd.F) (oldU s.Q O_ext X1) X1 ∅
      (mem_union_left _ hO_ext0) hX1_B2 (by simp) (by simp only [coe_empty]; exact bsh_empty _) hH_sig hTF_sig (by simp)
      hOld_m1 (fun g hg => mem_union_right _ (mem_image_of_mem _ hg)) hX1_lev hFF_X1_all
  let Xs := X1 ∪ X2
  let S2 := oldU s.Q O_ext Xs
  have hS2_B2 : B2 (S2 : Set ℕ) := by
    dsimp only [S2, Xs]
    rw [oldU_union]
    exact hX2_B2
  have hXs_c : #Xs ≤ A2 w * K (m + 1) := by
    rw [K_eq_1024_pow, pow_succ']
    rw [K_eq_1024_pow] at hX2_c
    have hu := card_union_le X1 X2
    change #(X1 ∪ X2) ≤ _
    rw [pow_succ' 1024] at hX2_c
    unfold A2 at hX1_c ⊢
    nlinarith only [hu, hX1_c, hX2_c]
  have hnot_nb : ¬ IsSum (w + 2) ((S2 : Set ℕ) \ {s.b}) n_b := by
    refine stage_lem_trap (w := w) (Q := s.Q) (b := s.b) (n := n_b) (hmax := hd.hmax)
      hs.b_pos hs.b_lt O_ext Xs H (Ts ∪ hd.F) hnb_mod hd.hO_ext_le_hmax hd.hO_ext_uniq hnb_big
      hFF_2 (fun y c1 hc1 c2 hc2 hb1 hb2 heq => (hH_mem y).mpr ⟨c1, hc1, c2, hc2, hb1, hb2, heq⟩)
      (fun y Γ hcard hΓ heq => mem_union_left _ (hTs_mem y Γ hcard hΓ heq))
  refine ⟨?_⟩
  exact
    { m := m
      L := L
      n_b := n_b
      H := H
      Ts := Ts
      X1_gt := X1_gt
      X2 := X2
      hm_m0 := hm_m0
      hm_ia := hm_ia
      L_eq := rfl
      hnb_eq := rfl
      hnb_mod := hnb_mod
      hv_le_nb := hv_le_nb
      hT1 := hT1
      hT3_L := hT3_L
      hT4 := hT4
      hT5 := hT5
      hH_mem := hH_mem
      hX1_gt_z := hX1_gt_z
      hX1_gt_c := hX1_gt_c
      hX1_gt_cov := hX1_gt_cov
      hX2_z := hX2_z
      hX2_c := by simpa [K_eq_1024_pow] using hX2_c
      hX2_cov := hX2_cov
      hS2_B2 := hS2_B2
      hXs_c := hXs_c
      hFF_2 := hFF_2
      hTs_mem := hTs_mem
      hnot_nb := hnot_nb }

end Erdos881Low.Five

end
