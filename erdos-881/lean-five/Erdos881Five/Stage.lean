/-
Copyright 2026 The crx-erdos-881 Authors.
SPDX-License-Identifier: Apache-2.0

Adapted for general `w ≥ 5` from `Erdos881/Core_stage*.lean`
and Section `sec:stage` (Proposition `prop:stage`, `lem:R4`, `lem:cover`) of `lower-orders-proof.tex`.
-/
module

public import Erdos881Five.StagePlant

@[expose] public section

open Finset Erdos881No

namespace Erdos881Low.Five

private lemma stage_above_target {w Q b m L z : ℕ} (hw : w = 4) (hQ0 : 0 < Q)
    (hbQ : b < Q) (hL : L = lo w (m + 1)) (hz_lo : lo w (m + 2) < M_Q w * z) :
    Q * D_mul w * L + b < Q * z := by
  have hMQ_step : M_Q w * (D_mul w + 1) < Lambda w := ineq_step_b hw
  have hL_pos : 0 < L := by rw [hL]; unfold lo Lambda; positivity
  have hmul : M_Q w * ((D_mul w + 1) * L) < M_Q w * z := by
    calc M_Q w * ((D_mul w + 1) * L) = (M_Q w * (D_mul w + 1)) * L := by ring
      _ < Lambda w * L := Nat.mul_lt_mul_of_pos_right hMQ_step hL_pos
      _ = lo w (m + 2) := by
        rw [hL]
        exact (pow_succ' _ _).symm
      _ < M_Q w * z := hz_lo
  have hzD : (D_mul w + 1) * L < z := Nat.lt_of_mul_lt_mul_left hmul
  have hQz : Q * ((D_mul w + 1) * L) < Q * z := Nat.mul_lt_mul_of_pos_left hzD hQ0
  have hbSL : b < Q * L := by
    have := hbQ
    have : Q ≤ Q * L := Nat.le_mul_of_pos_right _ hL_pos
    omega
  have e : Q * ((D_mul w + 1) * L) = Q * D_mul w * L + Q * L := by ring
  omega

/-- Proposition `prop:stage`: one stage step from `s` serving nonzero `b' ∈ s.O`. -/
theorem prop_stage {w T0 : ℕ} (hw : w = 4) {s : State w} (hs : IsState w T0 s)
    {b' : ℕ} (hb' : b' ∈ s.O) (hb'0 : b' ≠ 0) :
    ∃ (n : ℕ) (s' : State w), IsState w T0 s' ∧ s.v ≤ n ∧ s'.b = b' ∧
      s.O ⊆ s'.O ∧ (∀ x ∈ s'.O, x ∉ s.O → s.v < c_star w * x) ∧
      c_star w * n < s'.v ∧
      ¬ IsSum (w + 2) ({x | x ∈ s'.O ∧ x ≤ n} \ {s.b}) n := by
  classical
  have hQ0 : 0 < s.Q := isState_Q_pos hs
  have hQ1 : 1 ≤ s.Q := by omega
  obtain ⟨hd⟩ := stage_heads_data hw hs hb'
  obtain ⟨pre⟩ := stage_pre_data hw hs hd
  obtain ⟨pd⟩ := stage_plant_data hw hs hd pre
  let O_ext := s.O ∪ hd.Heads
  let Xs := (hd.X1_le ∪ pre.X1_gt) ∪ pre.X2
  let S3 := oldU s.Q O_ext (Xs ∪ pd.P)
  have hO_ext0 : 0 ∈ O_ext := mem_union_left _ hs.zero
  let R' := (range hd.Q').erase b'
  have hR'_lt : ∀ r ∈ R', r < hd.Q' := fun r hr => mem_range.mp (erase_subset _ _ hr)
  have hR'_card : #R' = hd.Q' - 1 := by
    rw [card_erase_of_mem (mem_range.mpr hd.hb'Q'), card_range]
  obtain ⟨Tr, Pc', hTr_card, hPc'_card, hTr_props, hTr_rich, hPc'_mem, hTr_B2, hTr_Bsh⟩ :=
    exists_translators S3 pd.hS3_B2 (by have := hd.hQ'; omega : 1 ≤ hd.Q') pre.n_b R' hR'_lt
  let d := 16 * A2 w * hd.Q' + c_star w * pre.n_b + 4 * Tr.sup id + 1
  let i2 := pre.m + 2 + d
  have hi2_st3 : pre.m + 2 + 16 * A2 w * hd.Q' ≤ i2 := by
    change pre.m + 2 + 16 * A2 w * hd.Q' ≤
      pre.m + 2 + (16 * A2 w * hd.Q' + c_star w * pre.n_b + 4 * Tr.sup id + 1)
    omega
  let Old3 := S3 ∪ Tr
  have hOld3_card : 4 * #Old3 ≤ 2048 ^ (pre.m + 2) := by
    have h1 : #Old3 ≤ #S3 + #Tr := card_union_le _ _
    have h2 : #S3 ≤ #O_ext + #hd.X1_le + #pre.X1_gt + #pre.X2 + #pd.P := by
      have ha : #S3 ≤ #O_ext + #(Xs ∪ pd.P) := card_oldU_le _ _ _
      have hb : #(Xs ∪ pd.P) ≤ #hd.X1_le + #pre.X1_gt + #pre.X2 + #pd.P := by
        have h1' := card_union_le Xs pd.P
        have h2' := card_union_le (hd.X1_le ∪ pre.X1_gt) pre.X2
        have h3' := card_union_le hd.X1_le pre.X1_gt
        dsimp only [Xs] at h1' ⊢
        omega
      omega
    have hPT_le : #pd.P + #Tr ≤ 2 ^ (pre.m + 1) := by
      have hT1' : #Tr ≤ 2 * hd.Q' := hTr_card.trans (Nat.mul_le_mul_left 2 (by omega))
      have hP1 := pd.hP_card
      have hT4 := pre.hT4
      omega
    have hSt := ineq_St1_v hw (isState_i0_le hs) pre.hm_ia hs.card hPT_le
    simp only [Nat.mul_assoc 8, Nat.mul_assoc 4] at hSt
    have hx1 := hd.hX1_le_c
    have hx1g := pre.hX1_gt_c
    have hx2 := pre.hX2_c
    have hoext : 2 * #O_ext ≤ 3 * #s.O := hd.hO_ext_ratio
    have h1024 : 1024 ^ hd.m0 ≤ 1024 ^ pre.m :=
      Nat.pow_le_pow_right (by norm_num) (by have := pre.hm_m0; omega)
    have hA : A2 w * 1024 ^ hd.m0 ≤ A2 w * 1024 ^ pre.m := Nat.mul_le_mul_left _ h1024
    omega
  have hC_m2 : C1 w * ((hd.Q' - 1) + 1) ≤ 2 ^ (pre.m + 2) := by
    rw [Nat.sub_add_cancel (by have := hd.hQ'; have := hs.Q_ge; omega)]
    exact pre.hT5.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hm2_i2 : pre.m + 2 ≤ i2 := Nat.le_add_right _ _
  have hPc'_le : #Pc' ≤ hd.Q' - 1 := hPc'_card.trans_eq hR'_card
  obtain ⟨X3, hX3_z, hX3_c, hX3_B2, hX3_Bsh, -, hX3_cov⟩ :=
    prop_low (w := w) (Q := s.Q) (Q' := hd.Q') (b' := b') (ia := pre.m + 2) (ib := i2)
      (σ := hd.Q' - 1) hw hQ1 hd.hcop hd.hQ' hm2_i2 hC_m2 ∅ Old3 ∅ Pc'
      (mem_union_left _ (mem_union_left _ hO_ext0)) hTr_B2
      (fun p hp => by
        obtain ⟨hp1, hp2, hp0, hplt⟩ := hPc'_mem p hp
        exact ⟨hp0, hplt, mem_union_right _ hp1, mem_union_right _ hp2⟩)
      hTr_Bsh (by simp) hPc'_le hOld3_card (by simp) (by simp)
      (FF_empty_G (by omega) ∅ ∅)
  let O' := oldU s.Q Old3 X3
  let v' := s.Q * hi w i2
  have hO'_eq : ∀ x, x ∈ O' ↔
      x ∈ s.O ∨ x ∈ hd.Heads ∨ x ∈ Tr ∨
        ∃ z ∈ hd.X1_le ∪ pre.X1_gt ∪ pre.X2 ∪ pd.P ∪ X3, x = s.Q * z := by
    intro x
    simp only [O', Old3, S3, O_ext, Xs, oldU, mem_union, mem_image]
    grind
  have hi2_pos : 0 < hi w i2 := by unfold hi lo Lambda; positivity
  have hpow_hi : 2 ^ i2 ≤ hi w i2 := by
    have h1 : 2 ^ i2 ≤ lo w i2 := by
      rw [lo_eq_pow]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (by unfold gamma; omega))
    exact h1.trans (lo_mono (Nat.le_succ i2))
  have hTr_small : ∀ x ∈ Tr, 4 * x ≤ v' := fun x hx => by
    have h1 : x ≤ Tr.sup id := le_sup (f := id) hx
    have h2 : i2 < 2 ^ i2 := lt_two_pow i2
    have h3 : hi w i2 ≤ v' := Nat.le_mul_of_pos_left _ hQ0
    omega
  have hz_all_bound : ∀ z ∈ hd.X1_le ∪ pre.X1_gt ∪ pre.X2 ∪ pd.P ∪ X3,
      lo w s.ia < M_Q w * z ∧ z ≤ hi w i2 ∧ Allowed s.Q hd.Q' b' z := by
    intro z hz
    have hMQ1 : 1 ≤ M_Q w := M_Q_pos
    rcases mem_union.mp hz with h1 | hz3
    · rcases mem_union.mp h1 with h2 | hzP
      · rcases mem_union.mp h2 with h3 | hz2
        · rcases mem_union.mp h3 with hle | hgt
          · obtain ⟨ha, hb, hc⟩ := hd.hX1_le_z z hle
            have hle_i2 : hi w hd.m0 ≤ hi w i2 := hi_mono (by have := pre.hm_m0; omega)
            exact ⟨hb, (Nat.le_of_mul_le_mul_left hc M_Q_pos).trans hle_i2, ha⟩
          · obtain ⟨ha, hb, hc⟩ := pre.hX1_gt_z z hgt
            have hlo_ia : lo w s.ia ≤ lo w (hd.m0 + 1) := lo_mono (by have := hd.hia_m0; omega)
            have hle_i2 : hi w pre.m ≤ hi w i2 := hi_mono (by omega)
            exact ⟨hlo_ia.trans_lt hb, (Nat.le_of_mul_le_mul_left hc M_Q_pos).trans hle_i2, ha⟩
        · obtain ⟨ha, hb, hc⟩ := pre.hX2_z z hz2
          have hlo_ia : lo w s.ia ≤ lo w (pre.m + 1) := lo_mono (by have := pre.hm_ia; omega)
          have hle_i2 : hi w (pre.m + 1) ≤ hi w i2 := hi_mono (by omega)
          exact ⟨hlo_ia.trans_lt hb, (Nat.le_of_mul_le_mul_left hc M_Q_pos).trans hle_i2, ha⟩
      · obtain ⟨ha, hb, hc⟩ := pd.hP_bounds z hzP
        have hlo_ia : lo w s.ia ≤ lo w (pre.m + 1) := lo_mono (by have := pre.hm_ia; omega)
        have hMz : z ≤ M_Q w * z := Nat.le_mul_of_pos_left z hMQ1
        have hDL : D_mul w * pre.L ≤ hi w (pre.m + 1) := by
          have hstep := ineq_step_b hw
          have hDLam : D_mul w ≤ Lambda w := by nlinarith
          rw [pre.L_eq, hi_eq_Lambda_lo]
          exact Nat.mul_le_mul_right _ hDLam
        exact ⟨hlo_ia.trans_lt (hb.trans_le hMz),
          (hc.le.trans hDL).trans (hi_mono (by omega)), ha⟩
    · obtain ⟨ha, hb, hc⟩ := hX3_z z hz3
      have hlo_ia : lo w s.ia ≤ lo w (pre.m + 2) := lo_mono (by have := pre.hm_ia; omega)
      exact ⟨hlo_ia.trans_lt hb, Nat.le_of_mul_le_mul_left hc M_Q_pos, ha⟩
  have hcover_upper : ∀ g, s.v < g → g ≤ v' → IsSum (w + 1) (O' : Set ℕ) g := fun g hg hg' => by
    refine stage_lem_cover s hs hw
      hd.Heads hd.X1_le pre.X1_gt pre.X2 pd.P X3 pre.H O' hd.hfn
      (fun x hx => (hO'_eq x).mpr (Or.inl hx))
      (fun h hh => (hO'_eq h).mpr (Or.inr (Or.inl hh)))
      (fun z hz => (hO'_eq (s.Q * z)).mpr (Or.inr (Or.inr (Or.inr ⟨z, by
        rcases mem_union.mp hz with h1 | hz3
        · exact mem_union_left _ (mem_union_left _ h1)
        · exact mem_union_right _ hz3, rfl⟩))))
      (fun z hz => (hO'_eq (s.Q * z)).mpr (Or.inr (Or.inr (Or.inr
        ⟨z, mem_union_left _ (mem_union_right _ hz), rfl⟩))))
      hd.hX1_le_cov pre.hX1_gt_cov pre.hX2_cov hX3_cov pre.hH_mem hd.hh1s hd.hh2s
      hd.hhfn pre.hnb_mod hd.hO_ext_Bsh pd.hP_t1 pd.hP_t1p pd.hP_t2 hg hg'
  have hQ'1 : 1 ≤ hd.Q' := by have := hd.hQ'; have := hs.Q_ge; omega
  obtain ⟨j, hj_ge, hj_lo, hj_hi, hj_card⟩ :=
    ineq_St3 hw hQ1 hQ'1 ((isState_i0_le hs).trans pre.hm_ia) hi2_st3 hOld3_card
      hX3_c
  let s' : State w := ⟨O', v', b', hd.Q', j, Pc'⟩
  have hO'_card : 4 * #O' ≤ 2048 ^ j := by
    exact (Nat.mul_le_mul_left 4 (card_oldU_le s.Q Old3 X3)).trans hj_card
  have hO'_C1 : C1 w ≤ 2 ^ j := (C1_le_nu_iff w j).mpr hj_ge
  have hs' : IsState w T0 s' :=
    { zero := (hO'_eq 0).mpr (Or.inl hs.zero)
      sub := fun x hx => by
        change x ≤ v'
        rcases (hO'_eq x).mp hx with hxO | hxH | hxT | ⟨z, hz, rfl⟩
        · exact (hs.sub x hxO).trans (pre.hv_le_nb.trans (by
            have h1 : c_star w * pre.n_b < d := by dsimp only [d]; omega
            have h2 : 1 ≤ c_star w := by change 0 < D_E w * Lambda w; unfold D_E Lambda; positivity
            have h3 : pre.n_b ≤ c_star w * pre.n_b := Nat.le_mul_of_pos_left _ h2
            have h4 : d ≤ i2 := by dsimp only [i2]; omega
            have h5 : i2 < 2 ^ i2 := lt_two_pow i2
            have h6 : hi w i2 ≤ v' := Nat.le_mul_of_pos_left _ hQ0
            omega))
        · have hxL : x ≤ hd.hmax := hd.hO_ext_le_hmax x (mem_union_right _ hxH)
          have hT3 : 8 * (w + 2) * hd.hmax ≤ pre.L := pre.hT3_L
          have hL_hi : pre.L ≤ hi w i2 := by rw [pre.L_eq]; exact lo_mono (by omega : pre.m + 1 ≤ i2 + 1)
          have hhi_v : hi w i2 ≤ v' := Nat.le_mul_of_pos_left _ hQ0
          nlinarith
        · have := hTr_small x hxT; omega
        · exact Nat.mul_le_mul_left s.Q (hz_all_bound z hz).2.1
      b2 := hX3_B2
      bsh := hX3_Bsh
      cover := fun g hgT hgv => by
        rcases le_or_gt g s.v with hle | hgt
        · exact (hs.cover g hgT hle).mono (coe_subset.mpr fun x hx => (hO'_eq x).mpr (Or.inl hx))
        · exact hcover_upper g hgt hgv
      b_mem := (hO'_eq b').mpr (Or.inl hb')
      b_pos := Nat.pos_of_ne_zero hb'0
      b_lt := hd.hb'Q'
      b_class := fun x hx hmod => by
        rcases (hO'_eq x).mp hx with hxO | hxH | hxT | ⟨z, hz, rfl⟩
        · have hxQ : x < hd.Q' := (hs.sub x hxO).trans_lt hd.hvQ'
          have hm : x % hd.Q' = b' % hd.Q' := hmod
          rwa [Nat.mod_eq_of_lt hxQ, Nat.mod_eq_of_lt hd.hb'Q'] at hm
        · exfalso
          have hm : x % hd.Q' = b' % hd.Q' := hmod
          rw [Nat.mod_eq_of_lt hd.hb'Q'] at hm
          exact (hd.hHeads_p x hxH).2.2.1 hm
        · exfalso
          have hm : x % hd.Q' = b' % hd.Q' := hmod
          rw [Nat.mod_eq_of_lt hd.hb'Q'] at hm
          have hmem := (hTr_props x hxT).2
          rw [hm] at hmem
          exact (mem_erase.mp hmem).1 rfl
        · exact absurd hmod (hz_all_bound z hz).2.2
      pc_mem := fun p hp => by
        obtain ⟨h1, h2, h3, h4⟩ := hPc'_mem p hp
        exact ⟨h3, h4, (hO'_eq p.1).mpr (Or.inr (Or.inr (Or.inl h1))),
          (hO'_eq p.2).mpr (Or.inr (Or.inr (Or.inl h2)))⟩
      pc_small := fun p hp => by
        obtain ⟨h1, h2, -, -⟩ := hPc'_mem p hp
        exact ⟨hTr_small p.1 h1, hTr_small p.2 h2⟩
      pc_rich := fun r hr hrb => by
        have hrR' : r ∈ R' := mem_erase.mpr ⟨hrb, mem_range.mpr hr⟩
        obtain ⟨c, hc, c', hc', hc0, hcc', hcr, hc'r, hpc⟩ := hTr_rich r hrR'
        exact ⟨(c, c'), hpc, hcr, hc'r⟩
      pc_card := hPc'_le
      Q_ge := hd.hQ'
      lo_le := by simpa only [s', v', Nat.mul_assoc] using hj_lo
      v_le := by simpa only [s', v', Nat.mul_assoc] using hj_hi
      card := hO'_card
      C1_le := hO'_C1 }
  refine ⟨pre.n_b, s', hs', pre.hv_le_nb, rfl, fun x hx => (hO'_eq x).mpr (Or.inl hx), ?_, ?_, ?_⟩
  · intro x hx hxO
    have hcs1 : 1 ≤ c_star w := by change 0 < D_E w * Lambda w; unfold D_E Lambda; positivity
    rcases (hO'_eq x).mp hx with h1 | hxH | hxT | ⟨z, hz, rfl⟩
    · exact absurd h1 hxO
    · have h6v : 6 * (w * s.Q * hi w hd.m0) < x := (hd.hHeads_p x hxH).2.2.2.1
      have hlow := (isState_v_le_hi hs).trans (Nat.mul_le_mul_left (2 * s.Q) (hi_mono hd.hia_m0))
      have hfac := Nat.mul_le_mul_right (s.Q * hi w hd.m0) (show 2 ≤ 6 * w by omega)
      rw [Nat.mul_assoc] at hlow
      simp only [Nat.mul_assoc] at h6v hfac
      exact ((hlow.trans hfac).trans_lt h6v).trans_le (Nat.le_mul_of_pos_left x hcs1)
    · exact (pre.hv_le_nb.trans_lt (hTr_props x hxT).1).trans_le (Nat.le_mul_of_pos_left x hcs1)
    · have hz_lo := (hz_all_bound z hz).1
      have hDE : c_star w = 2 * M_Q w * Lambda w := by
        unfold c_star
        rw [D_E_eq_two_mul_M_Q (by omega : 1 ≤ w)]
      have hv2 : s.v ≤ 2 * Lambda w * s.Q * lo w s.ia := by
        have := hs.v_le
        simp only [Nat.mul_assoc] at this ⊢
        omega
      have hmul : 2 * Lambda w * s.Q * lo w s.ia < 2 * Lambda w * s.Q * (M_Q w * z) := by
        have hpos : 0 < 2 * Lambda w * s.Q := by unfold Lambda; positivity
        exact Nat.mul_lt_mul_of_pos_left hz_lo hpos
      have e : c_star w * (s.Q * z) = 2 * Lambda w * s.Q * (M_Q w * z) := by
        rw [hDE]; ring
      omega
  · change c_star w * pre.n_b < v'
    have h1 : c_star w * pre.n_b < d := by dsimp only [d]; omega
    have h2 : d ≤ i2 := by dsimp only [i2]; omega
    have h3 : i2 < 2 ^ i2 := lt_two_pow i2
    have h4 : hi w i2 ≤ v' := Nat.le_mul_of_pos_left _ hQ0
    omega
  · refine fun hsum => pd.hS3_no (hsum.mono fun x hx => ?_)
    obtain ⟨⟨hxO', hxnb⟩, hxb⟩ := hx
    refine ⟨mem_coe.mpr ?_, hxb⟩
    rcases mem_union.mp hxO' with hOld3 | hX3
    · rcases mem_union.mp hOld3 with hS3 | hTr
      · exact hS3
      · exfalso
        have := (hTr_props x hTr).1
        omega
    · exfalso
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hX3
      have hz_lo := (hX3_z z hz).2.1
      exact (stage_above_target hw hQ0 hs.b_lt pre.L_eq hz_lo).not_ge (pre.hnb_eq ▸ hxnb)

end Erdos881Low.Five

end
