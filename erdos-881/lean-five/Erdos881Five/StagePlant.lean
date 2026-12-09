/-
Copyright 2026 The crx-erdos-881 Authors.
SPDX-License-Identifier: Apache-2.0

Adapted for general `w ≥ 5` from `Erdos881/Core_stage*.lean`
and Section `sec:stage` (Proposition `prop:stage`, `lem:R4`, `lem:cover`) of `lower-orders-proof.tex`.
-/
module

public import Erdos881Five.StagePre

@[expose] public section

open Finset Erdos881No

namespace Erdos881Low.Five

structure StagePlantData (w T0 : ℕ) (s : State w) (b' : ℕ)
    (hd : StageHeadsData w T0 s b') (pre : StagePreData w T0 s b' hd) where
  P : Finset ℕ
  hP_bounds : ∀ z ∈ P, Allowed s.Q hd.Q' b' z ∧ lo w (pre.m + 1) < z ∧ z < D_mul w * pre.L
  hP_card : #P ≤ (w - 1) * (#(s.O ∪ hd.Heads) + #(s.O ∪ hd.Heads) ^ 2)
  hP_t1 : ∀ c ∈ (s.O ∪ hd.Heads).erase s.b, (c + s.b) % s.Q ≠ 0 →
    ∃ κ, IsSum (w - 1) (P : Set ℕ) κ ∧ s.Q * κ + s.b + c + hd.hfn c = pre.n_b
  hP_t1p : ∀ c ∈ (s.O ∪ hd.Heads).erase s.b, (c + s.b) % s.Q = 0 →
    ∃ κ, IsSum (w - 2) (P : Set ℕ) κ ∧ s.Q * κ + s.b + c + hd.h1s + hd.h2s = pre.n_b
  hP_t2 : ∀ c1 ∈ (s.O ∪ hd.Heads).erase s.b, ∀ c2 ∈ (s.O ∪ hd.Heads).erase s.b,
    (c1 + c2) % s.Q = s.b →
    ∃ κ, IsSum (w - 1) (P : Set ℕ) κ ∧
      s.Q * κ + c1 + c2 + hd.h1s + hd.h2s = pre.n_b + s.b
  hS3_B2 : B2 ((oldU s.Q (s.O ∪ hd.Heads) (((hd.X1_le ∪ pre.X1_gt) ∪ pre.X2) ∪ P) : Finset ℕ) :
    Set ℕ)
  hS3_no : ¬ IsSum (w + 2)
    (((oldU s.Q (s.O ∪ hd.Heads) (((hd.X1_le ∪ pre.X1_gt) ∪ pre.X2) ∪ P) : Finset ℕ) :
      Set ℕ) \ {s.b}) pre.n_b

private lemma plant_interval {Q D L k x y : ℕ} (hQ : 0 < Q) (hD : 0 < D)
    (hx : 2 * x ≤ Q * L) (hy : 2 * y ≤ Q * L)
    (he : Q * k + x = Q * D * L + y) :
    (2 * D - 1) * L ≤ 2 * k ∧ 2 * k ≤ (2 * D + 1) * L := by
  have hD' : 2 * D - 1 + 1 = 2 * D := by omega
  have hlow := congrArg (fun d : ℕ => Q * d * L) hD'
  constructor
  · refine Nat.le_of_mul_le_mul_left ?_ hQ
    nlinarith only [hlow, he, hx, Nat.zero_le y]
  · refine Nat.le_of_mul_le_mul_left ?_ hQ
    nlinarith only [he, hy, Nat.zero_le x]

theorem stage_plant_data {w T0 : ℕ} (hw : w = 4) {s : State w}
    (hs : IsState w T0 s) {b' : ℕ} (hd : StageHeadsData w T0 s b')
    (pre : StagePreData w T0 s b' hd) : Nonempty (StagePlantData w T0 s b' hd pre) := by
  classical
  have hQ0 : 0 < s.Q := isState_Q_pos hs
  have hQ1 : 1 ≤ s.Q := by omega
  let O_ext := s.O ∪ hd.Heads
  let O_ext' := O_ext.erase s.b
  let S2 := oldU s.Q O_ext ((hd.X1_le ∪ pre.X1_gt) ∪ pre.X2)
  let K1 := (O_ext'.filter fun c => (c + s.b) % s.Q ≠ 0).image fun c =>
    (D_mul w * pre.L - (c + hd.hfn c) / s.Q, w - 1)
  let K1p := (O_ext'.filter fun c => (c + s.b) % s.Q = 0).image fun c =>
    (D_mul w * pre.L - (c + hd.h1s + hd.h2s) / s.Q, w - 2)
  let K2 := ((O_ext' ×ˢ O_ext').filter fun p => (p.1 + p.2) % s.Q = s.b).image fun p =>
    ((pre.n_b + s.b - (p.1 + p.2 + hd.h1s + hd.h2s)) / s.Q, w - 1)
  let Kc := K1 ∪ K1p ∪ K2
  have hKc_g : ∀ η ∈ Kc, η.2 = w - 1 ∨ η.2 = w - 2 := fun η hη => by
    rcases mem_union.mp hη with h1 | h2
    · rcases mem_union.mp h1 with ha | hb
      · obtain ⟨_, -, rfl⟩ := mem_image.mp ha; exact Or.inl rfl
      · obtain ⟨_, -, rfl⟩ := mem_image.mp hb; exact Or.inr rfl
    · obtain ⟨_, -, rfl⟩ := mem_image.mp h2; exact Or.inl rfl
  have hKc_bound : #Kc ≤ #O_ext + #O_ext ^ 2 := by
    have hK1_le : #K1 ≤ #(O_ext'.filter fun c => (c + s.b) % s.Q ≠ 0) := card_image_le
    have hK1p_le : #K1p ≤ #(O_ext'.filter fun c => (c + s.b) % s.Q = 0) := card_image_le
    have hpart : #(O_ext'.filter fun c => (c + s.b) % s.Q ≠ 0) +
        #(O_ext'.filter fun c => (c + s.b) % s.Q = 0) = #O_ext' := by
      have h := card_filter_add_card_filter_not (s := O_ext') fun c => (c + s.b) % s.Q = 0
      simpa only [ne_eq] using h.symm ▸ Nat.add_comm _ _
    have hO'_le : #O_ext' ≤ #O_ext := card_erase_le
    have hK2_le : #K2 ≤ #O_ext ^ 2 := by
      refine card_image_le.trans ((card_le_card (filter_subset _ _)).trans ?_)
      rw [card_product, sq]
      exact Nat.mul_le_mul hO'_le hO'_le
    have h1 := card_union_le (K1 ∪ K1p) K2
    have h2 := card_union_le K1 K1p
    dsimp only [Kc]
    omega
  have hKc_card : 64 * #Kc ≤ hd.Q' := by
    have hSt2 : 64 * (#O_ext + #O_ext ^ 2) ≤ lo w s.ia := ineq_St2 hw (isState_i0_le hs) (isState_O_nonempty hs) hs.card hd.hO_ext_ratio
    have h1 : 64 * #Kc ≤ 64 * (#O_ext + #O_ext ^ 2) := Nat.mul_le_mul_left 64 hKc_bound
    have h2 := (isState_lo_le_v hs).trans (Nat.le_mul_of_pos_right s.v hQ0)
    have h3 : hd.Q' = s.v * s.Q + 1 := hd.Q'_eq
    omega
  have hKc_C : C1 w * ((1 + #O_ext) ^ (w + 2) * (1 + #Kc) ^ w) ≤ nu (pre.m + 1) := by
    have hpow : (1 + #Kc) ^ w ≤ (1 + (#O_ext + #O_ext ^ 2)) ^ w :=
      Nat.pow_le_pow_left (by omega) w
    have hmul : (1 + #O_ext) ^ (w + 2) * (1 + #Kc) ^ w ≤
        (1 + #O_ext) ^ (w + 2) * (1 + (#O_ext + #O_ext ^ 2)) ^ w :=
      Nat.mul_le_mul_left _ hpow
    exact (Nat.mul_le_mul_left _ hmul).trans pre.hT1
  have hD64 : 64 ≤ D_mul w := le_max_left _ _
  have hK1_eq : ∀ c ∈ O_ext', (c + s.b) % s.Q ≠ 0 →
      (c + hd.hfn c) ≤ 2 * hd.hmax ∧ s.Q ∣ c + hd.hfn c ∧
      s.Q * (D_mul w * pre.L - (c + hd.hfn c) / s.Q) + s.b + c + hd.hfn c = pre.n_b :=
    fun c hc hcb => by
      obtain ⟨hhfn_mem, hch⟩ := hd.hhfn c hc hcb
      have hc_le := hd.hO_ext_le_hmax c (erase_subset _ _ hc)
      have hh_le := hd.hO_ext_le_hmax (hd.hfn c) (mem_union_right _ hhfn_mem)
      have hdvd : s.Q ∣ c + hd.hfn c := Nat.dvd_of_mod_eq_zero hch
      have hdiv_le : (c + hd.hfn c) / s.Q ≤ D_mul w * pre.L := by
        have h1 : c + hd.hfn c ≤ s.Q * (D_mul w * pre.L) := by
          have h2 : 2 * hd.hmax ≤ pre.L := by have := pre.hT3_L; nlinarith
          have h3 : pre.L ≤ D_mul w * pre.L := Nat.le_mul_of_pos_left pre.L (by omega)
          have h4 : D_mul w * pre.L ≤ s.Q * (D_mul w * pre.L) := Nat.le_mul_of_pos_left _ hQ0
          omega
        exact Nat.div_le_of_le_mul h1
      have e1 := Nat.mul_div_cancel' hdvd
      have e2 : s.Q * (D_mul w * pre.L - (c + hd.hfn c) / s.Q) +
          s.Q * ((c + hd.hfn c) / s.Q) = s.Q * (D_mul w * pre.L) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hdiv_le]
      have e3 : s.Q * (D_mul w * pre.L) = s.Q * D_mul w * pre.L := by ring
      have hnb := pre.hnb_eq
      exact ⟨by omega, hdvd, by omega⟩
  have hK1p_eq : ∀ c ∈ O_ext', (c + s.b) % s.Q = 0 →
      (c + hd.h1s + hd.h2s) ≤ 3 * hd.hmax ∧ s.Q ∣ c + hd.h1s + hd.h2s ∧
      s.Q * (D_mul w * pre.L - (c + hd.h1s + hd.h2s) / s.Q) + s.b + c + hd.h1s + hd.h2s =
        pre.n_b := fun c hc hcb => by
    have hc_le := hd.hO_ext_le_hmax c (erase_subset _ _ hc)
    have hh1_le := hd.hO_ext_le_hmax hd.h1s (mem_union_right _ hd.hh1s)
    have hh2_le := hd.hO_ext_le_hmax hd.h2s (mem_union_right _ hd.hh2s)
    have hch : (c + hd.h1s + hd.h2s) % s.Q = 0 := by
      calc (c + hd.h1s + hd.h2s) % s.Q = (c % s.Q + (hd.h1s + hd.h2s) % s.Q) % s.Q := by
            rw [add_assoc c hd.h1s hd.h2s, Nat.add_mod]
        _ = (c % s.Q + s.b % s.Q) % s.Q := by rw [hd.h12mod, Nat.mod_eq_of_lt hs.b_lt]
        _ = (c + s.b) % s.Q := (Nat.add_mod c s.b s.Q).symm
        _ = 0 := hcb
    have hdvd : s.Q ∣ c + hd.h1s + hd.h2s := Nat.dvd_of_mod_eq_zero hch
    have hdiv_le : (c + hd.h1s + hd.h2s) / s.Q ≤ D_mul w * pre.L := by
      have h1 : c + hd.h1s + hd.h2s ≤ s.Q * (D_mul w * pre.L) := by
        have h2 : 3 * hd.hmax ≤ pre.L := by have := pre.hT3_L; nlinarith
        have h3 : pre.L ≤ D_mul w * pre.L := Nat.le_mul_of_pos_left pre.L (by omega)
        have h4 : D_mul w * pre.L ≤ s.Q * (D_mul w * pre.L) := Nat.le_mul_of_pos_left _ hQ0
        omega
      exact Nat.div_le_of_le_mul h1
    have e1 := Nat.mul_div_cancel' hdvd
    have e2 : s.Q * (D_mul w * pre.L - (c + hd.h1s + hd.h2s) / s.Q) +
        s.Q * ((c + hd.h1s + hd.h2s) / s.Q) = s.Q * (D_mul w * pre.L) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hdiv_le]
    have e3 : s.Q * (D_mul w * pre.L) = s.Q * D_mul w * pre.L := by ring
    have hnb := pre.hnb_eq
    exact ⟨by omega, hdvd, by omega⟩
  have hK2_eq : ∀ c1 ∈ O_ext', ∀ c2 ∈ O_ext', (c1 + c2) % s.Q = s.b →
      c1 + c2 + hd.h1s + hd.h2s ≤ 4 * hd.hmax ∧
      c1 + c2 + hd.h1s + hd.h2s ≤ pre.n_b + s.b ∧
      s.Q ∣ pre.n_b + s.b - (c1 + c2 + hd.h1s + hd.h2s) ∧
      s.Q * ((pre.n_b + s.b - (c1 + c2 + hd.h1s + hd.h2s)) / s.Q) + c1 + c2 + hd.h1s +
        hd.h2s = pre.n_b + s.b := by
    intro c1 hc1 c2 hc2 hmod
    have hle1 := hd.hO_ext_le_hmax c1 (erase_subset _ _ hc1)
    have hle2 := hd.hO_ext_le_hmax c2 (erase_subset _ _ hc2)
    have hh1_le := hd.hO_ext_le_hmax hd.h1s (mem_union_right _ hd.hh1s)
    have hh2_le := hd.hO_ext_le_hmax hd.h2s (mem_union_right _ hd.hh2s)
    have h4le : c1 + c2 + hd.h1s + hd.h2s ≤ 4 * hd.hmax := by omega
    have hle_nbs : c1 + c2 + hd.h1s + hd.h2s ≤ pre.n_b + s.b := by
      have h1 : 4 * hd.hmax ≤ pre.L := by have := pre.hT3_L; nlinarith
      have h2 : pre.L ≤ s.Q * D_mul w * pre.L := by
        calc pre.L ≤ D_mul w * pre.L := Nat.le_mul_of_pos_left _ (by omega)
          _ ≤ s.Q * (D_mul w * pre.L) := Nat.le_mul_of_pos_left _ hQ0
          _ = s.Q * D_mul w * pre.L := by ring
      have hnb := pre.hnb_eq
      omega
    have hdvd : s.Q ∣ pre.n_b + s.b - (c1 + c2 + hd.h1s + hd.h2s) := by
      refine (Nat.modEq_iff_dvd' hle_nbs).mp ?_
      have e1 : (pre.n_b + s.b) % s.Q = (s.b + s.b) % s.Q := by rw [Nat.add_mod, pre.hnb_mod, Nat.mod_eq_of_lt hs.b_lt]
      have e2 : (c1 + c2 + hd.h1s + hd.h2s) % s.Q = (s.b + s.b) % s.Q := by
        rw [show c1 + c2 + hd.h1s + hd.h2s = (c1 + c2) + (hd.h1s + hd.h2s) by omega,
          Nat.add_mod, hmod, hd.h12mod]
      exact e2.trans e1.symm
    have e1 := Nat.mul_div_cancel' hdvd
    exact ⟨h4le, hle_nbs, hdvd, by omega⟩
  have hpost : ∀ z ∈ pre.X1_gt ∪ pre.X2, 2 * s.v < s.Q * z := fun z hz => by
    have hz_lo : lo w (hd.m0 + 1) < M_Q w * z := by
      rcases mem_union.mp hz with h1 | h2
      · exact (pre.hX1_gt_z z h1).2.1
      · exact (lo_mono (by have := pre.hm_m0; omega : hd.m0 + 1 ≤ pre.m + 1)).trans_lt (pre.hX2_z z h2).2.1
    exact stage_post_2v hw hQ0 hd.hm0_ge hs.v_le hz_lo
  have hL_eq : pre.L = lo w (pre.m + 1) := pre.L_eq
  have hR4 : ∀ η ∈ Kc,
      (2 * D_mul w - 1) * pre.L ≤ 2 * η.1 ∧ 2 * η.1 ≤ (2 * D_mul w + 1) * pre.L ∧
      ∀ f : Fin (w + 2 - η.2) → ℕ,
        (∀ r, f r ∈ (S2 : Set ℕ) \ {s.b}) → ∑ r, f r + s.Q * η.1 ≠ pre.n_b := by
    intro η hη
    have hL8 : 8 * hd.hmax ≤ pre.L :=
      (Nat.mul_le_mul_right _ (by omega : 8 ≤ 8 * (w + 2))).trans pre.hT3_L
    have hQL := hL8.trans (Nat.le_mul_of_pos_left pre.L hQ0)
    have hbmax := hd.hO_ext_le_hmax s.b (mem_union_left _ hs.b_mem)
    have hlac_R4 : ∀ h ∈ hd.Heads, 0 < h ∧ 6 * w * s.Q * hi w hd.m0 < h ∧
        (∀ y ∈ oldU s.Q s.O hd.X1_le, 6 * y < h) ∧ (∀ h' ∈ hd.Heads, h' < h → 6 * h' < h) :=
      fun h hh => ⟨(hd.hHeads_p h hh).1, by
        have hM := (hd.hHeads_p h hh).2.2.2.1
        have : 6 * w * s.Q * hi w hd.m0 = 6 * (w * s.Q * hi w hd.m0) := by ring
        omega, (hd.hHeads_p h hh).2.2.2.2.1, (hd.hHeads_p h hh).2.2.2.2.2⟩
    rcases mem_union.mp hη with h1 | h2
    · rcases mem_union.mp h1 with ha | hb
      · obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
        obtain ⟨hcO, hcb⟩ := mem_filter.mp hc
        obtain ⟨hcBound, _, hk⟩ := hK1_eq c hcO hcb
        have bounds := plant_interval (k := D_mul w * pre.L - (c + hd.hfn c) / s.Q)
          (D := D_mul w) (x := c + hd.hfn c) (y := 0) hQ0 (by omega)
          (by omega : 2 * (c + hd.hfn c) ≤ s.Q * pre.L) (by simp) (by have := pre.hnb_eq; omega)
        refine ⟨bounds.1, bounds.2, ?_⟩
        intro f hf heq_f
        simp only at heq_f
        have heq3 : w + 2 - (w - 1) = 3 := by omega
        let e : Fin (w + 2 - (w - 1)) ≃ Fin 3 := finCongr heq3
        let f' : Fin 3 → ℕ := f ∘ e.symm
        have hf' : ∀ r, f' r ∈ (S2 : Set ℕ) \ {s.b} := fun r => hf (e.symm r)
        have hsum3 : f' 0 + f' 1 + f' 2 = ∑ r, f r := by
          have := (Equiv.sum_comp e.symm f).symm
          rw [Fin.sum_univ_three] at this
          exact this.symm
        rw [← hsum3] at heq_f
        obtain ⟨hhfn_mem, hch⟩ := hd.hhfn c hcO hcb
        exact stage_lem_R4_type1 hw hQ0 hs.b_pos hs.b_lt s.O hd.Heads hd.X1_le
          (pre.X1_gt ∪ pre.X2) pre.H pre.Ts hd.F hs.b_mem hs.sub hd.hO_ext_uniq
          hd.hX1_le_B2 hd.hbH hlac_R4 hpost (by simpa [union_assoc] using pre.hFF_2) hcO
          hhfn_mem hcb hch (hd.hF1 c hcO) S2 (by dsimp only [S2, O_ext]; simp [union_assoc])
          (f' 0) (f' 1) (f' 2) (hf' 0) (hf' 1) (hf' 2) (by
            have := (hK1_eq c hcO hcb).2.2; omega)
      · obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
        obtain ⟨hcO, hcb⟩ := mem_filter.mp hc
        obtain ⟨hcBound, _, hk⟩ := hK1p_eq c hcO hcb
        have bounds := plant_interval (k := D_mul w * pre.L - (c + hd.h1s + hd.h2s) / s.Q)
          (D := D_mul w) (x := c + hd.h1s + hd.h2s) (y := 0) hQ0 (by omega)
          (by omega : 2 * (c + hd.h1s + hd.h2s) ≤ s.Q * pre.L) (by simp) (by have := pre.hnb_eq; omega)
        refine ⟨bounds.1, bounds.2, ?_⟩
        intro f hf heq_f
        simp only at heq_f
        have heq4 : w + 2 - (w - 2) = 4 := by omega
        let e : Fin (w + 2 - (w - 2)) ≃ Fin 4 := finCongr heq4
        let f' : Fin 4 → ℕ := f ∘ e.symm
        have hf' : ∀ r, f' r ∈ (S2 : Set ℕ) \ {s.b} := fun r => hf (e.symm r)
        have hsum4 : f' 0 + f' 1 + f' 2 + f' 3 = ∑ r, f r := by
          have := (Equiv.sum_comp e.symm f).symm
          rw [Fin.sum_univ_four] at this
          exact this.symm
        rw [← hsum4] at heq_f
        exact stage_lem_R4_type1p hw hQ0 hs.b_pos hs.b_lt s.O hd.Heads hd.X1_le
          (pre.X1_gt ∪ pre.X2) pre.H pre.Ts hd.F hs.b_mem hs.sub hd.hO_ext_uniq
          hd.hX1_le_B2 hd.hbH hlac_R4 hpost (by simpa [union_assoc] using pre.hFF_2) hcO
          hd.hh1s hd.hh2s hcb hd.h12mod hd.hF2a hd.hF2b S2
          (by dsimp only [S2, O_ext]; simp [union_assoc]) f' hf'
          (by have := (hK1p_eq c hcO hcb).2.2; omega)
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
      obtain ⟨hpP, hmod⟩ := mem_filter.mp hp
      obtain ⟨hc1O, hc2O⟩ := mem_product.mp hpP
      obtain ⟨hc4, hle_nbs, hdvd, heq⟩ := hK2_eq p.1 hc1O p.2 hc2O hmod
      have hnb := pre.hnb_eq
      have bounds := plant_interval (D := D_mul w) (y := s.b + s.b)
        (x := p.1 + p.2 + hd.h1s + hd.h2s)
        (k := (pre.n_b + s.b - (p.1 + p.2 + hd.h1s + hd.h2s)) / s.Q)
        hQ0 (by omega) (by omega : 2 * (p.1 + p.2 + hd.h1s + hd.h2s) ≤ s.Q * pre.L)
        (by omega) (by omega)
      refine ⟨bounds.1, bounds.2, ?_⟩
      intro f hf heq_f
      simp only at heq_f
      have heq3 : w + 2 - (w - 1) = 3 := by omega
      let e : Fin (w + 2 - (w - 1)) ≃ Fin 3 := finCongr heq3
      let f' : Fin 3 → ℕ := f ∘ e.symm
      have hf' : ∀ r, f' r ∈ (S2 : Set ℕ) \ {s.b} := fun r => hf (e.symm r)
      have hsum3 : f' 0 + f' 1 + f' 2 = ∑ r, f r := by
        have := (Equiv.sum_comp e.symm f).symm
        rw [Fin.sum_univ_three] at this
        exact this.symm
      rw [← hsum3] at heq_f
      exact stage_lem_R4_type2 hw hQ0 hs.b_pos hs.b_lt s.O hd.Heads hd.X1_le
        (pre.X1_gt ∪ pre.X2) pre.H pre.Ts hd.F hs.b_mem hs.sub hd.hO_ext_uniq
        hd.hX1_le_B2 hd.hbH hlac_R4 hpost (by simpa [union_assoc] using pre.hFF_2) hc1O hc2O
        hd.hh1s hd.hh2s hmod hd.h12mod hd.hF3 S2 (by dsimp only [S2, O_ext]; simp [union_assoc])
        (f' 0) (f' 1) (f' 2) (hf' 0) (hf' 1) (hf' 2) (by omega)
  have hR4_lo : ∀ η ∈ Kc,
      (2 * D_mul w - 1) * lo w (pre.m + 1) ≤ 2 * η.1 ∧
      2 * η.1 ≤ (2 * D_mul w + 1) * lo w (pre.m + 1) ∧
      ∀ f : Fin (w + 2 - η.2) → ℕ,
        (∀ r, f r ∈ (S2 : Set ℕ) \ {s.b}) → ∑ r, f r + s.Q * η.1 ≠ pre.n_b := by
    intro η hη
    rw [← hL_eq]
    exact hR4 η hη
  have hR5 : ∀ η ∈ Kc, η.2 = 2 → ∀ x ∈ S2, ∀ x' ∈ S2, s.Q * η.1 ≠ x + x' := by
    intro η hη hη2 x hx x' hx' hsum
    have hK1p : η ∈ K1p := by
      rcases mem_union.mp hη with h1 | h2
      · rcases mem_union.mp h1 with ha | hb
        · obtain ⟨_, -, rfl⟩ := mem_image.mp ha
          simp only at hη2
          omega
        · exact hb
      · obtain ⟨_, -, rfl⟩ := mem_image.mp h2
        simp only at hη2
        omega
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hK1p
    obtain ⟨hcO, hcb⟩ := mem_filter.mp hc
    have hk := (hK1p_eq c hcO hcb).2.2
    set κ := D_mul w * pre.L - (c + hd.h1s + hd.h2s) / s.Q
    change s.Q * κ = x + x' at hsum
    have hcO' : c ∈ O_ext := erase_subset _ _ hcO
    have hbO : s.b ∈ O_ext := mem_union_left _ hs.b_mem
    have h1O : hd.h1s ∈ O_ext := mem_union_right _ hd.hh1s
    have h2O : hd.h2s ∈ O_ext := mem_union_right _ hd.hh2s
    have hFF := pre.hFF_2
    have hXs_of : ∀ y ∈ S2, y ∉ O_ext → ∃ z ∈ (hd.X1_le ∪ pre.X1_gt) ∪ pre.X2, s.Q * z = y :=
      fun y hy hyO => by
        rcases mem_union.mp hy with h | h
        · exact absurd h hyO
        · obtain ⟨z, hz, rfl⟩ := mem_image.mp h
          exact ⟨z, hz, rfl⟩
    by_cases hxO : x ∈ O_ext
    · by_cases hx'O : x' ∈ O_ext
      · have hxm := hd.hO_ext_le_hmax x hxO
        have hx'm := hd.hO_ext_le_hmax x' hx'O
        have hbm := hd.hO_ext_le_hmax s.b hbO
        have hcm := hd.hO_ext_le_hmax c hcO'
        have h1m := hd.hO_ext_le_hmax hd.h1s h1O
        have h2m := hd.hO_ext_le_hmax hd.h2s h2O
        have hL := pre.hT3_L
        have hnb := pre.hnb_eq
        have hQDL : pre.L ≤ s.Q * D_mul w * pre.L := by
          calc pre.L ≤ D_mul w * pre.L := Nat.le_mul_of_pos_left _ (by omega)
            _ ≤ s.Q * (D_mul w * pre.L) := Nat.le_mul_of_pos_left _ hQ0
            _ = s.Q * D_mul w * pre.L := by ring
        have hv := hd.hv_lt_hmax
        have h48 : 48 * hd.hmax ≤ pre.L := by
          have : 8 * (w + 2) = 48 := by omega
          rw [this] at hL
          exact hL
        omega
      · obtain ⟨z, hz, rfl⟩ := hXs_of x' hx' hx'O
        have hTs : z ∈ pre.Ts := pre.hTs_mem z {s.b, c, hd.h1s, hd.h2s, x} (by simp; omega)
          (by
            intro y hy
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]; omega)
        exact (hFF {z} (by simpa using hz)).1 (by simp) (by simp; omega)
          (by simpa using mem_union_left _ hTs)
    · obtain ⟨z, hz, rfl⟩ := hXs_of x hx hxO
      by_cases hx'O : x' ∈ O_ext
      · have hTs : z ∈ pre.Ts := pre.hTs_mem z {s.b, c, hd.h1s, hd.h2s, x'} (by simp; omega)
          (by
            intro y hy
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]; omega)
        exact (hFF {z} (by simpa using hz)).1 (by simp) (by simp; omega)
          (by simpa using mem_union_left _ hTs)
      · obtain ⟨z', hz', rfl⟩ := hXs_of x' hx' hx'O
        have hTs : z + z' ∈ pre.Ts := pre.hTs_mem (z + z') {s.b, c, hd.h1s, hd.h2s}
          (by simp; omega)
          (by
            intro y hy
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl | rfl <;> assumption)
          (by
            simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
            rw [Nat.mul_add]
            omega)
        refine (hFF {z, z'} ?_).1 (by simp) (by simp; omega) ?_
        · intro y hy
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        · simpa [Multiset.insert_eq_cons] using mem_union_left _ hTs
  have hnb_lt : pre.n_b < s.Q * ((D_mul w + 1) * lo w (pre.m + 1)) := by
    rw [← hL_eq, pre.hnb_eq]
    have hL1 : 1 ≤ pre.L := by
      have := pre.hT3_L
      have := hd.hv_lt_hmax
      nlinarith
    have hb := hs.b_lt
    have : s.Q ≤ s.Q * pre.L := Nat.le_mul_of_pos_right _ hL1
    nlinarith
  obtain ⟨P, hP_bounds_raw, hP_card, hP_cov, hS3_B2, hS3_no⟩ :=
    prop_plant (w := w) (Q := s.Q) (Q' := hd.Q') (b := s.b) (b' := b') (n := pre.n_b)
      (i := pre.m + 1) hw hQ1 hd.hcop hd.hQ' O_ext ((hd.X1_le ∪ pre.X1_gt) ∪ pre.X2) Kc
      hKc_g hKc_card hKc_C (mem_union_left _ hs.b_mem) hs.b_pos hs.b_lt (by change pre.n_b % s.Q = s.b % s.Q; rw [pre.hnb_mod, Nat.mod_eq_of_lt hs.b_lt])
      hd.hO_ext_uniq pre.hS2_B2 pre.hXs_c pre.hnot_nb (mem_union_left _ hs.zero) hnb_lt
      hR5 hR4_lo
  have hP_bounds : ∀ z ∈ P, Allowed s.Q hd.Q' b' z ∧ lo w (pre.m + 1) < z ∧ z < D_mul w * pre.L :=
    fun z hz => by rw [hL_eq]; exact hP_bounds_raw z hz
  have hP_t1 : ∀ c ∈ O_ext', (c + s.b) % s.Q ≠ 0 →
      ∃ κ, IsSum (w - 1) (P : Set ℕ) κ ∧ s.Q * κ + s.b + c + hd.hfn c = pre.n_b :=
    fun c hc hcb => by
      let η := (D_mul w * pre.L - (c + hd.hfn c) / s.Q, w - 1)
      have hη : η ∈ Kc := mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨c, mem_filter.mpr ⟨hc, hcb⟩, rfl⟩))
      exact ⟨η.1, hP_cov η hη, (hK1_eq c hc hcb).2.2⟩
  have hP_t1p : ∀ c ∈ O_ext', (c + s.b) % s.Q = 0 →
      ∃ κ, IsSum (w - 2) (P : Set ℕ) κ ∧ s.Q * κ + s.b + c + hd.h1s + hd.h2s = pre.n_b :=
    fun c hc hcb => by
      let η := (D_mul w * pre.L - (c + hd.h1s + hd.h2s) / s.Q, w - 2)
      have hη : η ∈ Kc := mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨c, mem_filter.mpr ⟨hc, hcb⟩, rfl⟩))
      exact ⟨η.1, hP_cov η hη, (hK1p_eq c hc hcb).2.2⟩
  have hP_t2 : ∀ c1 ∈ O_ext', ∀ c2 ∈ O_ext', (c1 + c2) % s.Q = s.b →
      ∃ κ, IsSum (w - 1) (P : Set ℕ) κ ∧
        s.Q * κ + c1 + c2 + hd.h1s + hd.h2s = pre.n_b + s.b :=
    fun c1 hc1 c2 hc2 hmod => by
      let η := ((pre.n_b + s.b - (c1 + c2 + hd.h1s + hd.h2s)) / s.Q, w - 1)
      have hη : η ∈ Kc := mem_union_right _ (mem_image.mpr
        ⟨(c1, c2), mem_filter.mpr ⟨mem_product.mpr ⟨hc1, hc2⟩, hmod⟩, rfl⟩)
      exact ⟨η.1, hP_cov η hη, (hK2_eq c1 hc1 c2 hc2 hmod).2.2.2⟩
  have hP_card_le : #P ≤ (w - 1) * (#O_ext + #O_ext ^ 2) :=
    hP_card.trans (Nat.mul_le_mul_left _ hKc_bound)
  refine ⟨?_⟩
  exact
    { P := P
      hP_bounds := hP_bounds
      hP_card := hP_card_le
      hP_t1 := hP_t1
      hP_t1p := hP_t1p
      hP_t2 := hP_t2
      hS3_B2 := hS3_B2
      hS3_no := hS3_no }

end Erdos881Low.Five

end
