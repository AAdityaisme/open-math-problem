/-
Copyright 2026 The crx-erdos-881 Authors.
SPDX-License-Identifier: Apache-2.0

Adapted for general `w ≥ 5` from `Erdos881/Core_stage*.lean`
and Section `sec:stage` (Proposition `prop:stage`, `lem:R4`, `lem:cover`) of `lower-orders-proof.tex`.
-/
module

public import Erdos881Five.StageCover

@[expose] public section

open Finset Erdos881No

namespace Erdos881Low.Five

/-! ## Proposition `prop:stage`: main stage step -/

structure StageHeadsData (w T0 : ℕ) (s : State w) (b' : ℕ) where
  Q' : ℕ
  m0 : ℕ
  hmax : ℕ
  X1_le : Finset ℕ
  Heads : Finset ℕ
  F : Finset ℕ
  h1s : ℕ
  h2s : ℕ
  hfn : ℕ → ℕ
  Q'_eq : Q' = s.v * s.Q + 1
  hcop : s.Q.Coprime Q'
  hQ' : 1024 ≤ Q'
  hvQ' : s.v < Q'
  hb'Q' : b' < Q'
  hm0_ge : s.ia + 2 ≤ m0
  hia_m0 : s.ia ≤ m0
  hm0_F : C1 w * (#F + 1) ≤ 2 ^ (m0 + 1)
  hX1_le_z : ∀ z ∈ X1_le, Allowed s.Q Q' b' z ∧ lo w s.ia < M_Q w * z ∧ M_Q w * z ≤ M_Q w * hi w m0
  hX1_le_hi : ∀ z ∈ X1_le, z ≤ hi w m0
  hX1_le_c : #X1_le ≤ A2 w * 1024 ^ m0
  hX1_le_B2 : B2 ((oldU s.Q s.O X1_le : Finset ℕ) : Set ℕ)
  hX1_le_cov : ∀ u, lo w s.ia ≤ u → u ≤ hi w m0 → IsSum w (X1_le : Set ℕ) u
  hHeads_p : ∀ h ∈ Heads, 0 < h ∧ h % s.Q ≠ s.b ∧ h % Q' ≠ b' ∧ 6 * (w * s.Q * hi w m0) < h ∧
    (∀ y ∈ oldU s.Q s.O X1_le, 6 * y < h) ∧ (∀ h' ∈ Heads, h' < h → 6 * h' < h)
  hbH : s.b ∉ Heads
  hO_ext_uniq : ∀ x ∈ s.O ∪ Heads, x ≡ s.b [MOD s.Q] → x = s.b
  hO_ext_Bsh : Bsh ((s.O ∪ Heads : Finset ℕ) : Set ℕ) (s.Pc : Set (ℕ × ℕ))
  hO_ext_ratio : 2 * #(s.O ∪ Heads) ≤ 3 * #s.O
  hO_ext_geQ : s.Q ≤ #(s.O ∪ Heads)
  hB2_ext_le : B2 ((oldU s.Q (s.O ∪ Heads) X1_le : Finset ℕ) : Set ℕ)
  hO_ext_le_hmax : ∀ x ∈ s.O ∪ Heads, x ≤ hmax
  hv_lt_hmax : s.v < hmax
  hh1s : h1s ∈ Heads
  hh2s : h2s ∈ Heads
  h12mod : (h1s + h2s) % s.Q = s.b
  hhfn : ∀ c ∈ (s.O ∪ Heads).erase s.b, (c + s.b) % s.Q ≠ 0 →
    hfn c ∈ Heads ∧ (c + hfn c) % s.Q = 0
  hF_card : #F ≤ #(s.O ∪ Heads) ^ 5
  hF_big : ∀ u ∈ F, 2 * w * hi w m0 < u
  hF1 : ∀ c ∈ (s.O ∪ Heads).erase s.b, ∀ f1 ∈ (s.O ∪ Heads).erase s.b,
    ∀ f2 ∈ (s.O ∪ Heads).erase s.b, ∀ y,
    (c + s.b) % s.Q ≠ 0 → 2 * w * hi w m0 < y → s.Q * y + f1 + f2 = s.b + c + hfn c → y ∈ F
  hF2a : ∀ c ∈ (s.O ∪ Heads).erase s.b, ∀ f1 ∈ (s.O ∪ Heads).erase s.b,
    ∀ f2 ∈ (s.O ∪ Heads).erase s.b, ∀ f3 ∈ (s.O ∪ Heads).erase s.b, ∀ y,
    (c + s.b) % s.Q = 0 → 2 * w * hi w m0 < y → s.Q * y + f1 + f2 + f3 = s.b + c + h1s + h2s → y ∈ F
  hF2b : ∀ c ∈ (s.O ∪ Heads).erase s.b, ∀ f1 ∈ (s.O ∪ Heads).erase s.b,
    ∀ f2 ∈ (s.O ∪ Heads).erase s.b, ∀ y,
    (c + s.b) % s.Q = 0 → 2 * w * hi w m0 < y → s.Q * y + f1 + f2 = s.b + c + h1s + h2s → y ∈ F
  hF3 : ∀ c1 ∈ (s.O ∪ Heads).erase s.b, ∀ c2 ∈ (s.O ∪ Heads).erase s.b,
    ∀ f1 ∈ (s.O ∪ Heads).erase s.b, ∀ f2 ∈ (s.O ∪ Heads).erase s.b, ∀ y,
    (c1 + c2) % s.Q = s.b → 2 * w * hi w m0 < y →
    s.Q * y + s.b + f1 + f2 = c1 + c2 + h1s + h2s → y ∈ F
  hFF_F_le : FF w ∅ F X1_le

theorem stage_heads_data {w T0 : ℕ} (hw : w = 4) {s : State w}
    (hs : IsState w T0 s) {b' : ℕ} (hb' : b' ∈ s.O) : Nonempty (StageHeadsData w T0 s b') := by
  classical
  have hQ0 : 0 < s.Q := isState_Q_pos hs
  have hQ1 : 1 ≤ s.Q := by omega
  let Q' := s.v * s.Q + 1
  obtain ⟨hcop, hQ', hvQ', hb'Q'⟩ := isState_Q_prime hw hs hb'
  let m0 := s.ia + 2 + Nat.clog 2 (C1 w * ((2 * #s.O) ^ 5 + 1))
  have hm0_ge : s.ia + 2 ≤ m0 := by omega
  have hia_m0 : s.ia ≤ m0 := by omega
  have hm0_clog : C1 w * ((2 * #s.O) ^ 5 + 1) ≤ 2 ^ (m0 + 1) := by
    have h1 : C1 w * ((2 * #s.O) ^ 5 + 1) ≤ 2 ^ Nat.clog 2 (C1 w * ((2 * #s.O) ^ 5 + 1)) :=
      Nat.le_pow_clog (by norm_num) _
    have h2 : Nat.clog 2 (C1 w * ((2 * #s.O) ^ 5 + 1)) ≤ m0 + 1 := by omega
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
  obtain ⟨X1_le, hX1_le_z, hX1_le_c, hX1_le_B2, -, -, hX1_le_cov⟩ :=
    prop_low (w := w) (Q := s.Q) (Q' := Q') (b' := b') (ia := s.ia) (ib := m0) (σ := 0)
      hw hQ1 hcop hQ' hia_m0 (by simpa using hs.C1_le) ∅ s.O ∅ ∅ hs.zero hs.b2 (by simp) (by simp only [coe_empty]; exact bsh_empty _)
      (by simp) (by simp) hs.card (by simp) (by simp) (FF_empty_G (by omega) ∅ ∅)
  have hX1_le_hi : ∀ z ∈ X1_le, z ≤ hi w m0 := fun z hz =>
    Nat.le_of_mul_le_mul_left (hX1_le_z z hz).2.2 M_Q_pos
  let B0 := oldU s.Q s.O X1_le
  let M0 := w * s.Q * hi w m0
  have hv_le_M0 : s.v ≤ M0 := by
    have h1 := isState_v_le_hi hs
    have h2 : hi w s.ia ≤ hi w m0 := hi_mono (by omega)
    have h3 : 2 * (s.Q * hi w m0) ≤ w * (s.Q * hi w m0) := Nat.mul_le_mul_right _ (by omega)
    exact h1.trans ((Nat.mul_le_mul_left (2 * s.Q) h2).trans (by simpa [M0, Nat.mul_assoc] using h3))
  obtain ⟨Heads, hHeads_p, hHeads_cov, -, hHeads_card, hHeads_B2⟩ :=
    stage_heads_exists (M0 := M0) hs.Q_ge hcop hQ' hs.b_lt hb'Q' B0 hX1_le_B2
  let O_ext := s.O ∪ Heads
  have hbH : s.b ∉ Heads := fun hb => (hHeads_p s.b hb).2.1 (Nat.mod_eq_of_lt hs.b_lt)
  have hO_ext_uniq : ∀ x ∈ O_ext, x ≡ s.b [MOD s.Q] → x = s.b := fun x hx hmod => by
    rcases mem_union.mp hx with hxO | hxH
    · exact hs.b_class x hxO hmod
    · exfalso
      have hm : x % s.Q = s.b % s.Q := hmod
      rw [Nat.mod_eq_of_lt hs.b_lt] at hm
      exact (hHeads_p x hxH).2.1 hm
  have hlac_O : ∀ h ∈ Heads, 0 < h ∧ 6 * s.v < h ∧ (∀ y ∈ s.O, 6 * y < h) ∧
      (∀ h' ∈ Heads, h' < h → 6 * h' < h) := fun h hh => by
    obtain ⟨h0, _, _, hM, hB, hH⟩ := hHeads_p h hh
    exact ⟨h0, by omega, fun y hy => hB y (mem_union_left _ hy), hH⟩
  have hO_ext_Bsh : Bsh (O_ext : Set ℕ) (s.Pc : Set (ℕ × ℕ)) :=
    stage_heads_bsh hs.b2 hs.bsh (fun p hp => by
      obtain ⟨h1, h2, h3, h4⟩ := hs.pc_mem p hp
      obtain ⟨h5, h6⟩ := hs.pc_small p hp
      exact ⟨h1, h2, h5, h6, h3, h4⟩) hlac_O
  have hO_ext_ratio : 2 * #O_ext ≤ 3 * #s.O := by
    have h1 : #O_ext ≤ #s.O + #Heads := card_union_le _ _
    have h2 := isState_card_ge hs
    omega
  have hO_ext_geQ : s.Q ≤ #O_ext := by
    have h1 := isState_card_ge hs
    have h2 : #s.O ≤ #O_ext := card_le_card subset_union_left
    have h3 := hs.Q_ge
    omega
  have hB0H_eq : B0 ∪ Heads = oldU s.Q O_ext X1_le := by
    exact union_right_comm _ _ _
  have hB2_ext_le : B2 ((oldU s.Q O_ext X1_le : Finset ℕ) : Set ℕ) := by
    rw [← hB0H_eq]
    exact hHeads_B2
  obtain ⟨h1s, h2s, hh1s, hh2s, -, h12mod⟩ :=
    stage_pick_star_heads hs.Q_ge hs.b_pos hs.b_lt Heads hHeads_cov
  let hfn : ℕ → ℕ := fun c =>
    if hc : (c + s.b) % s.Q ≠ 0 then
      (stage_pick_head hQ0 hs.b_pos hs.b_lt Heads hHeads_cov hc).choose
    else 0
  have hhfn : ∀ c ∈ O_ext.erase s.b, (c + s.b) % s.Q ≠ 0 →
      hfn c ∈ Heads ∧ (c + hfn c) % s.Q = 0 := fun c _ hc => by
    simp only [hfn, dite_eq_left hc]
    exact (stage_pick_head hQ0 hs.b_pos hs.b_lt Heads hHeads_cov hc).choose_spec
  let hmax := O_ext.sup id
  have hO_ext_le_hmax : ∀ x ∈ O_ext, x ≤ hmax := fun x hx => le_sup (f := id) hx
  have hv_lt_hmax : s.v < hmax := by
    have hh1s_le : h1s ≤ hmax := hO_ext_le_hmax h1s (mem_union_right _ hh1s)
    have h6 := (hlac_O h1s hh1s).2.1
    omega
  obtain ⟨F, hF_card, hF_big, hF1, hF2a, hF2b, hF3⟩ :=
    stage_F_exists (w := w) (Q := s.Q) (b := s.b) (m0 := m0) hs.Q_ge O_ext hO_ext_geQ hfn h1s h2s
  have hF_le_2O : #F ≤ (2 * #s.O) ^ 5 :=
    hF_card.trans (Nat.pow_le_pow_left (by omega) 5)
  have hm0_F : C1 w * (#F + 1) ≤ 2 ^ (m0 + 1) :=
    (Nat.mul_le_mul_left (C1 w) (Nat.add_le_add_right hF_le_2O 1)).trans hm0_clog
  have hFF_F_le : FF w ∅ F X1_le := by
    intro u hu
    refine ⟨fun hu0 huc => ?_, fun huc => ?_⟩
    · intro hsumF
      have hbig := hF_big _ hsumF
      have hle : u.sum ≤ u.card • hi w m0 :=
        Multiset.sum_le_card_nsmul u (hi w m0) fun z hz => hX1_le_hi z (hu z hz)
      rw [smul_eq_mul] at hle
      have h1 : u.card * hi w m0 ≤ w * hi w m0 := Nat.mul_le_mul_right _ huc.le
      rw [Nat.mul_assoc] at hbig
      omega
    · simp
  refine ⟨?_⟩
  exact
    { Q' := Q'
      m0 := m0
      hmax := hmax
      X1_le := X1_le
      Heads := Heads
      F := F
      h1s := h1s
      h2s := h2s
      hfn := hfn
      Q'_eq := rfl
      hcop := hcop
      hQ' := hQ'
      hvQ' := hvQ'
      hb'Q' := hb'Q'
      hm0_ge := hm0_ge
      hia_m0 := hia_m0
      hm0_F := hm0_F
      hX1_le_z := hX1_le_z
      hX1_le_hi := hX1_le_hi
      hX1_le_c := hX1_le_c
      hX1_le_B2 := hX1_le_B2
      hX1_le_cov := hX1_le_cov
      hHeads_p := hHeads_p
      hbH := hbH
      hO_ext_uniq := hO_ext_uniq
      hO_ext_Bsh := hO_ext_Bsh
      hO_ext_ratio := hO_ext_ratio
      hO_ext_geQ := hO_ext_geQ
      hB2_ext_le := hB2_ext_le
      hO_ext_le_hmax := hO_ext_le_hmax
      hv_lt_hmax := hv_lt_hmax
      hh1s := hh1s
      hh2s := hh2s
      h12mod := h12mod
      hhfn := hhfn
      hF_card := hF_card
      hF_big := hF_big
      hF1 := hF1
      hF2a := hF2a
      hF2b := hF2b
      hF3 := hF3
      hFF_F_le := hFF_F_le }

end Erdos881Low.Five

end
