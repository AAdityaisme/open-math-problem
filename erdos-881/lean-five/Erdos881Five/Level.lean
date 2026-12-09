/-
Copyright 2026 The crx-erdos-881 Authors.
SPDX-License-Identifier: Apache-2.0

Adapted for general `w ≥ 5` from `Erdos881/Core_LEV.lean`
and Section `sec:phase` (Proposition `prop:lev`) of `lower-orders-proof.tex`.
-/
module

public import Erdos881Five.Phase

/-!
# Proposition `prop:lev`: covering one level

`LEV_iterate_phase` runs `N` phases in a row, preserving `B2`, `Bsh`, and `FF`.
`prop_lev` applies it for `N = gamma w + 1` phases at level `i` (`A = nu i`, `c = w * K i`),
covering `[lo w i, hi w i] \ H` with `w`-fold sums.
-/

@[expose] public section

open Finset Erdos881No

namespace Erdos881Low.Five

/-- Run `N` phases in a row, threading `Old`, `G`, `Pc`, `B2`, `Bsh`, and `FF`. -/
theorem LEV_iterate_phase {w Q A c cO cG N : ℕ}
    {R : ℕ → Prop} {H Tt Old G U₀ : Finset ℕ} {Pc : Finset (ℕ × ℕ)}
    (phase : ∀ Old' G' U : Finset ℕ, (∀ g ∈ G', Q * g ∈ Old') →
      0 ∈ Old' → B2 (Old' : Set ℕ) →
      (∀ p ∈ Pc, 0 < p.1 ∧ p.1 < p.2 ∧ p.1 ∈ Old' ∧ p.2 ∈ Old') →
      Bsh (Old' : Set ℕ) (Pc : Set (ℕ × ℕ)) →
      #Old' ≤ cO → #G' ≤ cG → FF w H Tt G' → U ⊆ U₀ →
      ∃ V W : Finset ℕ, (∀ z ∈ V, R z) ∧ #V ≤ c ∧
        B2 (oldU Q Old' V : Set ℕ) ∧ Bsh (oldU Q Old' V : Set ℕ) (Pc : Set (ℕ × ℕ)) ∧
        FF w H Tt (G' ∪ V) ∧ W ⊆ U ∧ A * #W ≤ #U ∧ ∀ u ∈ U, u ∉ W → IsSum w (V : Set ℕ) u)
    (hGO : ∀ g ∈ G, Q * g ∈ Old)
    (hOld0 : 0 ∈ Old) (hOldB2 : B2 (Old : Set ℕ))
    (hPc : ∀ p ∈ Pc, 0 < p.1 ∧ p.1 < p.2 ∧ p.1 ∈ Old ∧ p.2 ∈ Old)
    (hOldBsh : Bsh (Old : Set ℕ) (Pc : Set (ℕ × ℕ)))
    (hO : #Old + N * c ≤ cO) (hFF : FF w H Tt G) (hG : #G + N * c ≤ cG) :
    ∀ j ≤ N, ∃ X W : Finset ℕ, (∀ z ∈ X, R z) ∧ #X ≤ j * c ∧
      B2 (oldU Q Old X : Set ℕ) ∧ Bsh (oldU Q Old X : Set ℕ) (Pc : Set (ℕ × ℕ)) ∧
      FF w H Tt (G ∪ X) ∧ W ⊆ U₀ ∧ A ^ j * #W ≤ #U₀ ∧
      ∀ u ∈ U₀, u ∉ W → IsSum w (X : Set ℕ) u := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨∅, U₀, by simp, by simp, ?_, ?_, by simpa using hFF, subset_rfl, by simp, ?_⟩
    · have e : oldU Q Old ∅ = Old := by simp [oldU]
      rw [e]
      exact hOldB2
    · have e : oldU Q Old ∅ = Old := by simp [oldU]
      rw [e]
      exact hOldBsh
    · intro u hu hu'
      exact absurd hu hu'
  | succ j ih =>
    intro hj
    obtain ⟨X, W, hXR, hXc, hXB2, hXBsh, hXF, hWU, hWc, hXs⟩ := ih (Nat.le_of_succ_le hj)
    have hXN : #X ≤ N * c := hXc.trans (Nat.mul_le_mul_right c (Nat.le_of_succ_le hj))
    have h1 : ∀ g ∈ G ∪ X, Q * g ∈ oldU Q Old X := fun g hg => by
      rcases mem_union.mp hg with hg | hg
      · exact mem_union_left _ (hGO g hg)
      · exact mem_union_right _ (mem_image_of_mem (Q * ·) hg)
    have h0' : 0 ∈ oldU Q Old X := mem_union_left _ hOld0
    have hPc' : ∀ p ∈ Pc, 0 < p.1 ∧ p.1 < p.2 ∧ p.1 ∈ oldU Q Old X ∧ p.2 ∈ oldU Q Old X :=
      fun p hp =>
        let ⟨a, b, c1, c2⟩ := hPc p hp
        ⟨a, b, mem_union_left _ c1, mem_union_left _ c2⟩
    have h2 : #(oldU Q Old X) ≤ cO :=
      ((card_oldU_le Q Old X).trans (Nat.add_le_add_left hXN _)).trans hO
    have h3 : #(G ∪ X) ≤ cG :=
      ((card_union_le _ _).trans (Nat.add_le_add_left hXN _)).trans hG
    obtain ⟨V, W', hVR, hVc, hVB2, hVBsh, hVF, hW', hW'c, hVs⟩ :=
      phase (oldU Q Old X) (G ∪ X) W h1 h0' hXB2 hPc' hXBsh h2 h3 hXF hWU
    refine ⟨X ∪ V, W', ?_, ?_, ?_, ?_, ?_, hW'.trans hWU, ?_, ?_⟩
    · intro z hz
      rcases mem_union.mp hz with hz | hz
      · exact hXR z hz
      · exact hVR z hz
    · calc #(X ∪ V) ≤ #X + #V := card_union_le _ _
        _ ≤ j * c + c := Nat.add_le_add hXc hVc
        _ = (j + 1) * c := by ring
    · rw [oldU_union]
      exact hVB2
    · rw [oldU_union]
      exact hVBsh
    · rw [← union_assoc]
      exact hVF
    · calc A ^ (j + 1) * #W' = A ^ j * (A * #W') := by ring
        _ ≤ A ^ j * #W := Nat.mul_le_mul_left _ hW'c
        _ ≤ #U₀ := hWc
    · intro u hu hu'
      by_cases huW : u ∈ W
      · exact IsSum.mono (by rw [coe_union]; exact Set.subset_union_right) (hVs u huW hu')
      · exact IsSum.mono (by rw [coe_union]; exact Set.subset_union_left) (hXs u hu huW)

/-- Proposition `prop:lev` (one level) for all `w ≥ 5`. -/
theorem prop_lev {w Q Q' b' i σ : ℕ} (hw : w = 4)
    (hQ : 1 ≤ Q) (hcop : Nat.Coprime Q Q') (hQ' : 1024 ≤ Q')
    (hC : C1 w * (σ + 1) ≤ nu i)
    (H Tt Old G : Finset ℕ) (Pc : Finset (ℕ × ℕ))
    (hOld0 : 0 ∈ Old) (hOldB2 : B2 (Old : Set ℕ))
    (hPc : ∀ p ∈ Pc, 0 < p.1 ∧ p.1 < p.2 ∧ p.1 ∈ Old ∧ p.2 ∈ Old)
    (hOldBsh : Bsh (Old : Set ℕ) (Pc : Set (ℕ × ℕ)))
    (hH : #H ≤ σ) (hTt : #Tt ≤ σ) (hPc_card : #Pc ≤ σ)
    (hOld_card : 2 * #Old ≤ (nu i) ^ 11)
    (hGO : ∀ g ∈ G, Q * g ∈ Old) (hG_card : #G ≤ A1 w * K i)
    (hFF : FF w H Tt G) :
    ∃ X : Finset ℕ,
      (∀ z ∈ X, Allowed Q Q' b' z ∧ lo w i < M_Q w * z ∧ M_Q w * z ≤ M_Q w * hi w i) ∧
      #X ≤ A1 w * K i ∧
      B2 (oldU Q Old X : Set ℕ) ∧
      Bsh (oldU Q Old X : Set ℕ) (Pc : Set (ℕ × ℕ)) ∧
      FF w H Tt (G ∪ X) ∧
      ∀ u, lo w i ≤ u → u ≤ hi w i → u ∉ H → IsSum w (X : Set ℕ) u := by
  have hi_ge : i0 w ≤ i := i0_le_of_C1_mul hC
  have hmul_A1 : (gamma w + 1) * (w * K i) = A1 w * K i := by
    unfold A1
    ring
  have hO1 : #Old + (gamma w + 1) * (w * K i) ≤ (nu i) ^ 11 := by
    rw [hmul_A1, nu_pow_11_eq_2048_pow, K_eq_1024_pow]
    have hOld2048 : 2 * #Old ≤ 2048 ^ i := by
      rwa [← nu_pow_11_eq_2048_pow]
    exact ineq_St1_i hw hi_ge hOld2048
  have hG1 : #G + (gamma w + 1) * (w * K i) ≤ 2 * A1 w * K i := by
    rw [hmul_A1, Nat.mul_assoc]
    omega
  obtain ⟨X, W, hXR, hXc, hXB2, hXBsh, hXF, -, hWc, hXs⟩ :=
    LEV_iterate_phase (w := w) (Q := Q) (A := nu i) (c := w * K i)
      (cO := (nu i) ^ 11) (cG := 2 * A1 w * K i) (N := gamma w + 1)
      (R := fun z => Allowed Q Q' b' z ∧ lo w i < M_Q w * z ∧ M_Q w * z ≤ M_Q w * hi w i)
      (H := H) (Tt := Tt) (Old := Old) (G := G) (U₀ := Icc (lo w i) (hi w i) \ H) (Pc := Pc)
      (fun Old' G' U h1 h0' hB2 hPc' hBsh h2 h3 hF hU =>
        prop_phase hw hQ hcop hQ' hC H Tt Old' G' U Pc h0' hB2 hPc' hBsh
          hH hTt hPc_card h2 h1 h3 hF (fun u hu => by
            have hu' := mem_sdiff.mp (hU hu)
            have hIcc := mem_Icc.mp hu'.1
            exact ⟨hIcc.1, hIcc.2, hu'.2⟩))
      hGO hOld0 hOldB2 hPc hOldBsh hO1 hFF hG1 (gamma w + 1) le_rfl
  refine ⟨X, hXR, hXc.trans_eq hmul_A1, hXB2, hXBsh, hXF, ?_⟩
  have hW : W = ∅ := by
    by_contra hne
    have hpos : 0 < #W := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
    have hlo1 : 1 ≤ lo w i := by
      unfold lo Lambda
      exact Nat.one_le_pow _ _ (by norm_num)
    have hU : #(Icc (lo w i) (hi w i) \ H) ≤ hi w i := by
      calc #(Icc (lo w i) (hi w i) \ H) ≤ #(Icc (lo w i) (hi w i)) := card_le_card sdiff_subset
        _ = hi w i + 1 - lo w i := Nat.card_Icc _ _
        _ ≤ hi w i + 1 - 1 := Nat.sub_le_sub_left hlo1 _
        _ = hi w i := Nat.add_sub_cancel _ _
    have hlt : hi w i < (nu i) ^ (gamma w + 1) := ineq_step_a hw hi_ge
    have hge : (nu i) ^ (gamma w + 1) ≤ (nu i) ^ (gamma w + 1) * #W :=
      Nat.le_mul_of_pos_right _ hpos
    exact absurd (hge.trans (hWc.trans hU)) (not_le.mpr hlt)
  intro u h1 h2 hu
  exact hXs u (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨h1, h2⟩, hu⟩) (by simp [hW])

end Erdos881Low.Five

end
