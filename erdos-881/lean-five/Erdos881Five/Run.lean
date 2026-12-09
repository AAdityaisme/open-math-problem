/-
Copyright 2026 The crx-erdos-881 Authors.
SPDX-License-Identifier: Apache-2.0

Adapted for general `w ≥ 5` from `Erdos881/Core_LOW.lean`
and Section `sec:phase` (Proposition `prop:low`) of `lower-orders-proof.tex`.
-/
module

public import Erdos881Five.Level

/-!
# Proposition `prop:low`: covering a run of levels

`low_run` applies `prop_lev` once per level `ia, ia + 1, …, ia + d` with `H = ∅`,
avoidance set `T`, initial `G0`, and shifted pairs `Pc`, feeding `oldU Q Old X` forward.
`prop_low` instantiates `d = ib - ia`.
-/

@[expose] public section

open Finset Erdos881No

namespace Erdos881Low.Five

lemma hi_eq_lo_succ (w i : ℕ) : hi w i = lo w (i + 1) := rfl

lemma card_zero_le (s : Finset ℕ) (h : s = ∅) : #s = 0 := by
  subst h
  rfl

/-- Levels `ia` to `ia + d`, maintaining `1023 * #X ≤ A1 w * 1024 ^ (ia + d + 1)`. -/
theorem low_run {w Q Q' b' ia σ : ℕ} (hw : w = 4)
    (hQ : 1 ≤ Q) (hcop : Nat.Coprime Q Q') (hQ' : 1024 ≤ Q')
    (hC : C1 w * (σ + 1) ≤ 2 ^ ia)
    (Tt Old G0 : Finset ℕ) (Pc : Finset (ℕ × ℕ))
    (hOld0 : 0 ∈ Old) (hOldB2 : B2 (Old : Set ℕ))
    (hPc : ∀ p ∈ Pc, 0 < p.1 ∧ p.1 < p.2 ∧ p.1 ∈ Old ∧ p.2 ∈ Old)
    (hOldBsh : Bsh (Old : Set ℕ) (Pc : Set (ℕ × ℕ)))
    (hTt : #Tt ≤ σ) (hPc_card : #Pc ≤ σ)
    (hOld_card : 4 * #Old ≤ 2048 ^ ia)
    (hG0O : ∀ g ∈ G0, Q * g ∈ Old) (hG0_card : #G0 ≤ A2 w * 1024 ^ (ia - 1))
    (hFF0 : FF w ∅ Tt G0) :
    ∀ d : ℕ, ∃ X : Finset ℕ,
      (∀ z ∈ X, Allowed Q Q' b' z ∧ lo w ia < M_Q w * z ∧ M_Q w * z ≤ M_Q w * hi w (ia + d)) ∧
      1023 * #X ≤ A1 w * 1024 ^ (ia + d + 1) ∧
      B2 (oldU Q Old X : Set ℕ) ∧
      Bsh (oldU Q Old X : Set ℕ) (Pc : Set (ℕ × ℕ)) ∧
      FF w ∅ Tt (G0 ∪ X) ∧
      ∀ u, lo w ia ≤ u → u ≤ hi w (ia + d) → IsSum w (X : Set ℕ) u := by
  have hia_ge : i0 w ≤ ia := i0_le_of_C1_mul hC
  have hia_pos : 1 ≤ ia := by unfold i0 at hia_ge; omega
  have hpow_1024 : 1024 * 1024 ^ (ia - 1) = 1024 ^ ia := by
    conv_rhs => rw [← Nat.sub_add_cancel hia_pos, pow_succ']
  have hG0_1024 : 1024 * #G0 ≤ 2 * A1 w * 1024 ^ ia := by
    calc 1024 * #G0 ≤ 1024 * (A2 w * 1024 ^ (ia - 1)) := Nat.mul_le_mul_left 1024 hG0_card
      _ = 2 * A1 w * (1024 * 1024 ^ (ia - 1)) := by unfold A2; ring
      _ = 2 * A1 w * 1024 ^ ia := by rw [hpow_1024]
  intro d
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    have hG0_lev : #G0 ≤ A1 w * K ia := by
      rw [K_eq_1024_pow]
      have h1 : 1024 * #G0 ≤ 2 * (A1 w * 1024 ^ ia) := by simpa [Nat.mul_assoc] using hG0_1024
      omega
    have hOld_lev : 2 * #Old ≤ (nu ia) ^ 11 := by
      rw [nu_pow_11_eq_2048_pow]
      omega
    obtain ⟨X, hz, hc, hB2, hBsh, hFF, hcov⟩ :=
      prop_lev (w := w) (Q := Q) (Q' := Q') (b' := b') (i := ia) (σ := σ) hw
        hQ hcop hQ' hC ∅ Tt Old G0 Pc hOld0 hOldB2 hPc hOldBsh (by simp) hTt hPc_card
        hOld_lev hG0O hG0_lev hFF0
    refine ⟨X, hz, ?_, hB2, hBsh, hFF, fun u h1 h2 => hcov u h1 h2 (by simp)⟩
    rw [K_eq_1024_pow] at hc
    rw [pow_succ']
    have hmul : A1 w * (1024 * 1024 ^ ia) = 1024 * (A1 w * 1024 ^ ia) := by ring
    omega
  | succ d ih =>
    obtain ⟨X, hz, hc, hB2, hBsh, hFF, hcov⟩ := ih
    set j := ia + d + 1
    have heq : ia + (d + 1) = j := by omega
    rw [heq]
    have hj_ia : ia ≤ j := by omega
    have hj_ge : i0 w ≤ j := hia_ge.trans hj_ia
    have hCj : C1 w * (σ + 1) ≤ nu j := by
      unfold nu
      exact hC.trans (Nat.pow_le_pow_right (by norm_num) hj_ia)
    have h1024_mono : 1024 ^ ia ≤ 1024 ^ j := Nat.pow_le_pow_right (by norm_num) hj_ia
    have hG0_j : 1024 * #G0 ≤ 2 * (A1 w * 1024 ^ j) := by
      calc 1024 * #G0 ≤ 2 * A1 w * 1024 ^ ia := hG0_1024
        _ ≤ 2 * A1 w * 1024 ^ j := Nat.mul_le_mul_left _ h1024_mono
        _ = 2 * (A1 w * 1024 ^ j) := by ring
    have hc_j : 1023 * #X ≤ A1 w * 1024 ^ j := by
      simpa [j] using hc
    have hGj_card : #(G0 ∪ X) ≤ A1 w * K j := by
      rw [K_eq_1024_pow]
      have hu := card_union_le G0 X
      omega
    have hX4 : 4 * #X ≤ 2048 ^ j := by
      have hSt : 4 * A1 w ≤ 1023 * 2 ^ j := ineq_St1_ii hw hj_ge
      have hmul : 4 * (A1 w * 1024 ^ j) ≤ 1023 * 2048 ^ j := by
        calc 4 * (A1 w * 1024 ^ j) = (4 * A1 w) * 1024 ^ j := by ring
          _ ≤ (1023 * 2 ^ j) * 1024 ^ j := Nat.mul_le_mul_right _ hSt
          _ = 1023 * (2 ^ j * 1024 ^ j) := by ring
          _ = 1023 * 2048 ^ j := by rw [← mul_pow]; norm_num
      have h4 : 1023 * (4 * #X) ≤ 1023 * 2048 ^ j := by omega
      exact Nat.le_of_mul_le_mul_left h4 (by norm_num)
    have h2048_mono : 2048 ^ ia ≤ 2048 ^ j := Nat.pow_le_pow_right (by norm_num) hj_ia
    have hOld_j : 2 * #(oldU Q Old X) ≤ (nu j) ^ 11 := by
      rw [nu_pow_11_eq_2048_pow]
      have hcu := card_oldU_le Q Old X
      omega
    have hOld0_j : 0 ∈ oldU Q Old X := mem_union_left _ hOld0
    have hPc_j : ∀ p ∈ Pc, 0 < p.1 ∧ p.1 < p.2 ∧ p.1 ∈ oldU Q Old X ∧ p.2 ∈ oldU Q Old X :=
      fun p hp =>
        let ⟨a, b, c1, c2⟩ := hPc p hp
        ⟨a, b, mem_union_left _ c1, mem_union_left _ c2⟩
    have hGO_j : ∀ g ∈ G0 ∪ X, Q * g ∈ oldU Q Old X := fun g hg => by
      rcases mem_union.mp hg with hg | hg
      · exact mem_union_left _ (hG0O g hg)
      · exact mem_union_right _ (mem_image_of_mem (Q * ·) hg)
    obtain ⟨Y, hzY, hcY, hB2Y, hBshY, hFFY, hcovY⟩ :=
      prop_lev (w := w) (Q := Q) (Q' := Q') (b' := b') (i := j) (σ := σ) hw
        hQ hcop hQ' hCj ∅ Tt (oldU Q Old X) (G0 ∪ X) Pc
        hOld0_j hB2 hPc_j hBsh (by simp) hTt hPc_card hOld_j hGO_j hGj_card hFF
    refine ⟨X ∪ Y, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz'
      rcases mem_union.mp hz' with hzX | hzY'
      · obtain ⟨a1, a2, a3⟩ := hz z hzX
        exact ⟨a1, a2, a3.trans (Nat.mul_le_mul_left _ (hi_mono (by omega)))⟩
      · obtain ⟨a1, a2, a3⟩ := hzY z hzY'
        exact ⟨a1, (lo_mono hj_ia).trans_lt a2, a3⟩
    · have hu := card_union_le X Y
      rw [K_eq_1024_pow] at hcY
      rw [pow_succ']
      have hmul : A1 w * (1024 * 1024 ^ j) = 1024 * (A1 w * 1024 ^ j) := by ring
      omega
    · rw [oldU_union]
      exact hB2Y
    · rw [oldU_union]
      exact hBshY
    · rw [← union_assoc]
      exact hFFY
    · intro u h1 h2
      by_cases hu : u ≤ hi w (ia + d)
      · exact IsSum.mono (coe_subset.mpr subset_union_left) (hcov u h1 hu)
      · have hlo : lo w j ≤ u := by
          change lo w (ia + d + 1) ≤ u
          rw [← hi_eq_lo_succ]
          omega
        exact IsSum.mono (coe_subset.mpr subset_union_right) (hcovY u hlo h2 (by simp))

/-- Proposition `prop:low` (a run of levels `ia..ib`) for all `w ≥ 5`. -/
theorem prop_low {w Q Q' b' ia ib σ : ℕ} (hw : w = 4)
    (hQ : 1 ≤ Q) (hcop : Nat.Coprime Q Q') (hQ' : 1024 ≤ Q')
    (hia_ib : ia ≤ ib) (hC : C1 w * (σ + 1) ≤ 2 ^ ia)
    (Tt Old G0 : Finset ℕ) (Pc : Finset (ℕ × ℕ))
    (hOld0 : 0 ∈ Old) (hOldB2 : B2 (Old : Set ℕ))
    (hPc : ∀ p ∈ Pc, 0 < p.1 ∧ p.1 < p.2 ∧ p.1 ∈ Old ∧ p.2 ∈ Old)
    (hOldBsh : Bsh (Old : Set ℕ) (Pc : Set (ℕ × ℕ)))
    (hTt : #Tt ≤ σ) (hPc_card : #Pc ≤ σ)
    (hOld_card : 4 * #Old ≤ 2048 ^ ia)
    (hG0O : ∀ g ∈ G0, Q * g ∈ Old) (hG0_card : #G0 ≤ A2 w * 1024 ^ (ia - 1))
    (hFF0 : FF w ∅ Tt G0) :
    ∃ X : Finset ℕ,
      (∀ z ∈ X, Allowed Q Q' b' z ∧ lo w ia < M_Q w * z ∧ M_Q w * z ≤ M_Q w * hi w ib) ∧
      #X ≤ A2 w * 1024 ^ ib ∧
      B2 (oldU Q Old X : Set ℕ) ∧
      Bsh (oldU Q Old X : Set ℕ) (Pc : Set (ℕ × ℕ)) ∧
      FF w ∅ Tt (G0 ∪ X) ∧
      ∀ u, lo w ia ≤ u → u ≤ hi w ib → IsSum w (X : Set ℕ) u := by
  obtain ⟨X, hz, hc, hB2, hBsh, hFF, hcov⟩ :=
    low_run hw hQ hcop hQ' hC Tt Old G0 Pc hOld0 hOldB2 hPc hOldBsh hTt hPc_card
      hOld_card hG0O hG0_card hFF0 (ib - ia)
  have e : ia + (ib - ia) = ib := by omega
  rw [e] at hz hc hcov
  refine ⟨X, hz, ?_, hB2, hBsh, hFF, hcov⟩
  rw [pow_succ'] at hc
  have hmul : A1 w * (1024 * 1024 ^ ib) = 512 * (2 * A1 w * 1024 ^ ib) := by ring
  have h1 : 1023 * #X ≤ 1023 * (2 * A1 w * 1024 ^ ib) := by omega
  have h2 : #X ≤ 2 * A1 w * 1024 ^ ib := Nat.le_of_mul_le_mul_left h1 (by norm_num)
  simpa [A2] using h2

end Erdos881Low.Five

end
