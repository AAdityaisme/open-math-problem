/-
Copyright 2026 The crx-erdos-881 Authors.
SPDX-License-Identifier: Apache-2.0

Adapted from Erdos881/Core_start_state.lean and Erdos881/Core17.lean.
-/
module

public import Erdos881Five.Stage
public import Erdos881.Recursion

public section

open Finset Erdos881No

namespace Erdos881Low.Five

private theorem start_state_B2_zero_one : B2 (({0, 1} : Finset ℕ) : Set ℕ) := by
  have key : ∀ s : Multiset ℕ, (∀ x ∈ s, x ∈ (({0, 1} : Finset ℕ) : Set ℕ) ∧ x ≠ 0) →
      s = Multiset.replicate s.card 1 := by
    intro s hs
    refine Multiset.eq_replicate_card.mpr fun x hx => ?_
    obtain ⟨h1, h2⟩ := hs x hx
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    exact h1.resolve_left h2
  intro s t hs ht _ _ hst
  have es := key s hs
  have et := key t ht
  have hc : s.card = t.card := by
    have h1 : s.sum = s.card := by
      conv_lhs => rw [es]
      simp
    have h2 : t.sum = t.card := by
      conv_lhs => rw [et]
      simp
    omega
  exact es.trans ((congrArg (Multiset.replicate · 1) hc).trans et.symm)

theorem start_state {w : ℕ} (hw : w = 4) : ∃ T0 s, IsState w T0 s := by
  classical
  let R := (range 1024).erase 1
  have hR : #R = 1023 := by
    dsimp only [R]
    rw [card_erase_of_mem (mem_range.mpr (by decide)), card_range]
  obtain ⟨Tr, Pc, hTr, hPc, hcls, hrich, hp, hB, hSh⟩ :=
    exists_translators _ start_state_B2_zero_one (q := 1024) (by decide) 1 R
      (fun r hr => mem_range.mp (erase_subset _ _ hr))
  let Old := ({0, 1} : Finset ℕ) ∪ Tr
  have hOld : #Old ≤ 2048 := by
    have := card_union_le ({0, 1} : Finset ℕ) Tr
    have : #({0, 1} : Finset ℕ) = 2 := by decide
    dsimp only [Old]; omega
  let ia := i0 w + 10
  let ib := Tr.sup id + ia
  have hib : ia ≤ ib := Nat.le_add_left _ _
  have hC : C1 w * (1023 + 1) ≤ 2 ^ ia := by simp [C1, ia, pow_add]
  have hcard : 4 * #Old ≤ 2048 ^ ia := by
    have := Nat.pow_le_pow_right (n := 2048) (by decide) (show 2 ≤ ia by dsimp [ia]; omega)
    norm_num at this
    omega
  have hpc := hPc.trans_eq hR
  have h0 : 0 ∈ Old := mem_union_left _ (by simp)
  obtain ⟨X, hz, hc, hBX, hShX, -, hcov⟩ :=
    prop_low (Q := 1) (Q' := 1024) (b' := 1) hw le_rfl (by decide) le_rfl hib hC
      ∅ Old ∅ Pc h0 hB (fun p h => by
        obtain ⟨h1, h2, h3, h4⟩ := hp p h
        exact ⟨h3, h4, mem_union_right _ h1, mem_union_right _ h2⟩)
      hSh (by simp) hpc hcard (by simp) (by simp) (FF_empty_G (by omega) ∅ ∅)
  let O := oldU 1 Old X
  have hXO : X ⊆ O := fun x hx => mem_union_right _ (mem_image.mpr ⟨x, hx, one_mul x⟩)
  have hTrO : Tr ⊆ O := fun _ hx => mem_union_left _ (mem_union_right _ hx)
  have hzO : 0 ∈ O := mem_union_left _ h0
  have hfour : 4 * Tr.sup id ≤ hi w ib := by
    have ht : Tr.sup id ≤ ib := Nat.le_add_right _ _
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide)
      (show ib + 2 ≤ gamma w * (ib + 1) by
        have hg : 2 ≤ gamma w := by unfold gamma; omega
        have := Nat.mul_le_mul_right (ib + 1) hg
        omega)
    rw [hi_eq_pow]
    rw [pow_add] at hpow
    have := lt_two_pow ib
    omega
  have hHi : 0 < hi w ib := by rw [hi_eq_pow]; positivity
  refine ⟨lo w ia, ⟨O, hi w ib, 1, 1024, ib, Pc⟩, ?_⟩
  refine { zero := hzO, b2 := hBX, bsh := hShX,
           b_mem := mem_union_left _ (mem_union_left _ (by simp)),
           b_pos := Nat.one_pos, b_lt := (by decide : 1 < 1024), Q_ge := le_rfl, pc_card := hpc,
           cover := fun g hl hh => isSum_succ_of_zero hzO
             ((hcov g hl hh).mono (coe_subset.mpr hXO)),
           pc_rich := fun r hr hrb => ?_, pc_mem := fun p h => ?_, pc_small := fun p h => ?_,
           sub := fun x hx => ?_, b_class := fun x hx hm => ?_,
           lo_le := ?_, v_le := ?_, card := ?_, C1_le := ?_ }
  · change x ≤ hi w ib
    change x ∈ oldU 1 (({0, 1} : Finset ℕ) ∪ Tr) X at hx
    simp only [oldU, mem_union, mem_insert, mem_singleton, one_mul, image_id'] at hx
    rcases hx with ((rfl | rfl) | ht) | hX
    · omega
    · omega
    · have : x ≤ Tr.sup id := le_sup (f := id) ht; omega
    · exact Nat.le_of_mul_le_mul_left (hz x hX).2.2 M_Q_pos
  · change x ≡ 1 [MOD 1024] at hm
    change x ∈ oldU 1 (({0, 1} : Finset ℕ) ∪ Tr) X at hx
    simp only [oldU, mem_union, mem_insert, mem_singleton, one_mul, image_id'] at hx
    rcases hx with ((rfl | rfl) | ht) | hX
    · exact False.elim ((by decide : ¬ 0 ≡ 1 [MOD 1024]) hm)
    · rfl
    · exact False.elim ((mem_erase.mp (hcls x ht).2).1 hm)
    · exact False.elim ((hz x hX).1 (by simpa using hm))
  · obtain ⟨h1, h2, h3, h4⟩ := hp p h
    exact ⟨h3, h4, hTrO h1, hTrO h2⟩
  · obtain ⟨h1, h2, _, _⟩ := hp p h
    exact ⟨(Nat.mul_le_mul_left 4 (le_sup (f := id) h1)).trans hfour,
      (Nat.mul_le_mul_left 4 (le_sup (f := id) h2)).trans hfour⟩
  · obtain ⟨c, _, c', _, _, _, h1, h2, h3⟩ := hrich r (mem_erase.mpr ⟨hrb, mem_range.mpr hr⟩)
    exact ⟨(c, c'), h3, h1, h2⟩
  · change 4 * 1024 * lo w ib ≤ 3 * hi w ib
    rw [hi_eq_Lambda_lo, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (ineq_step_c_1024 hw)
  · change 3 * hi w ib ≤ 6 * Lambda w * 1024 * lo w ib
    rw [hi_eq_Lambda_lo, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · change 4 * #O ≤ 2048 ^ ib
    have hU : #O ≤ #Old + #X := card_oldU_le _ _ _
    have h := ineq_St1_vi hw hib
    rw [Nat.mul_assoc 4] at h
    omega
  · exact (C1_le_nu_iff w ib).mpr ((Nat.le_add_right (i0 w) 10).trans hib)

/-- `ResidueTrap 5`: the residue-trap construction at `w = 4` (`order5-proof.tex`). -/
theorem residueTrap_five : Erdos881No.ResidueTrap 5 := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = 4 := ⟨4, rfl⟩
  rw [show (5 : ℕ) = w + 1 by omega]
  obtain ⟨T0, s, hs⟩ := start_state hw
  exact residueTrap_of_stage (κ := c_star w) (IsState w T0) (fun t => (t.O : Set ℕ))
    State.v State.b (by change 0 < D_E w * Lambda w; unfold D_E Lambda; positivity)
    (fun _ h => h.zero) (fun _ h => h.b_mem) (fun _ h => h.b_pos.ne')
    (fun _ h => h.cover) ⟨s, hs⟩ (fun _ h _ hb hb0 => prop_stage hw h hb hb0)

end Erdos881Low.Five

end
