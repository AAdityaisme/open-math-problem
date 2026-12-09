/-
Copyright 2026 The crx-erdos-881 Authors.
SPDX-License-Identifier: Apache-2.0

Adapted for general `w ≥ 5` from `Erdos881/Core_stage*.lean`
and Section `sec:stage` (Proposition `prop:stage`, `lem:R4`, `lem:cover`) of `lower-orders-proof.tex`.
-/
module

public import Erdos881Five.StageR4

@[expose] public section

open Finset Erdos881No

namespace Erdos881Low.Five

private lemma isSum_cast {a b : ℕ} {S : Set ℕ} {n : ℕ} (hs : IsSum a S n) (h : a = b) :
    IsSum b S n := by
  subst h
  exact hs

lemma stage_lem_cover {w T0 : ℕ} (s : State w) (hs : IsState w T0 s)
    {m0 m i2 n_b h1s h2s : ℕ} (hw : w = 4)
    (Heads X1_le X1_gt X2 P X3 H O' : Finset ℕ)
    (hfn : ℕ → ℕ)
    (hO_sub : s.O ⊆ O') (hHeads_sub : Heads ⊆ O')
    (hX_sub : ∀ z ∈ X1_le ∪ X1_gt ∪ X2 ∪ X3, s.Q * z ∈ O')
    (hP_sub : ∀ z ∈ P, s.Q * z ∈ O')
    (hX1_le_cov : ∀ u, lo w s.ia ≤ u → u ≤ hi w m0 → IsSum w (X1_le : Set ℕ) u)
    (hX1_gt_cov : ∀ u, lo w (m0 + 1) ≤ u → u ≤ hi w m → IsSum w (X1_gt : Set ℕ) u)
    (hX2_cov : ∀ u, lo w (m + 1) ≤ u → u ≤ hi w (m + 1) → u ∉ H → IsSum w (X2 : Set ℕ) u)
    (hX3_cov : ∀ u, lo w (m + 2) ≤ u → u ≤ hi w i2 → IsSum w (X3 : Set ℕ) u)
    (hH : ∀ y, y ∈ H ↔ ∃ c1 ∈ s.O ∪ Heads, ∃ c2 ∈ s.O ∪ Heads,
      c1 ≠ s.b ∧ c2 ≠ s.b ∧ s.Q * y + c1 + c2 = n_b)
    (hh1 : h1s ∈ Heads) (hh2 : h2s ∈ Heads)
    (hhfn : ∀ c ∈ (s.O ∪ Heads).erase s.b, (c + s.b) % s.Q ≠ 0 → hfn c ∈ Heads ∧ (c + hfn c) % s.Q = 0)
    (hnb_mod : n_b % s.Q = s.b)
    (hO_ext_Bsh : Bsh ((s.O ∪ Heads : Finset ℕ) : Set ℕ) (s.Pc : Set (ℕ × ℕ)))
    (hP_t1 : ∀ c ∈ (s.O ∪ Heads).erase s.b, (c + s.b) % s.Q ≠ 0 →
      ∃ κ, IsSum (w - 1) (P : Set ℕ) κ ∧ s.Q * κ + s.b + c + hfn c = n_b)
    (hP_t1p : ∀ c ∈ (s.O ∪ Heads).erase s.b, (c + s.b) % s.Q = 0 →
      ∃ κ, IsSum (w - 2) (P : Set ℕ) κ ∧ s.Q * κ + s.b + c + h1s + h2s = n_b)
    (hP_t2 : ∀ c1 ∈ (s.O ∪ Heads).erase s.b, ∀ c2 ∈ (s.O ∪ Heads).erase s.b, (c1 + c2) % s.Q = s.b →
      ∃ κ, IsSum (w - 1) (P : Set ℕ) κ ∧ s.Q * κ + c1 + c2 + h1s + h2s = n_b + s.b)
    {g : ℕ} (hg : s.v < g) (hg' : g ≤ s.Q * hi w i2) :
    IsSum (w + 1) (O' : Set ℕ) g := by
  have hQ : 0 < s.Q := isState_Q_pos hs
  have hb4 : 4 * s.b < s.v := isState_4b_lt_v hw hs
  have F1 : ∀ y, lo w s.ia ≤ y → y ≤ hi w i2 → y ∉ H →
      IsSum w ((X1_le ∪ X1_gt ∪ X2 ∪ X3 : Finset ℕ) : Set ℕ) y := by
    intro y hy1 hy2 hyH
    by_cases hm0 : y ≤ hi w m0
    · exact (hX1_le_cov y hy1 hm0).mono (coe_subset.mpr (by intro x hx; simp [hx]))
    · have hm0_lt : lo w (m0 + 1) ≤ y := by
        have hlt := not_le.mp hm0
        rw [← hi_eq_lo_succ]
        omega
      by_cases hm : y ≤ hi w m
      · exact (hX1_gt_cov y hm0_lt hm).mono (coe_subset.mpr (by intro x hx; simp [hx]))
      · have hm_lt : lo w (m + 1) ≤ y := by
          have hlt := not_le.mp hm
          rw [← hi_eq_lo_succ]
          omega
        by_cases hm1 : y ≤ hi w (m + 1)
        · exact (hX2_cov y hm_lt hm1 hyH).mono (coe_subset.mpr (by intro x hx; simp [hx]))
        · have hm1_lt : lo w (m + 2) ≤ y := by
            have hlt := not_le.mp hm1
            rw [← hi_eq_lo_succ]
            omega
          exact (hX3_cov y hm1_lt hy2).mono (coe_subset.mpr (by intro x hx; simp [hx]))
  have F2 : ∀ c, c % s.Q = g % s.Q → 4 * c ≤ s.v →
      ∃ y, s.Q * y + c = g ∧ lo w s.ia ≤ y ∧ y ≤ hi w i2 := by
    intro c hc h4
    have hcg : c ≤ g := by omega
    obtain ⟨y, hy⟩ : s.Q ∣ g - c := (Nat.modEq_iff_dvd' hcg).mp hc
    have hyg : s.Q * y + c = g := by omega
    refine ⟨y, hyg, ?_, ?_⟩
    · have h1 := hs.lo_le
      have e1 : 4 * s.Q * lo w s.ia = 4 * (s.Q * lo w s.ia) := by ring
      have h2 : s.Q * lo w s.ia ≤ s.Q * y := by omega
      exact Nat.le_of_mul_le_mul_left h2 hQ
    · exact Nat.le_of_mul_le_mul_left (by omega : s.Q * y ≤ s.Q * hi w i2) hQ
  have F3 : ∀ c y, c ∈ s.O → s.Q * y + c = g → lo w s.ia ≤ y → y ≤ hi w i2 → y ∉ H →
      IsSum (w + 1) (O' : Set ℕ) g := by
    intro c y hc hyg hl hh hyH
    rw [← hyg]
    exact isSum_add
      (isSum_scale (F1 y hl hh hyH) fun z hz => mem_coe.mpr (hX_sub z (mem_coe.mp hz)))
      (isSum_one (mem_coe.mpr (hO_sub hc)))
  have F4 : ∀ c ∈ (s.O ∪ Heads).erase s.b, g + c = n_b → IsSum (w + 1) (O' : Set ℕ) g := by
    intro c hc hgc
    by_cases hcb : (c + s.b) % s.Q = 0
    · obtain ⟨κ, hPκ, heq⟩ := hP_t1p c hc hcb
      have eg : g = s.Q * κ + s.b + h1s + h2s := by omega
      rw [eg, add_assoc (s.Q * κ + s.b), add_assoc (s.Q * κ)]
      have hmain := isSum_add
        (isSum_scale hPκ fun z hz => mem_coe.mpr (hP_sub z (mem_coe.mp hz)))
        (isSum_add (isSum_one (mem_coe.mpr (hO_sub hs.b_mem)))
          (isSum_add (isSum_one (mem_coe.mpr (hHeads_sub hh1)))
            (isSum_one (mem_coe.mpr (hHeads_sub hh2)))))
      exact isSum_cast hmain (by omega)
    · obtain ⟨hfn_mem, -⟩ := hhfn c hc hcb
      obtain ⟨κ, hPκ, heq⟩ := hP_t1 c hc hcb
      have eg : g = s.Q * κ + (s.b + hfn c) := by omega
      rw [eg]
      have hmain := isSum_add
        (isSum_scale hPκ fun z hz => mem_coe.mpr (hP_sub z (mem_coe.mp hz)))
        (isSum_add (isSum_one (mem_coe.mpr (hO_sub hs.b_mem)))
          (isSum_one (mem_coe.mpr (hHeads_sub hfn_mem))))
      exact isSum_cast hmain (by omega)
  by_cases hr : g % s.Q = s.b
  · obtain ⟨y, hyg, hl, hh⟩ := F2 s.b (by rw [Nat.mod_eq_of_lt hs.b_lt, hr]) hb4.le
    by_cases hyH : y ∈ H
    · obtain ⟨c1, hc1, c2, hc2, hb1, hb2, heq⟩ := (hH y).mp hyH
      have hc1e : c1 ∈ (s.O ∪ Heads).erase s.b := mem_erase.mpr ⟨hb1, hc1⟩
      have hc2e : c2 ∈ (s.O ∪ Heads).erase s.b := mem_erase.mpr ⟨hb2, hc2⟩
      have hmod : (c1 + c2) % s.Q = s.b := by
        have h1 : (s.Q * y + (c1 + c2)) % s.Q = s.b := by rw [← add_assoc, heq, hnb_mod]
        rwa [Nat.mul_add_mod_self_left] at h1
      obtain ⟨κ, hPκ, heq2⟩ := hP_t2 c1 hc1e c2 hc2e hmod
      have eg : g = s.Q * κ + (h1s + h2s) := by omega
      rw [eg]
      have hmain := isSum_add
        (isSum_scale hPκ fun z hz => mem_coe.mpr (hP_sub z (mem_coe.mp hz)))
        (isSum_add (isSum_one (mem_coe.mpr (hHeads_sub hh1)))
          (isSum_one (mem_coe.mpr (hHeads_sub hh2))))
      exact isSum_cast hmain (by omega)
    · exact F3 s.b y hs.b_mem hyg hl hh hyH
  · obtain ⟨⟨c, c'⟩, hpc, hcr, hc'r⟩ := hs.pc_rich (g % s.Q) (Nat.mod_lt g hQ) hr
    obtain ⟨hc0, hcc', hcO, hc'O⟩ := hs.pc_mem (c, c') hpc
    obtain ⟨hc4, hc'4⟩ := hs.pc_small (c, c') hpc
    obtain ⟨y, hyg, hl, hh⟩ := F2 c hcr hc4
    obtain ⟨y', hyg', hl', hh'⟩ := F2 c' hc'r hc'4
    by_cases hyH : y ∈ H
    · by_cases hyH' : y' ∈ H
      · obtain ⟨c1, h1, c2, h2, hb1, hb2, e1⟩ := (hH y).mp hyH
        obtain ⟨c3, h3, c4, h4, hb3, hb4c, e2⟩ := (hH y').mp hyH'
        have hsum : c1 + c2 + c' = c3 + c4 + c := by omega
        have heqM : ({c1, c2, c'} : Multiset ℕ) = {c3, c4, c} :=
          hO_ext_Bsh hpc c1 (mem_coe.mpr h1) c2 (mem_coe.mpr h2) c3 (mem_coe.mpr h3)
            c4 (mem_coe.mpr h4) hsum
        have hc_in : c ∈ ({c1, c2, c'} : Multiset ℕ) := heqM ▸ (by simp)
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc_in
        rcases hc_in with rfl | rfl | hne
        · exact F4 c2 (mem_erase.mpr ⟨hb2, h2⟩) (by omega)
        · exact F4 c1 (mem_erase.mpr ⟨hb1, h1⟩) (by omega)
        · exact absurd hne hcc'.ne
      · exact F3 c' y' hc'O hyg' hl' hh' hyH'
    · exact F3 c y hcO hyg hl hh hyH

end Erdos881Low.Five

end
