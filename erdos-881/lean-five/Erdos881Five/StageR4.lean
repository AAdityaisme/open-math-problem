/-
Copyright 2026 The crx-erdos-881 Authors.
SPDX-License-Identifier: Apache-2.0

Adapted for general `w ≥ 5` from `Erdos881/Core_stage*.lean`
and Section `sec:stage` (Proposition `prop:stage`, `lem:R4`, `lem:cover`) of `lower-orders-proof.tex`.
-/
module

public import Erdos881Five.StagePrep

/-!
# The three types of residual equation in Lemma R4
-/

@[expose] public section

open Finset Erdos881No

namespace Erdos881Low.Five

/-! ## Sum helpers -/

lemma isSum_add {a c x y : ℕ} {S : Set ℕ} (hx : IsSum a S x) (hy : IsSum c S y) :
    IsSum (a + c) S (x + y) := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  refine ⟨Fin.append f g, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hf j
    · rw [Fin.append_right]; exact hg j
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

lemma isSum_one {x : ℕ} {S : Set ℕ} (hx : x ∈ S) : IsSum 1 S x :=
  ⟨fun _ => x, fun _ => hx, by simp⟩

lemma isSum_scale {h y Q : ℕ} {X S : Set ℕ} (hy : IsSum h X y) (hX : ∀ z ∈ X, Q * z ∈ S) :
    IsSum h S (Q * y) := by
  obtain ⟨f, hf, rfl⟩ := hy
  exact ⟨fun i => Q * f i, fun i => hX _ (hf i), by rw [mul_sum]⟩

lemma isSum_succ_of_zero {h n : ℕ} {S : Set ℕ} (h0 : 0 ∈ S) (hs : IsSum h S n) :
    IsSum (h + 1) S n := by
  obtain ⟨f, hf, hn⟩ := hs
  refine ⟨Fin.cons (α := fun _ => ℕ) 0 f, fun i => ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h0
    · simpa using hf j
  · rw [Fin.sum_univ_succ]
    simpa using hn

lemma bsh_empty (S : Set ℕ) : Bsh S (∅ : Set (ℕ × ℕ)) := by
  intro c c' h
  simp at h

private lemma filter_three_le {Heads : Finset ℕ} {a b h : ℕ} (hh : h ∈ Heads) :
    (({a, b, h} : Multiset ℕ).filter (· ∉ Heads)).card ≤ 2 := by
  have nh : ¬ h ∉ Heads := fun x => x hh
  simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton, nh, ↓reduceIte]
  split_ifs <;> simp

private lemma filter_four_le {Heads : Finset ℕ} {a b h1 h2 : ℕ} (hh1 : h1 ∈ Heads) (hh2 : h2 ∈ Heads) :
    (({a, b, h1, h2} : Multiset ℕ).filter (· ∉ Heads)).card ≤ 2 := by
  have nh1 : ¬ h1 ∉ Heads := fun x => x hh1
  have nh2 : ¬ h2 ∉ Heads := fun x => x hh2
  simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton,
    nh1, nh2, ↓reduceIte]
  split_ifs <;> simp

/-! ## Lemma `lem:R4` verification -/

private lemma stage_type1_caseI {b : ℕ} (B0 Heads : Finset ℕ) (hBB2 : B2 (B0 : Set ℕ))
    (hb0 : 0 < b) (hbH : b ∉ Heads)
    (hlac : ∀ h ∈ Heads, 0 < h ∧ (∀ y ∈ B0, 6 * y < h) ∧ (∀ h' ∈ Heads, h' < h → 6 * h' < h))
    {c h : ℕ} (hc : c ∈ B0 ∪ Heads) (hh : h ∈ Heads) (hbB0 : b ∈ B0)
    (f0 f1 f2 : ℕ) (hf0 : f0 ∈ B0 ∪ Heads) (hf1 : f1 ∈ B0 ∪ Heads) (hf2 : f2 ∈ B0 ∪ Heads)
    (hfb0 : f0 ≠ b) (hfb1 : f1 ≠ b) (hfb2 : f2 ≠ b)
    (hsum : f0 + f1 + f2 = b + c + h) : False := by
  let L : Multiset ℕ := {f0, f1, f2}
  let R : Multiset ℕ := {b, c, h}
  have hL : ∀ x ∈ L, x ∈ (B0 : Set ℕ) ∪ (Heads : Set ℕ) := by
    intro x hx
    simp only [L, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simpa [coe_union] using hf0
    · simpa [coe_union] using hf1
    · simpa [coe_union] using hf2
  have hR : ∀ x ∈ R, x ∈ (B0 : Set ℕ) ∪ (Heads : Set ℕ) := by
    intro x hx
    simp only [R, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Or.inl (mem_coe.mpr hbB0)
    · simpa [coe_union] using hc
    · exact Or.inr (mem_coe.mpr hh)
  have hRn : (R.filter (· ∉ Heads)).card ≤ 2 :=
    filter_three_le hh
  have hsumM : L.sum = R.sum := by
    simp only [L, R, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    omega
  have hbL : b ∉ L := by
    simp only [L, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or]
    exact ⟨hfb0.symm, hfb1.symm, hfb2.symm⟩
  exact stage_R4_caseI hBB2 hb0 hbH hlac hL hR (by simp [L]) (by simp [R]) (by simp [L, R])
    hRn hsumM hbL (by simp [R])

private lemma stage_type1p_caseI {b : ℕ} (B0 Heads : Finset ℕ) (hBB2 : B2 (B0 : Set ℕ))
    (hb0 : 0 < b) (hbH : b ∉ Heads)
    (hlac : ∀ h ∈ Heads, 0 < h ∧ (∀ y ∈ B0, 6 * y < h) ∧ (∀ h' ∈ Heads, h' < h → 6 * h' < h))
    {c h1 h2 : ℕ} (hc : c ∈ B0 ∪ Heads) (hh1 : h1 ∈ Heads) (hh2 : h2 ∈ Heads) (hbB0 : b ∈ B0)
    (f0 f1 f2 f3 : ℕ) (hf0 : f0 ∈ B0 ∪ Heads) (hf1 : f1 ∈ B0 ∪ Heads)
    (hf2 : f2 ∈ B0 ∪ Heads) (hf3 : f3 ∈ B0 ∪ Heads)
    (hfb0 : f0 ≠ b) (hfb1 : f1 ≠ b) (hfb2 : f2 ≠ b) (hfb3 : f3 ≠ b)
    (hsum : f0 + f1 + f2 + f3 = b + c + h1 + h2) : False := by
  let L : Multiset ℕ := {f0, f1, f2, f3}
  let R : Multiset ℕ := {b, c, h1, h2}
  have hL : ∀ x ∈ L, x ∈ (B0 : Set ℕ) ∪ (Heads : Set ℕ) := by
    intro x hx
    simp only [L, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simpa [coe_union] using hf0
    · simpa [coe_union] using hf1
    · simpa [coe_union] using hf2
    · simpa [coe_union] using hf3
  have hR : ∀ x ∈ R, x ∈ (B0 : Set ℕ) ∪ (Heads : Set ℕ) := by
    intro x hx
    simp only [R, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl (mem_coe.mpr hbB0)
    · simpa [coe_union] using hc
    · exact Or.inr (mem_coe.mpr hh1)
    · exact Or.inr (mem_coe.mpr hh2)
  have hRn : (R.filter (· ∉ Heads)).card ≤ 2 :=
    filter_four_le hh1 hh2
  have hsumM : L.sum = R.sum := by
    simp only [L, R, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    omega
  have hbL : b ∉ L := by
    simp only [L, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or]
    exact ⟨hfb0.symm, hfb1.symm, hfb2.symm, hfb3.symm⟩
  exact stage_R4_caseI hBB2 hb0 hbH hlac hL hR (by simp [L]) (by simp [R]) (by simp [L, R])
    hRn hsumM hbL (by simp [R])

private lemma stage_type2_caseI {b : ℕ} (B0 Heads : Finset ℕ) (hBB2 : B2 (B0 : Set ℕ))
    (hb0 : 0 < b) (hbH : b ∉ Heads)
    (hlac : ∀ h ∈ Heads, 0 < h ∧ (∀ y ∈ B0, 6 * y < h) ∧ (∀ h' ∈ Heads, h' < h → 6 * h' < h))
    {c1 c2 h1 h2 : ℕ} (hc1 : c1 ∈ B0 ∪ Heads) (hc2 : c2 ∈ B0 ∪ Heads)
    (hc1b : c1 ≠ b) (hc2b : c2 ≠ b) (hh1 : h1 ∈ Heads) (hh2 : h2 ∈ Heads) (hbB0 : b ∈ B0)
    (f0 f1 f2 : ℕ) (hf0 : f0 ∈ B0 ∪ Heads) (hf1 : f1 ∈ B0 ∪ Heads) (hf2 : f2 ∈ B0 ∪ Heads)
    (hsum : f0 + f1 + f2 + b = c1 + c2 + h1 + h2) : False := by
  let L : Multiset ℕ := {c1, c2, h1, h2}
  let R : Multiset ℕ := {f0, f1, f2, b}
  have hL : ∀ x ∈ L, x ∈ (B0 : Set ℕ) ∪ (Heads : Set ℕ) := by
    intro x hx
    simp only [L, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simpa [coe_union] using hc1
    · simpa [coe_union] using hc2
    · exact Or.inr (mem_coe.mpr hh1)
    · exact Or.inr (mem_coe.mpr hh2)
  have hR : ∀ x ∈ R, x ∈ (B0 : Set ℕ) ∪ (Heads : Set ℕ) := by
    intro x hx
    simp only [R, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simpa [coe_union] using hf0
    · simpa [coe_union] using hf1
    · simpa [coe_union] using hf2
    · exact Or.inl (mem_coe.mpr hbB0)
  have hLn : (L.filter (· ∉ Heads)).card ≤ 2 :=
    filter_four_le hh1 hh2
  have hsumM : L.sum = R.sum := by
    simp only [L, R, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    omega
  have hlac4 : ∀ h ∈ Heads, 0 < h ∧ (∀ y ∈ (B0 : Set ℕ), 4 * y < h) ∧
      (∀ h' ∈ Heads, h' < h → 4 * h' < h) := fun h hh => by
    obtain ⟨h0, hyB, hh'⟩ := hlac h hh
    exact ⟨h0, fun y hy => by have := hyB y (mem_coe.mp hy); omega,
      fun h' hh'm hlt => by have := hh' h' hh'm hlt; omega⟩
  obtain ⟨_, -, _, _, _, hcard_diff⟩ :=
    lac_cancel (by norm_num : 1 ≤ 4) hlac4 hL hR (by simp [L]) (by simp [R]) hsumM
  have hRn : (R.filter (· ∉ Heads)).card ≤ 2 := by
    have hL4 : L.card = 4 := by simp [L]
    have hR4 : R.card = 4 := by simp [R]
    omega
  have hbL : b ∉ L := by
    simp only [L, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or]
    exact ⟨hc1b.symm, hc2b.symm, fun h => hbH (h ▸ hh1), fun h => hbH (h ▸ hh2)⟩
  exact stage_R4_caseI hBB2 hb0 hbH hlac hL hR (by simp [L]) (by simp [R]) (by simp [L, R])
    hRn hsumM hbL (by simp [R])

private lemma stage_not_two_Oext_of_3 {Q b : ℕ} (hb0 : 0 < b) (hbQ : b < Q)
    (O_ext : Finset ℕ) (huniq : ∀ x ∈ O_ext, x ≡ b [MOD Q] → x = b)
    (S2 : Finset ℕ) (hS2 : ∀ x ∈ S2, x ∈ O_ext ∨ ∃ z, x = Q * z)
    (f0 f1 f2 : ℕ) (hf0 : f0 ∈ (S2 : Set ℕ) \ {b}) (hf1 : f1 ∈ (S2 : Set ℕ) \ {b})
    (hf2 : f2 ∈ (S2 : Set ℕ) \ {b}) (hsum : (f0 + f1 + f2) % Q = b) :
    (f0 ∈ O_ext ∧ f1 ∈ O_ext) ∨ (f0 ∈ O_ext ∧ f2 ∈ O_ext) ∨ (f1 ∈ O_ext ∧ f2 ∈ O_ext) := by
  by_contra hcon
  simp only [not_or, not_and] at hcon
  have hmul : ∀ {x}, x ∈ (S2 : Set ℕ) \ {b} → x ∉ O_ext → x % Q = 0 := by
    intro x hx hxO
    rcases hS2 x (mem_coe.mp hx.1) with h1 | ⟨z, rfl⟩
    · exact absurd h1 hxO
    · exact Nat.mul_mod_right Q z
  by_cases h0 : f0 ∈ O_ext
  · have h1m := hmul hf1 (hcon.1 h0)
    have h2m := hmul hf2 (hcon.2.1 h0)
    have hm : f0 % Q = b := by
      rw [← hsum, Nat.add_mod (f0 + f1) f2 Q, Nat.add_mod f0 f1 Q, h1m, h2m]
      simp
    have hmod : f0 ≡ b [MOD Q] := by rw [Nat.ModEq, hm, Nat.mod_eq_of_lt hbQ]
    exact hf0.2 (huniq f0 h0 hmod)
  · have h0m := hmul hf0 h0
    by_cases h1 : f1 ∈ O_ext
    · have h2m := hmul hf2 (hcon.2.2 h1)
      have hm : f1 % Q = b := by
        rw [← hsum, Nat.add_mod (f0 + f1) f2 Q, Nat.add_mod f0 f1 Q, h0m, h2m]
        simp
      have hmod : f1 ≡ b [MOD Q] := by rw [Nat.ModEq, hm, Nat.mod_eq_of_lt hbQ]
      exact hf1.2 (huniq f1 h1 hmod)
    · have h1m := hmul hf1 h1
      by_cases h2 : f2 ∈ O_ext
      · have hm : f2 % Q = b := by
          rw [← hsum, Nat.add_mod (f0 + f1) f2 Q, Nat.add_mod f0 f1 Q, h0m, h1m]
          simp
        have hmod : f2 ≡ b [MOD Q] := by rw [Nat.ModEq, hm, Nat.mod_eq_of_lt hbQ]
        exact hf2.2 (huniq f2 h2 hmod)
      · have h2m := hmul hf2 h2
        have hzb : (0 : ℕ) = b := by
          rw [← hsum, Nat.add_mod (f0 + f1) f2 Q, Nat.add_mod f0 f1 Q, h0m, h1m, h2m]
          simp
        omega

private lemma stage_not_two_Oext_of_4 {Q b : ℕ} (hb0 : 0 < b) (hbQ : b < Q)
    (O_ext : Finset ℕ) (huniq : ∀ x ∈ O_ext, x ≡ b [MOD Q] → x = b)
    (S2 : Finset ℕ) (hS2 : ∀ x ∈ S2, x ∈ O_ext ∨ ∃ z, x = Q * z)
    (f : Fin 4 → ℕ) (hf : ∀ r, f r ∈ (S2 : Set ℕ) \ {b})
    (hsum : (f 0 + f 1 + f 2 + f 3) % Q = b) :
    ∃ a c : Fin 4, a ≠ c ∧ f a ∈ O_ext ∧ f c ∈ O_ext := by
  by_contra hcon
  push Not at hcon
  have hmul : ∀ r, f r ∉ O_ext → f r % Q = 0 := fun r hr => by
    rcases hS2 (f r) (mem_coe.mp (hf r).1) with h1 | ⟨z, hzq⟩
    · exact absurd h1 hr
    · rw [hzq]; exact Nat.mul_mod_right Q z
  have honce : (∃ r, f r ∈ O_ext) → ∃ r₀, f r₀ ∈ O_ext ∧ ∀ r, r ≠ r₀ → f r ∉ O_ext := by
    rintro ⟨r₀, hr₀⟩
    exact ⟨r₀, hr₀, fun r hr hrO => hcon r₀ r hr.symm hr₀ hrO⟩
  by_cases hex : ∃ r, f r ∈ O_ext
  · obtain ⟨r₀, hr₀, hrest⟩ := honce hex
    have hall : (f 0 + f 1 + f 2 + f 3) % Q = f r₀ % Q := by
      have hm : ∀ r, r ≠ r₀ → f r % Q = 0 := fun r hr => hmul r (hrest r hr)
      rw [Nat.add_mod (f 0 + f 1 + f 2) (f 3) Q, Nat.add_mod (f 0 + f 1) (f 2) Q,
        Nat.add_mod (f 0) (f 1) Q]
      fin_cases r₀
      · simp [hm 1 (by decide), hm 2 (by decide), hm 3 (by decide)]
      · simp [hm 0 (by decide), hm 2 (by decide), hm 3 (by decide)]
      · simp [hm 0 (by decide), hm 1 (by decide), hm 3 (by decide)]
      · simp [hm 0 (by decide), hm 1 (by decide), hm 2 (by decide)]
    have hmod : f r₀ ≡ b [MOD Q] := by rw [Nat.ModEq, ← hall, hsum, Nat.mod_eq_of_lt hbQ]
    exact (hf r₀).2 (huniq (f r₀) hr₀ hmod)
  · push Not at hex
    have hzb : (0 : ℕ) = b := by
      rw [Nat.add_mod (f 0 + f 1 + f 2) (f 3) Q, Nat.add_mod (f 0 + f 1) (f 2) Q,
        Nat.add_mod (f 0) (f 1) Q, hmul 0 (hex 0), hmul 1 (hex 1), hmul 2 (hex 2),
        hmul 3 (hex 3)] at hsum
      simpa using hsum
    omega

lemma stage_post_2v {w v Q s_ia m0 z : ℕ} (hw : w = 4) (hQ : 0 < Q) (hm0 : s_ia + 2 ≤ m0)
    (hv_le : 3 * v ≤ 6 * Lambda w * Q * lo w s_ia) (hlo : lo w (m0 + 1) < M_Q w * z) :
    2 * v < Q * z := by
  have hMQ : 4 * M_Q w < Lambda w := by
    have h1 := ineq_step_b hw
    have h2 : 64 ≤ D_mul w := le_max_left _ _
    nlinarith [M_Q_pos (w := w)]
  have hpow : Lambda w ^ 2 * lo w s_ia ≤ lo w (m0 + 1) := by
    unfold lo
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by unfold Lambda; positivity) (by omega)
  have hM_pos : 0 < M_Q w := M_Q_pos
  have hlo_pos : 0 < lo w s_ia := by unfold lo Lambda; positivity
  have hv2 : 2 * v ≤ 4 * Lambda w * Q * lo w s_ia := by
    have e1 : 6 * Lambda w * Q * lo w s_ia = 3 * (2 * Lambda w * Q * lo w s_ia) := by ring
    have e2 : 4 * Lambda w * Q * lo w s_ia = 2 * (2 * Lambda w * Q * lo w s_ia) := by ring
    omega
  have hmul : M_Q w * (2 * v) < M_Q w * (Q * z) := by
    calc M_Q w * (2 * v)
        ≤ M_Q w * (4 * Lambda w * Q * lo w s_ia) := Nat.mul_le_mul_left _ hv2
      _ = (4 * M_Q w) * (Lambda w * lo w s_ia) * Q := by ring
      _ < Lambda w * (Lambda w * lo w s_ia) * Q := by
          have hpos : 0 < Lambda w * lo w s_ia * Q := by unfold Lambda; positivity
          nlinarith
      _ = Q * (Lambda w ^ 2 * lo w s_ia) := by ring
      _ ≤ Q * lo w (m0 + 1) := Nat.mul_le_mul_left Q hpow
      _ < Q * (M_Q w * z) := Nat.mul_lt_mul_of_pos_left hlo hQ
      _ = M_Q w * (Q * z) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma stage_R4_type1_ord {w v Q b m0 : ℕ} (hw : w = 4) (hQ : 0 < Q) (hb0 : 0 < b)
    (O Heads X1_le X_post H Ts F : Finset ℕ) (hOb : b ∈ O) (hOv : ∀ x ∈ O, x ≤ v)
    (hB2_B0 : B2 ((oldU Q O X1_le : Finset ℕ) : Set ℕ)) (hbH : b ∉ Heads)
    (hlac : ∀ h ∈ Heads, 0 < h ∧ 6 * w * Q * hi w m0 < h ∧
      (∀ y ∈ oldU Q O X1_le, 6 * y < h) ∧ (∀ h' ∈ Heads, h' < h → 6 * h' < h))
    (hpost : ∀ z ∈ X_post, 2 * v < Q * z)
    (hFF : FF w H (Ts ∪ F) (X1_le ∪ X_post))
    {c h : ℕ} (hcO : c ∈ (O ∪ Heads).erase b) (hh : h ∈ Heads) (hcb : (c + b) % Q ≠ 0)
    (hF1 : ∀ f1 ∈ (O ∪ Heads).erase b,
      ∀ f2 ∈ (O ∪ Heads).erase b, ∀ y,
      (c + b) % Q ≠ 0 → 2 * w * hi w m0 < y → Q * y + f1 + f2 = b + c + h → y ∈ F)
    (g0 g1 g2 : ℕ) (hg0 : g0 ∈ (O ∪ Heads).erase b) (hg1 : g1 ∈ (O ∪ Heads).erase b)
    (hg2_dec : g2 ∈ oldU Q O X1_le ∪ Heads ∨ ∃ z ∈ X_post, g2 = Q * z) (hg2b : g2 ≠ b)
    (hsum : g0 + g1 + g2 = b + c + h) : False := by
  let B0 := oldU Q O X1_le
  have hlac_B0 : ∀ h' ∈ Heads, 0 < h' ∧ (∀ y ∈ B0, 6 * y < h') ∧
      (∀ h'' ∈ Heads, h'' < h' → 6 * h'' < h') := fun h' hh' => by
    obtain ⟨a1, _, a3, a4⟩ := hlac h' hh'
    exact ⟨a1, a3, a4⟩
  have hO_sub : O ∪ Heads ⊆ B0 ∪ Heads := fun x hx => by
    rcases mem_union.mp hx with h1 | h1
    · exact mem_union_left _ (mem_union_left _ h1)
    · exact mem_union_right _ h1
  rcases hg2_dec with hg2B | ⟨z, hzX, rfl⟩
  · have hc_in := hO_sub (erase_subset _ _ hcO)
    have hg0_in := hO_sub (erase_subset _ _ hg0)
    have hg1_in := hO_sub (erase_subset _ _ hg1)
    exact stage_type1_caseI B0 Heads hB2_B0 hb0 hbH hlac_B0 hc_in hh
      (mem_union_left _ hOb) g0 g1 g2 hg0_in hg1_in hg2B
      (mem_erase.mp hg0).1 (mem_erase.mp hg1).1 hg2b hsum
  · have hlac_O : ∀ h' ∈ Heads, 0 < h' ∧ 6 * w * Q * hi w m0 < h' ∧
        (∀ y ∈ O, 6 * y < h') ∧ (∀ h'' ∈ Heads, h'' < h' → 6 * h'' < h') := fun h' hh' => by
      obtain ⟨a1, a2, a3, a4⟩ := hlac h' hh'
      exact ⟨a1, a2, fun y hyO => a3 y (mem_union_left _ hyO), a4⟩
    let L : Multiset ℕ := {g0, g1}
    let R : Multiset ℕ := {b, c, h}
    have hLO : ∀ x ∈ L, x ∈ (O : Set ℕ) ∪ (Heads : Set ℕ) := fun x hx => by
      simp only [L, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simpa [coe_union] using erase_subset _ _ hg0
      · simpa [coe_union] using erase_subset _ _ hg1
    have hRO : ∀ x ∈ R, x ∈ (O : Set ℕ) ∪ (Heads : Set ℕ) := fun x hx => by
      simp only [R, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl (mem_coe.mpr hOb)
      · simpa [coe_union] using erase_subset _ _ hcO
      · exact Or.inr (mem_coe.mpr hh)
    have hRn : (R.filter (· ∉ Heads)).card ≤ 2 :=
      filter_three_le hh
    have heq : Q * z + L.sum = R.sum := by
      simp only [L, R, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      omega
    have hz_big : 2 * w * hi w m0 < z :=
      stage_R4_caseII O Heads hQ hOv hlac_O hLO hRO (by simp [L]) (by simp [R]) hRn
        (hpost z hzX) heq
    have hzF : z ∈ F := hF1 g0 hg0 g1 hg1 z hcb hz_big (by omega)
    have hz_not := (hFF {z} fun x hx => by
      rw [Multiset.mem_singleton.mp hx]
      exact mem_union_right _ hzX).1 (by simp) (by simp; omega)
    exact hz_not (mem_union_right _ hzF)

private lemma stage_R4_type2_ord {w v Q b m0 : ℕ} (hw : w = 4) (hQ : 0 < Q) (hb0 : 0 < b)
    (O Heads X1_le X_post H Ts F : Finset ℕ) (hOb : b ∈ O) (hOv : ∀ x ∈ O, x ≤ v)
    (hB2_B0 : B2 ((oldU Q O X1_le : Finset ℕ) : Set ℕ)) (hbH : b ∉ Heads)
    (hlac : ∀ h ∈ Heads, 0 < h ∧ 6 * w * Q * hi w m0 < h ∧
      (∀ y ∈ oldU Q O X1_le, 6 * y < h) ∧ (∀ h' ∈ Heads, h' < h → 6 * h' < h))
    (hpost : ∀ z ∈ X_post, 2 * v < Q * z)
    (hFF : FF w H (Ts ∪ F) (X1_le ∪ X_post))
    {c1 c2 h1s h2s : ℕ} (hc1O : c1 ∈ (O ∪ Heads).erase b) (hc2O : c2 ∈ (O ∪ Heads).erase b)
    (hh1 : h1s ∈ Heads) (hh2 : h2s ∈ Heads) (hmod : (c1 + c2) % Q = b)
    (hF3 : ∀ c1' ∈ (O ∪ Heads).erase b, ∀ c2' ∈ (O ∪ Heads).erase b,
      ∀ f1 ∈ (O ∪ Heads).erase b, ∀ f2 ∈ (O ∪ Heads).erase b, ∀ y,
      (c1' + c2') % Q = b → 2 * w * hi w m0 < y →
      Q * y + b + f1 + f2 = c1' + c2' + h1s + h2s → y ∈ F)
    (g0 g1 g2 : ℕ) (hg0 : g0 ∈ (O ∪ Heads).erase b) (hg1 : g1 ∈ (O ∪ Heads).erase b)
    (hg2_dec : g2 ∈ oldU Q O X1_le ∪ Heads ∨ ∃ z ∈ X_post, g2 = Q * z)
    (hsum : g0 + g1 + g2 + b = c1 + c2 + h1s + h2s) : False := by
  let B0 := oldU Q O X1_le
  have hlac_B0 : ∀ h' ∈ Heads, 0 < h' ∧ (∀ y ∈ B0, 6 * y < h') ∧
      (∀ h'' ∈ Heads, h'' < h' → 6 * h'' < h') := fun h' hh' => by
    obtain ⟨a1, _, a3, a4⟩ := hlac h' hh'
    exact ⟨a1, a3, a4⟩
  have hO_sub : O ∪ Heads ⊆ B0 ∪ Heads := fun x hx => by
    rcases mem_union.mp hx with h1 | h1
    · exact mem_union_left _ (mem_union_left _ h1)
    · exact mem_union_right _ h1
  rcases hg2_dec with hg2B | ⟨z, hzX, rfl⟩
  · exact stage_type2_caseI B0 Heads hB2_B0 hb0 hbH hlac_B0
      (hO_sub (erase_subset _ _ hc1O)) (hO_sub (erase_subset _ _ hc2O))
      (mem_erase.mp hc1O).1 (mem_erase.mp hc2O).1 hh1 hh2 (mem_union_left _ hOb)
      g0 g1 g2 (hO_sub (erase_subset _ _ hg0)) (hO_sub (erase_subset _ _ hg1)) hg2B hsum
  · have hlac_O : ∀ h' ∈ Heads, 0 < h' ∧ 6 * w * Q * hi w m0 < h' ∧
        (∀ y ∈ O, 6 * y < h') ∧ (∀ h'' ∈ Heads, h'' < h' → 6 * h'' < h') := fun h' hh' => by
      obtain ⟨a1, a2, a3, a4⟩ := hlac h' hh'
      exact ⟨a1, a2, fun y hyO => a3 y (mem_union_left _ hyO), a4⟩
    let L : Multiset ℕ := {b, g0, g1}
    let R : Multiset ℕ := {c1, c2, h1s, h2s}
    have hLO : ∀ x ∈ L, x ∈ (O : Set ℕ) ∪ (Heads : Set ℕ) := fun x hx => by
      simp only [L, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl (mem_coe.mpr hOb)
      · simpa [coe_union] using erase_subset _ _ hg0
      · simpa [coe_union] using erase_subset _ _ hg1
    have hRO : ∀ x ∈ R, x ∈ (O : Set ℕ) ∪ (Heads : Set ℕ) := fun x hx => by
      simp only [R, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simpa [coe_union] using erase_subset _ _ hc1O
      · simpa [coe_union] using erase_subset _ _ hc2O
      · exact Or.inr (mem_coe.mpr hh1)
      · exact Or.inr (mem_coe.mpr hh2)
    have hRn : (R.filter (· ∉ Heads)).card ≤ 2 :=
      filter_four_le hh1 hh2
    have heq : Q * z + L.sum = R.sum := by
      simp only [L, R, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
      omega
    have hz_big : 2 * w * hi w m0 < z :=
      stage_R4_caseII O Heads hQ hOv hlac_O hLO hRO (by simp [L]) (by simp [R]) hRn
        (hpost z hzX) heq
    have hzF : z ∈ F := hF3 c1 hc1O c2 hc2O g0 hg0 g1 hg1 z hmod hz_big (by omega)
    have hz_not := (hFF {z} fun x hx => by
      rw [Multiset.mem_singleton.mp hx]
      exact mem_union_right _ hzX).1 (by simp) (by simp; omega)
    exact hz_not (mem_union_right _ hzF)

private lemma stage_R4_type1p_ord {w v Q b m0 : ℕ} (hw : w = 4) (hQ : 0 < Q) (hb0 : 0 < b)
    (O Heads X1_le X_post H Ts F : Finset ℕ) (hOb : b ∈ O) (hOv : ∀ x ∈ O, x ≤ v)
    (hB2_B0 : B2 ((oldU Q O X1_le : Finset ℕ) : Set ℕ)) (hbH : b ∉ Heads)
    (hlac : ∀ h ∈ Heads, 0 < h ∧ 6 * w * Q * hi w m0 < h ∧
      (∀ y ∈ oldU Q O X1_le, 6 * y < h) ∧ (∀ h' ∈ Heads, h' < h → 6 * h' < h))
    (hpost : ∀ z ∈ X_post, 2 * v < Q * z)
    (hFF : FF w H (Ts ∪ F) (X1_le ∪ X_post))
    {c h1s h2s : ℕ} (hcO : c ∈ (O ∪ Heads).erase b) (hh1 : h1s ∈ Heads) (hh2 : h2s ∈ Heads)
    (hmod : (c + b) % Q = 0)
    (hF2a : ∀ c' ∈ (O ∪ Heads).erase b, ∀ f1 ∈ (O ∪ Heads).erase b,
      ∀ f2 ∈ (O ∪ Heads).erase b, ∀ f3 ∈ (O ∪ Heads).erase b, ∀ y,
      (c' + b) % Q = 0 → 2 * w * hi w m0 < y → Q * y + f1 + f2 + f3 = b + c' + h1s + h2s → y ∈ F)
    (hF2b : ∀ c' ∈ (O ∪ Heads).erase b, ∀ f1 ∈ (O ∪ Heads).erase b,
      ∀ f2 ∈ (O ∪ Heads).erase b, ∀ y,
      (c' + b) % Q = 0 → 2 * w * hi w m0 < y → Q * y + f1 + f2 = b + c' + h1s + h2s → y ∈ F)
    (S2 : Finset ℕ) (hS2_eq : S2 = oldU Q (O ∪ Heads) (X1_le ∪ X_post))
    (g0 g1 g2 g3 : ℕ) (hg0 : g0 ∈ (O ∪ Heads).erase b) (hg1 : g1 ∈ (O ∪ Heads).erase b)
    (hg2 : g2 ∈ (S2 : Set ℕ) \ {b}) (hg3 : g3 ∈ (S2 : Set ℕ) \ {b})
    (hsum : g0 + g1 + g2 + g3 = b + c + h1s + h2s) : False := by
  let B0 := oldU Q O X1_le
  have hlac_B0 : ∀ h' ∈ Heads, 0 < h' ∧ (∀ y ∈ B0, 6 * y < h') ∧
      (∀ h'' ∈ Heads, h'' < h' → 6 * h'' < h') := fun h' hh' => by
    obtain ⟨a1, _, a3, a4⟩ := hlac h' hh'
    exact ⟨a1, a3, a4⟩
  have hlac_O : ∀ h' ∈ Heads, 0 < h' ∧ 6 * w * Q * hi w m0 < h' ∧
      (∀ y ∈ O, 6 * y < h') ∧ (∀ h'' ∈ Heads, h'' < h' → 6 * h'' < h') := fun h' hh' => by
    obtain ⟨a1, a2, a3, a4⟩ := hlac h' hh'
    exact ⟨a1, a2, fun y hyO => a3 y (mem_union_left _ hyO), a4⟩
  have hO_sub : O ∪ Heads ⊆ B0 ∪ Heads := fun x hx => by
    rcases mem_union.mp hx with h1 | h1
    · exact mem_union_left _ (mem_union_left _ h1)
    · exact mem_union_right _ h1
  have hS2_dec : ∀ x ∈ (S2 : Set ℕ) \ {b},
      (x ∈ B0 ∪ Heads ∨ ∃ z ∈ X_post, x = Q * z) ∧
      (x ∈ (O ∪ Heads).erase b ∨ ∃ z ∈ X1_le ∪ X_post, x = Q * z) := by
    intro x hx
    rw [hS2_eq] at hx
    rcases mem_union.mp (mem_coe.mp hx.1) with h1 | h1
    · exact ⟨Or.inl (hO_sub h1), Or.inl (mem_erase.mpr ⟨hx.2, h1⟩)⟩
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp h1
      refine ⟨?_, Or.inr ⟨z, hz, rfl⟩⟩
      rcases mem_union.mp hz with hz1 | hz2
      · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hz1)))
      · exact Or.inr ⟨z, hz2, rfl⟩
  let R : Multiset ℕ := {b, c, h1s, h2s}
  have hRO : ∀ x ∈ R, x ∈ (O : Set ℕ) ∪ (Heads : Set ℕ) := fun x hx => by
    simp only [R, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl (mem_coe.mpr hOb)
    · simpa [coe_union] using erase_subset _ _ hcO
    · exact Or.inr (mem_coe.mpr hh1)
    · exact Or.inr (mem_coe.mpr hh2)
  have hRn : (R.filter (· ∉ Heads)).card ≤ 2 :=
    filter_four_le hh1 hh2
  have run_post : ∀ x1 : ℕ, x1 ∈ (S2 : Set ℕ) \ {b} → ∀ z ∈ X_post,
      g0 + g1 + x1 + Q * z = b + c + h1s + h2s → False := by
    intro x1 hx1 z hzX hsum'
    rcases (hS2_dec x1 hx1).2 with hx1O | ⟨z1, hz1, rfl⟩
    · let L : Multiset ℕ := {g0, g1, x1}
      have hLO : ∀ x ∈ L, x ∈ (O : Set ℕ) ∪ (Heads : Set ℕ) := fun x hx => by
        simp only [L, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · simpa [coe_union] using erase_subset _ _ hg0
        · simpa [coe_union] using erase_subset _ _ hg1
        · simpa [coe_union] using erase_subset _ _ hx1O
      have heq : Q * z + L.sum = R.sum := by
        simp only [L, R, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
        omega
      have hz_big : 2 * w * hi w m0 < z :=
        stage_R4_caseII O Heads hQ hOv hlac_O hLO hRO (by simp [L]) (by simp [R]) hRn
          (hpost z hzX) heq
      have hzF : z ∈ F := hF2a c hcO g0 hg0 g1 hg1 x1 hx1O z hmod hz_big (by omega)
      have hz_not := (hFF {z} fun x hx => by
        rw [Multiset.mem_singleton.mp hx]
        exact mem_union_right _ hzX).1 (by simp) (by simp; omega)
      exact hz_not (mem_union_right _ hzF)
    · let L : Multiset ℕ := {g0, g1}
      have hLO : ∀ x ∈ L, x ∈ (O : Set ℕ) ∪ (Heads : Set ℕ) := fun x hx => by
        simp only [L, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · simpa [coe_union] using erase_subset _ _ hg0
        · simpa [coe_union] using erase_subset _ _ hg1
      have heq : Q * (z1 + z) + L.sum = R.sum := by
        simp only [L, R, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
        nlinarith
      have hy2v : 2 * v < Q * (z1 + z) := by
        have hle : Q * z ≤ Q * (z1 + z) := Nat.mul_le_mul_left Q (Nat.le_add_left z z1)
        exact lt_of_lt_of_le (hpost z hzX) hle
      have hy_big : 2 * w * hi w m0 < z1 + z :=
        stage_R4_caseII O Heads hQ hOv hlac_O hLO hRO (by simp [L]) (by simp [R]) hRn hy2v heq
      have hyF : z1 + z ∈ F := hF2b c hcO g0 hg0 g1 hg1 (z1 + z) hmod hy_big (by nlinarith)
      have hy_not := (hFF {z1, z} fun x hx => by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hz1
        · exact mem_union_right _ hzX).1 (by simp) (by simp; omega)
      refine hy_not (mem_union_right _ ?_)
      simpa [Multiset.sum_cons, Multiset.sum_singleton] using hyF
  rcases (hS2_dec g2 hg2).1 with hg2B | ⟨z, hzX, rfl⟩
  · rcases (hS2_dec g3 hg3).1 with hg3B | ⟨z, hzX, rfl⟩
    · exact stage_type1p_caseI B0 Heads hB2_B0 hb0 hbH hlac_B0
        (hO_sub (erase_subset _ _ hcO)) hh1 hh2 (mem_union_left _ hOb)
        g0 g1 g2 g3 (hO_sub (erase_subset _ _ hg0)) (hO_sub (erase_subset _ _ hg1))
        hg2B hg3B (mem_erase.mp hg0).1 (mem_erase.mp hg1).1 hg2.2 hg3.2 hsum
    · exact run_post g2 hg2 z hzX hsum
  · exact run_post g3 hg3 z hzX (by omega)

lemma stage_lem_R4_type1 {w v Q b m0 : ℕ} (hw : w = 4) (hQ : 0 < Q) (hb0 : 0 < b)
    (hbQ : b < Q) (O Heads X1_le X_post H Ts F : Finset ℕ) (hOb : b ∈ O) (hOv : ∀ x ∈ O, x ≤ v)
    (huniq_ext : ∀ x ∈ O ∪ Heads, x ≡ b [MOD Q] → x = b)
    (hB2_B0 : B2 ((oldU Q O X1_le : Finset ℕ) : Set ℕ)) (hbH : b ∉ Heads)
    (hlac : ∀ h ∈ Heads, 0 < h ∧ 6 * w * Q * hi w m0 < h ∧
      (∀ y ∈ oldU Q O X1_le, 6 * y < h) ∧ (∀ h' ∈ Heads, h' < h → 6 * h' < h))
    (hpost : ∀ z ∈ X_post, 2 * v < Q * z) (hFF : FF w H (Ts ∪ F) (X1_le ∪ X_post))
    {c h : ℕ} (hcO : c ∈ (O ∪ Heads).erase b) (hh : h ∈ Heads) (hcb : (c + b) % Q ≠ 0)
    (hch : (c + h) % Q = 0)
    (hF1 : ∀ f1 ∈ (O ∪ Heads).erase b,
      ∀ f2 ∈ (O ∪ Heads).erase b, ∀ y,
      (c + b) % Q ≠ 0 → 2 * w * hi w m0 < y → Q * y + f1 + f2 = b + c + h → y ∈ F)
    (S2 : Finset ℕ) (hS2_eq : S2 = oldU Q (O ∪ Heads) (X1_le ∪ X_post))
    (f0 f1 f2 : ℕ) (hf0 : f0 ∈ (S2 : Set ℕ) \ {b}) (hf1 : f1 ∈ (S2 : Set ℕ) \ {b})
    (hf2 : f2 ∈ (S2 : Set ℕ) \ {b}) (hsum : f0 + f1 + f2 = b + c + h) : False := by
  have hS2_cls : ∀ x ∈ S2, x ∈ O ∪ Heads ∨ ∃ z, x = Q * z := fun x hx => by
    rw [hS2_eq] at hx
    rcases mem_union.mp hx with h1 | h1
    · exact Or.inl h1
    · obtain ⟨z, _, rfl⟩ := mem_image.mp h1
      exact Or.inr ⟨z, rfl⟩
  have hmod : (f0 + f1 + f2) % Q = b := by
    rw [hsum, show b + c + h = b + (c + h) by omega, Nat.add_mod, hch, add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt hbQ]
  have h2 := stage_not_two_Oext_of_3 hb0 hbQ (O ∪ Heads) huniq_ext S2 hS2_cls f0 f1 f2 hf0 hf1 hf2
    hmod
  have dec : ∀ x ∈ (S2 : Set ℕ) \ {b}, x ∈ oldU Q O X1_le ∪ Heads ∨ ∃ z ∈ X_post, x = Q * z := by
    intro x hx
    rw [hS2_eq] at hx
    rcases mem_union.mp (mem_coe.mp hx.1) with h1 | h1
    · rcases mem_union.mp h1 with hO | hH
      · exact Or.inl (mem_union_left _ (mem_union_left _ hO))
      · exact Or.inl (mem_union_right _ hH)
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp h1
      rcases mem_union.mp hz with hz1 | hz2
      · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hz1)))
      · exact Or.inr ⟨z, hz2, rfl⟩
  rcases h2 with ⟨h0, h1⟩ | ⟨h0, h2'⟩ | ⟨h1, h2'⟩
  · exact stage_R4_type1_ord hw hQ hb0 O Heads X1_le X_post H Ts F hOb hOv hB2_B0 hbH hlac hpost
      hFF hcO hh hcb hF1 f0 f1 f2 (mem_erase.mpr ⟨hf0.2, h0⟩) (mem_erase.mpr ⟨hf1.2, h1⟩)
      (dec f2 hf2) hf2.2 hsum
  · exact stage_R4_type1_ord hw hQ hb0 O Heads X1_le X_post H Ts F hOb hOv hB2_B0 hbH hlac hpost
      hFF hcO hh hcb hF1 f0 f2 f1 (mem_erase.mpr ⟨hf0.2, h0⟩) (mem_erase.mpr ⟨hf2.2, h2'⟩)
      (dec f1 hf1) hf1.2 (by omega)
  · exact stage_R4_type1_ord hw hQ hb0 O Heads X1_le X_post H Ts F hOb hOv hB2_B0 hbH hlac hpost
      hFF hcO hh hcb hF1 f1 f2 f0 (mem_erase.mpr ⟨hf1.2, h1⟩) (mem_erase.mpr ⟨hf2.2, h2'⟩)
      (dec f0 hf0) hf0.2 (by omega)

lemma stage_lem_R4_type2 {w v Q b m0 : ℕ} (hw : w = 4) (hQ : 0 < Q) (hb0 : 0 < b)
    (hbQ : b < Q) (O Heads X1_le X_post H Ts F : Finset ℕ) (hOb : b ∈ O) (hOv : ∀ x ∈ O, x ≤ v)
    (huniq_ext : ∀ x ∈ O ∪ Heads, x ≡ b [MOD Q] → x = b)
    (hB2_B0 : B2 ((oldU Q O X1_le : Finset ℕ) : Set ℕ)) (hbH : b ∉ Heads)
    (hlac : ∀ h ∈ Heads, 0 < h ∧ 6 * w * Q * hi w m0 < h ∧
      (∀ y ∈ oldU Q O X1_le, 6 * y < h) ∧ (∀ h' ∈ Heads, h' < h → 6 * h' < h))
    (hpost : ∀ z ∈ X_post, 2 * v < Q * z) (hFF : FF w H (Ts ∪ F) (X1_le ∪ X_post))
    {c1 c2 h1s h2s : ℕ} (hc1O : c1 ∈ (O ∪ Heads).erase b) (hc2O : c2 ∈ (O ∪ Heads).erase b)
    (hh1 : h1s ∈ Heads) (hh2 : h2s ∈ Heads) (hmod_c : (c1 + c2) % Q = b)
    (hmod_h : (h1s + h2s) % Q = b)
    (hF3 : ∀ c1' ∈ (O ∪ Heads).erase b, ∀ c2' ∈ (O ∪ Heads).erase b,
      ∀ f1 ∈ (O ∪ Heads).erase b, ∀ f2 ∈ (O ∪ Heads).erase b, ∀ y,
      (c1' + c2') % Q = b → 2 * w * hi w m0 < y →
      Q * y + b + f1 + f2 = c1' + c2' + h1s + h2s → y ∈ F)
    (S2 : Finset ℕ) (hS2_eq : S2 = oldU Q (O ∪ Heads) (X1_le ∪ X_post))
    (f0 f1 f2 : ℕ) (hf0 : f0 ∈ (S2 : Set ℕ) \ {b}) (hf1 : f1 ∈ (S2 : Set ℕ) \ {b})
    (hf2 : f2 ∈ (S2 : Set ℕ) \ {b}) (hsum : f0 + f1 + f2 + b = c1 + c2 + h1s + h2s) : False := by
  have hS2_cls : ∀ x ∈ S2, x ∈ O ∪ Heads ∨ ∃ z, x = Q * z := fun x hx => by
    rw [hS2_eq] at hx
    rcases mem_union.mp hx with h1 | h1
    · exact Or.inl h1
    · obtain ⟨z, _, rfl⟩ := mem_image.mp h1
      exact Or.inr ⟨z, rfl⟩
  have hmod : (f0 + f1 + f2) % Q = b := by
    have hrhs : (c1 + c2 + h1s + h2s) % Q = (b + b) % Q := by
      rw [show c1 + c2 + h1s + h2s = (c1 + c2) + (h1s + h2s) by omega, Nat.add_mod,
        hmod_c, hmod_h]
    have h1 : (f0 + f1 + f2 + b) % Q = (b + b) % Q := hsum ▸ hrhs
    have h2 : f0 + f1 + f2 + b ≡ b + b [MOD Q] := h1
    have h3 : f0 + f1 + f2 ≡ b [MOD Q] := Nat.ModEq.add_right_cancel' b h2
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hbQ] at h3
  have h2 := stage_not_two_Oext_of_3 hb0 hbQ (O ∪ Heads) huniq_ext S2 hS2_cls f0 f1 f2 hf0 hf1 hf2
    hmod
  have dec : ∀ x ∈ (S2 : Set ℕ) \ {b}, x ∈ oldU Q O X1_le ∪ Heads ∨ ∃ z ∈ X_post, x = Q * z := by
    intro x hx
    rw [hS2_eq] at hx
    rcases mem_union.mp (mem_coe.mp hx.1) with h1 | h1
    · rcases mem_union.mp h1 with hO | hH
      · exact Or.inl (mem_union_left _ (mem_union_left _ hO))
      · exact Or.inl (mem_union_right _ hH)
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp h1
      rcases mem_union.mp hz with hz1 | hz2
      · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hz1)))
      · exact Or.inr ⟨z, hz2, rfl⟩
  rcases h2 with ⟨h0, h1⟩ | ⟨h0, h2'⟩ | ⟨h1, h2'⟩
  · exact stage_R4_type2_ord hw hQ hb0 O Heads X1_le X_post H Ts F hOb hOv hB2_B0 hbH hlac hpost
      hFF hc1O hc2O hh1 hh2 hmod_c hF3 f0 f1 f2 (mem_erase.mpr ⟨hf0.2, h0⟩)
      (mem_erase.mpr ⟨hf1.2, h1⟩) (dec f2 hf2) hsum
  · exact stage_R4_type2_ord hw hQ hb0 O Heads X1_le X_post H Ts F hOb hOv hB2_B0 hbH hlac hpost
      hFF hc1O hc2O hh1 hh2 hmod_c hF3 f0 f2 f1 (mem_erase.mpr ⟨hf0.2, h0⟩)
      (mem_erase.mpr ⟨hf2.2, h2'⟩) (dec f1 hf1) (by omega)
  · exact stage_R4_type2_ord hw hQ hb0 O Heads X1_le X_post H Ts F hOb hOv hB2_B0 hbH hlac hpost
      hFF hc1O hc2O hh1 hh2 hmod_c hF3 f1 f2 f0 (mem_erase.mpr ⟨hf1.2, h1⟩)
      (mem_erase.mpr ⟨hf2.2, h2'⟩) (dec f0 hf0) (by omega)

lemma stage_lem_R4_type1p {w v Q b m0 : ℕ} (hw : w = 4) (hQ : 0 < Q) (hb0 : 0 < b)
    (hbQ : b < Q) (O Heads X1_le X_post H Ts F : Finset ℕ) (hOb : b ∈ O) (hOv : ∀ x ∈ O, x ≤ v)
    (huniq_ext : ∀ x ∈ O ∪ Heads, x ≡ b [MOD Q] → x = b)
    (hB2_B0 : B2 ((oldU Q O X1_le : Finset ℕ) : Set ℕ)) (hbH : b ∉ Heads)
    (hlac : ∀ h ∈ Heads, 0 < h ∧ 6 * w * Q * hi w m0 < h ∧
      (∀ y ∈ oldU Q O X1_le, 6 * y < h) ∧ (∀ h' ∈ Heads, h' < h → 6 * h' < h))
    (hpost : ∀ z ∈ X_post, 2 * v < Q * z) (hFF : FF w H (Ts ∪ F) (X1_le ∪ X_post))
    {c h1s h2s : ℕ} (hcO : c ∈ (O ∪ Heads).erase b) (hh1 : h1s ∈ Heads) (hh2 : h2s ∈ Heads)
    (hmod_c : (c + b) % Q = 0) (hmod_h : (h1s + h2s) % Q = b)
    (hF2a : ∀ c' ∈ (O ∪ Heads).erase b, ∀ f1 ∈ (O ∪ Heads).erase b,
      ∀ f2 ∈ (O ∪ Heads).erase b, ∀ f3 ∈ (O ∪ Heads).erase b, ∀ y,
      (c' + b) % Q = 0 → 2 * w * hi w m0 < y → Q * y + f1 + f2 + f3 = b + c' + h1s + h2s → y ∈ F)
    (hF2b : ∀ c' ∈ (O ∪ Heads).erase b, ∀ f1 ∈ (O ∪ Heads).erase b,
      ∀ f2 ∈ (O ∪ Heads).erase b, ∀ y,
      (c' + b) % Q = 0 → 2 * w * hi w m0 < y → Q * y + f1 + f2 = b + c' + h1s + h2s → y ∈ F)
    (S2 : Finset ℕ) (hS2_eq : S2 = oldU Q (O ∪ Heads) (X1_le ∪ X_post))
    (f : Fin 4 → ℕ) (hf : ∀ r, f r ∈ (S2 : Set ℕ) \ {b})
    (hsum : f 0 + f 1 + f 2 + f 3 = b + c + h1s + h2s) : False := by
  have hS2_cls : ∀ x ∈ S2, x ∈ O ∪ Heads ∨ ∃ z, x = Q * z := fun x hx => by
    rw [hS2_eq] at hx
    rcases mem_union.mp hx with h1 | h1
    · exact Or.inl h1
    · obtain ⟨z, _, rfl⟩ := mem_image.mp h1
      exact Or.inr ⟨z, rfl⟩
  have hmod : (f 0 + f 1 + f 2 + f 3) % Q = b := by
    rw [hsum, show b + c + h1s + h2s = (c + b) + (h1s + h2s) by omega, Nat.add_mod,
      hmod_c, hmod_h, zero_add, Nat.mod_eq_of_lt hbQ]
  obtain ⟨a, d, had, haO, hdO⟩ := stage_not_two_Oext_of_4 hb0 hbQ (O ∪ Heads) huniq_ext S2 hS2_cls
    f hf hmod
  have run := stage_R4_type1p_ord hw hQ hb0 O Heads X1_le X_post H Ts F hOb hOv hB2_B0 hbH hlac
    hpost hFF hcO hh1 hh2 hmod_c hF2a hF2b S2 hS2_eq
  fin_cases a <;> fin_cases d
  · exact absurd rfl had
  · exact run (f 0) (f 1) (f 2) (f 3) (mem_erase.mpr ⟨(hf 0).2, haO⟩)
      (mem_erase.mpr ⟨(hf 1).2, hdO⟩) (hf 2) (hf 3) hsum
  · exact run (f 0) (f 2) (f 1) (f 3) (mem_erase.mpr ⟨(hf 0).2, haO⟩)
      (mem_erase.mpr ⟨(hf 2).2, hdO⟩) (hf 1) (hf 3) (by omega)
  · exact run (f 0) (f 3) (f 1) (f 2) (mem_erase.mpr ⟨(hf 0).2, haO⟩)
      (mem_erase.mpr ⟨(hf 3).2, hdO⟩) (hf 1) (hf 2) (by omega)
  · exact run (f 1) (f 0) (f 2) (f 3) (mem_erase.mpr ⟨(hf 1).2, haO⟩)
      (mem_erase.mpr ⟨(hf 0).2, hdO⟩) (hf 2) (hf 3) (by omega)
  · exact absurd rfl had
  · exact run (f 1) (f 2) (f 0) (f 3) (mem_erase.mpr ⟨(hf 1).2, haO⟩)
      (mem_erase.mpr ⟨(hf 2).2, hdO⟩) (hf 0) (hf 3) (by omega)
  · exact run (f 1) (f 3) (f 0) (f 2) (mem_erase.mpr ⟨(hf 1).2, haO⟩)
      (mem_erase.mpr ⟨(hf 3).2, hdO⟩) (hf 0) (hf 2) (by omega)
  · exact run (f 2) (f 0) (f 1) (f 3) (mem_erase.mpr ⟨(hf 2).2, haO⟩)
      (mem_erase.mpr ⟨(hf 0).2, hdO⟩) (hf 1) (hf 3) (by omega)
  · exact run (f 2) (f 1) (f 0) (f 3) (mem_erase.mpr ⟨(hf 2).2, haO⟩)
      (mem_erase.mpr ⟨(hf 1).2, hdO⟩) (hf 0) (hf 3) (by omega)
  · exact absurd rfl had
  · exact run (f 2) (f 3) (f 0) (f 1) (mem_erase.mpr ⟨(hf 2).2, haO⟩)
      (mem_erase.mpr ⟨(hf 3).2, hdO⟩) (hf 0) (hf 1) (by omega)
  · exact run (f 3) (f 0) (f 1) (f 2) (mem_erase.mpr ⟨(hf 3).2, haO⟩)
      (mem_erase.mpr ⟨(hf 0).2, hdO⟩) (hf 1) (hf 2) (by omega)
  · exact run (f 3) (f 1) (f 0) (f 2) (mem_erase.mpr ⟨(hf 3).2, haO⟩)
      (mem_erase.mpr ⟨(hf 1).2, hdO⟩) (hf 0) (hf 2) (by omega)
  · exact run (f 3) (f 2) (f 0) (f 1) (mem_erase.mpr ⟨(hf 3).2, haO⟩)
      (mem_erase.mpr ⟨(hf 2).2, hdO⟩) (hf 0) (hf 1) (by omega)
  · exact absurd rfl had

end Erdos881Low.Five

end
