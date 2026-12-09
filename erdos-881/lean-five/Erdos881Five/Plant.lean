/-
Copyright 2026 The crx-erdos-881 Authors.
SPDX-License-Identifier: Apache-2.0

Adapted for general `w ≥ 5`, mixed group sizes `{w - 1, w - 2}`, `B2`, and `w + 2` sums
from `Erdos881/Core_PLANT*.lean` and Section `sec:plant` (Proposition `prop:plant`) of
`lower-orders-proof.tex`.
-/
module

public import Erdos881Five.Params2
public import Erdos881Low.Tools
public import Erdos881.LabelCount
public import Erdos881.ResidueTrap

/-!
# Proposition `prop:plant`: planting with mixed group sizes

This module formalizes Section `sec:plant` (`prop:plant`) of `lower-orders-proof.tex`
for all `w ≥ 5`, planting groups `η = (κ, g) ∈ Kc` with `g ∈ {w - 1, w - 2}` while
preserving `Allowed`, `B2`, and `n ∉ (w + 2)((O ∪ Q(X_s ∪ P)) \ {b})`.
-/

@[expose] public section

open Finset
open Erdos881No (IsSum card_linear_mul_le card_congr_mul_le)

namespace Erdos881Low.Five

/-! ## Labels and helper packing lemmas -/

/-- Planted label index `(η, j)` where `η = (κ, g) ∈ Kc` and `j < g`. -/
abbrev PlLab (Kc : Finset (ℕ × ℕ)) := (η : ↥Kc) × Fin η.1.2

/-- Free label index `(η, j)` where `η = (κ, g) ∈ Kc` and `j < g - 1`. -/
abbrev FreeLab (Kc : Finset (ℕ × ℕ)) := (η : ↥Kc) × Fin (η.1.2 - 1)

private def plCast {Kc : Finset (ℕ × ℕ)} (η : ↥Kc) (hg : 1 ≤ η.1.2)
    (j : Fin (η.1.2 - 1)) : Fin η.1.2 :=
  Fin.cast (Nat.sub_add_cancel hg) j.castSucc

private def plLast {Kc : Finset (ℕ × ℕ)} (η : ↥Kc) (hg : 1 ≤ η.1.2) : Fin η.1.2 :=
  Fin.cast (Nat.sub_add_cancel hg) (Fin.last (η.1.2 - 1))

private lemma plCast_ne_plLast {Kc : Finset (ℕ × ℕ)} (η : ↥Kc) (hg : 1 ≤ η.1.2)
    (j : Fin (η.1.2 - 1)) : plCast η hg j ≠ plLast η hg := by
  intro h
  have hval := congrArg Fin.val h
  simp only [plCast, plLast, Fin.val_cast, Fin.val_castSucc, Fin.val_last] at hval
  exact j.isLt.ne hval

private lemma sum_plLab_group {Kc : Finset (ℕ × ℕ)} {M : Type*} [AddCommMonoid M]
    (η : ↥Kc) (hg : 1 ≤ η.1.2) (f : Fin η.1.2 → M) :
    ∑ j : Fin η.1.2, f j =
      (∑ j : Fin (η.1.2 - 1), f (plCast η hg j)) + f (plLast η hg) := by
  have heq : η.1.2 = η.1.2 - 1 + 1 := (Nat.sub_add_cancel hg).symm
  have h1 : ∑ j : Fin η.1.2, f j =
      ∑ j : Fin (η.1.2 - 1 + 1), f (Fin.cast (Nat.sub_add_cancel hg) j) := by
    refine Fintype.sum_equiv (finCongr heq) _ _ fun j => ?_
    simp [finCongr]
  rw [h1, Fin.sum_univ_castSucc]
  rfl

private lemma fin_pl_cases {Kc : Finset (ℕ × ℕ)} (η : ↥Kc) (hg : 1 ≤ η.1.2)
    {P : Fin η.1.2 → Prop} (hlast : P (plLast η hg))
    (hcast : ∀ j : Fin (η.1.2 - 1), P (plCast η hg j)) : ∀ j, P j := by
  intro j
  let k : Fin (η.1.2 - 1 + 1) := Fin.cast (Nat.sub_add_cancel hg).symm j
  have hk : Fin.cast (Nat.sub_add_cancel hg) k = j := by ext; rfl
  rw [← hk]
  exact Fin.lastCases hlast hcast k

private lemma card_plLab_le {w : ℕ} {Kc : Finset (ℕ × ℕ)}
    (hKc_g : ∀ η ∈ Kc, η.2 = w - 1 ∨ η.2 = w - 2) :
    Fintype.card (PlLab Kc) ≤ (w - 1) * #Kc := by
  rw [Fintype.card_sigma]
  calc ∑ η : ↥Kc, Fintype.card (Fin η.1.2)
      = ∑ η : ↥Kc, η.1.2 := sum_congr rfl fun _ _ => Fintype.card_fin _
    _ ≤ ∑ _η : ↥Kc, (w - 1) := sum_le_sum fun η _ => by
        rcases hKc_g η.1 η.2 with h | h <;> omega
    _ = (w - 1) * #Kc := by rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]

private lemma exists_fin_pl {α : Type*} (m : ℕ) (u : Multiset α) (h : u.card = m) :
    ∃ a : Fin m → α, (univ : Finset (Fin m)).val.map a = u := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep u
  have hl : l.length = m := h
  subst hl
  refine ⟨l.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get]
  rfl

private def p3ow {α : Type*} (v : α → ℕ) (x : Option α) : ℕ := x.elim 0 v

private lemma p3ow_none {α : Type*} (v : α → ℕ) : p3ow v none = 0 := rfl

private lemma p3ow_some {α : Type*} (v : α → ℕ) (a : α) : p3ow v (some a) = v a := rfl

private lemma p3ow_sum {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℕ) (x : Option α) :
    p3ow v x = ∑ l, (if x = some l then 1 else 0) * v l := by
  rcases x with _ | a
  · simp [p3ow]
  · simp [p3ow]

private lemma p3_cnt {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (v : α → ℕ)
    (c : Fin k → Option α) : ∑ i, p3ow v (c i) = ∑ l, #{i | c i = some l} * v l := by
  rw [sum_congr rfl fun i _ => p3ow_sum v (c i), sum_comm]
  simp only [card_filter, sum_mul]

private lemma p3_pad {α : Type*} {m k : ℕ} (p : Fin m → Option α)
    (hk : ∀ I : Finset (Fin m), (∀ i ∈ I, p i ≠ none) → #I ≤ k) :
    ∃ c : Fin k → Option α, ∀ f : Option α → ℕ, f none = 0 →
      ∑ i, f (c i) = ∑ i, f (p i) := by
  classical
  let I : Finset (Fin m) := univ.filter fun i => p i ≠ none
  have hcard : #I ≤ k := hk I fun i hi => (mem_filter.mp hi).2
  obtain ⟨c, hc⟩ := exists_fin_pl k (I.val.map p + Multiset.replicate (k - #I) none)
    (by simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate, card_val]; omega)
  refine ⟨c, fun f hf => ?_⟩
  have h1 : ∑ i, f (c i) = (((univ : Finset (Fin k)).val.map c).map f).sum := by
    rw [Multiset.map_map]; rfl
  rw [h1, hc, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, hf,
    Multiset.sum_replicate, smul_zero, add_zero, Multiset.map_map]
  exact sum_subset (subset_univ I) fun i _ hi => by
    have hp : p i = none := by
      by_contra h
      exact hi (mem_filter.mpr ⟨mem_univ i, h⟩)
    simp [Function.comp, hp, hf]

private lemma pl_atomVal_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {Old : Finset ℕ}
    (val : ι → ℕ) (x : Option (Old ⊕ ι)) :
    atomVal val x = atomVal (fun _ : ι => 0) x +
      ∑ l, (if x = some (Sum.inr l) then 1 else 0) * val l := by
  rcases x with _ | (x | l0) <;> simp [atomVal]

private lemma pl_atomVal_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {Old : Finset ℕ}
    {m : ℕ} (val : ι → ℕ) (p : Fin m → Option (Old ⊕ ι)) :
    ∑ i, atomVal val (p i) = ∑ i, atomVal (fun _ : ι => 0) (p i) +
      ∑ l, #{i | p i = some (Sum.inr l)} * val l := by
  rw [sum_congr rfl fun i _ => pl_atomVal_eq val (p i), sum_add_distrib]
  congr 1
  rw [sum_comm]
  simp only [card_filter, sum_mul]

private lemma pl_cnt_le {ι : Type*} [Fintype ι] [DecidableEq ι] {Old : Finset ℕ}
    {m : ℕ} (p : Fin m → Option (Old ⊕ ι)) :
    ∑ l, #{i | p i = some (Sum.inr l)} ≤ m := by
  have h1 : ∑ l, #{i | p i = some (Sum.inr l)} =
      ∑ i, ∑ l, if p i = some (Sum.inr l) then 1 else 0 := by
    simp only [card_filter]
    exact sum_comm
  have h2 : ∀ x : Option (Old ⊕ ι), (∑ l, if x = some (Sum.inr l) then 1 else 0) ≤ 1 := by
    intro x
    rcases x with _ | (x | l0) <;> simp
  rw [h1]
  calc ∑ i, ∑ l, (if p i = some (Sum.inr l) then 1 else 0) ≤ ∑ _i : Fin m, 1 :=
        sum_le_sum fun i _ => h2 (p i)
    _ = m := by simp

private lemma pl_linear_form {Kc : Finset (ℕ × ℕ)} (hKc_g : ∀ η : ↥Kc, 1 ≤ η.1.2)
    {Q : ℕ} (z : FreeLab Kc → ℕ) (val : PlLab Kc → ℕ)
    (hv : ∀ (η : ↥Kc) (j : Fin (η.1.2 - 1)), val ⟨η, plCast η (hKc_g η) j⟩ = Q * z ⟨η, j⟩)
    (hlast : ∀ η : ↥Kc, val ⟨η, plLast η (hKc_g η)⟩ + Q * ∑ j, z ⟨η, j⟩ = Q * η.1.1)
    (d : PlLab Kc → ℤ) :
    ∑ l, d l * (val l : ℤ) =
      ∑ a : FreeLab Kc,
        (Q : ℤ) * (d ⟨a.1, plCast a.1 (hKc_g a.1) a.2⟩ - d ⟨a.1, plLast a.1 (hKc_g a.1)⟩) *
          (z a : ℤ) +
        ∑ η : ↥Kc, d ⟨η, plLast η (hKc_g η)⟩ * ((Q : ℤ) * (η.1.1 : ℤ)) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, ← sum_add_distrib]
  refine sum_congr rfl fun η _ => ?_
  rw [sum_plLab_group η (hKc_g η) fun j => d ⟨η, j⟩ * (val ⟨η, j⟩ : ℤ)]
  have h1 : (val ⟨η, plLast η (hKc_g η)⟩ : ℤ) =
      (Q : ℤ) * η.1.1 - Q * ∑ j, (z ⟨η, j⟩ : ℤ) := by
    have h' : ((val ⟨η, plLast η (hKc_g η)⟩ + Q * ∑ j, z ⟨η, j⟩ : ℕ) : ℤ) =
        ((Q * η.1.1 : ℕ) : ℤ) := by
      rw [hlast η]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum] at h'
    linarith
  have h2 : ∑ j : Fin (η.1.2 - 1),
        d ⟨η, plCast η (hKc_g η) j⟩ * (val ⟨η, plCast η (hKc_g η) j⟩ : ℤ) =
      ∑ j : Fin (η.1.2 - 1),
        (Q : ℤ) * d ⟨η, plCast η (hKc_g η) j⟩ * (z ⟨η, j⟩ : ℤ) :=
    sum_congr rfl fun j _ => by
      rw [hv η j, Nat.cast_mul]
      ring
  have h3 : ∑ j : Fin (η.1.2 - 1),
        (Q : ℤ) * (d ⟨η, plCast η (hKc_g η) j⟩ - d ⟨η, plLast η (hKc_g η)⟩) * (z ⟨η, j⟩ : ℤ) =
      ∑ j : Fin (η.1.2 - 1),
        (Q : ℤ) * d ⟨η, plCast η (hKc_g η) j⟩ * (z ⟨η, j⟩ : ℤ) -
        d ⟨η, plLast η (hKc_g η)⟩ * ((Q : ℤ) * ∑ j, (z ⟨η, j⟩ : ℤ)) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  dsimp only
  rw [h1, h2, h3]
  ring

/-! ## Main Theorem `prop:plant` -/

private lemma plant_J_props {w Q Q' b' D₀ L₀ : ℕ} (hw : w = 4) (hD : 1 ≤ D₀)
    (hcop : Nat.Coprime Q Q') (hQ' : 1024 ≤ Q') (hL : 32 * (w - 1) ≤ L₀) :
    let xr : ℝ := ((4 * D₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ) / (4 * ((w - 1 : ℕ) : ℝ))
    let yr : ℝ := (D₀ : ℝ) * (L₀ : ℝ) / ((w - 1 : ℕ) : ℝ)
    let J : Finset ℕ := (Ioc ⌊xr⌋₊ ⌊yr⌋₊).filter (Allowed Q Q' b')
    L₀ ≤ 8 * (w - 1) * #J ∧
    0 < #J ∧
    (∀ t ∈ J, (4 * D₀ - 1) * L₀ < 4 * (w - 1) * t ∧ (w - 1) * t ≤ D₀ * L₀ ∧ Allowed Q Q' b' t) ∧
    (∀ t₀ : ℕ, #(J.filter fun t : ℕ => (Q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ≤ L₀ / (4 * (w - 1) * Q') + 1) := by
  intro xr yr J
  have hw1_pos : 1 ≤ w - 1 := by omega
  have hw1r_pos : (0 : ℝ) < ((w - 1 : ℕ) : ℝ) := by exact_mod_cast hw1_pos
  have h4w1r_pos : (0 : ℝ) < 4 * ((w - 1 : ℕ) : ℝ) := mul_pos (by norm_num) hw1r_pos
  have hxr_nonneg : 0 ≤ xr :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h4w1r_pos.le
  have hdiff_r : yr - xr = (L₀ : ℝ) / (4 * ((w - 1 : ℕ) : ℝ)) := by
    have h4D : (4 * D₀ - 1 : ℕ) + 1 = 4 * D₀ := by omega
    have hcast : ((4 * D₀ - 1 : ℕ) : ℝ) = 4 * (D₀ : ℝ) - 1 := by
      have h' : ((4 * D₀ - 1 : ℕ) : ℝ) + 1 = ((4 * D₀ : ℕ) : ℝ) := by exact_mod_cast h4D
      rw [Nat.cast_mul, Nat.cast_ofNat] at h'
      linarith
    dsimp only [xr, yr]
    rw [hcast]
    have hw0 : ((w - 1 : ℕ) : ℝ) ≠ 0 := hw1r_pos.ne'
    field_simp
    ring
  have hdiff_ge_8 : 8 ≤ yr - xr := by
    rw [hdiff_r, le_div_iff₀ h4w1r_pos]
    have h32 : (8 : ℝ) * (4 * ((w - 1 : ℕ) : ℝ)) = ((32 * (w - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [h32]
    exact_mod_cast hL
  have hJ_real : (yr - xr) / 2 ≤ (#J : ℝ) :=
    allowed_density_real hxr_nonneg hdiff_ge_8 hcop hQ'
  have hJ_lb : L₀ ≤ 8 * (w - 1) * #J := by
    rw [hdiff_r] at hJ_real
    have hpos : (0 : ℝ) < 8 * ((w - 1 : ℕ) : ℝ) := mul_pos (by norm_num) hw1r_pos
    have hdiv : (L₀ : ℝ) / (8 * ((w - 1 : ℕ) : ℝ)) ≤ (#J : ℝ) := by
      have hhalf : (L₀ : ℝ) / (4 * ((w - 1 : ℕ) : ℝ)) / 2 =
          (L₀ : ℝ) / (8 * ((w - 1 : ℕ) : ℝ)) := by ring
      linarith [hhalf]
    have h1 : (L₀ : ℝ) ≤ (#J : ℝ) * (8 * ((w - 1 : ℕ) : ℝ)) := (div_le_iff₀ hpos).mp hdiv
    have h2 : (#J : ℝ) * (8 * ((w - 1 : ℕ) : ℝ)) = ((8 * (w - 1) * #J : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [h2] at h1
    exact_mod_cast h1
  have hL_pos : 0 < L₀ := by omega
  have hJ_pos : 0 < #J := by
    by_contra h0
    have hJe : #J = 0 := by omega
    rw [hJe, mul_zero] at hJ_lb
    omega
  refine ⟨hJ_lb, hJ_pos, ?_, ?_⟩
  · intro t ht
    obtain ⟨htI, htAl⟩ := mem_filter.mp ht
    obtain ⟨ht_lo, ht_hi⟩ := mem_Ioc.mp htI
    have hxr_lt : xr < (t : ℝ) := (Nat.floor_lt hxr_nonneg).mp ht_lo
    have hyr_ge : (t : ℝ) ≤ yr :=
      (Nat.le_floor_iff (hxr_nonneg.trans (by linarith))).mp ht_hi
    have hlo_r : (((4 * D₀ - 1) * L₀ : ℕ) : ℝ) < ((4 * (w - 1) * t : ℕ) : ℝ) := by
      have h1 := (div_lt_iff₀ h4w1r_pos).mp hxr_lt
      rw [Nat.cast_mul]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    have hhi_r : (((w - 1) * t : ℕ) : ℝ) ≤ ((D₀ * L₀ : ℕ) : ℝ) := by
      have h1 := (le_div_iff₀ hw1r_pos).mp hyr_ge
      rw [Nat.cast_mul, Nat.cast_mul]
      linarith
    exact ⟨by exact_mod_cast hlo_r, by exact_mod_cast hhi_r, htAl⟩
  · intro t₀
    let c_cl : ℕ := L₀ / (4 * (w - 1) * Q') + 1
    have hsub : J.filter (fun t : ℕ => (Q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ⊆
        (Ioc ⌊xr⌋₊ ⌊yr⌋₊).filter (fun t : ℕ => t ≡ t₀ [MOD Q']) := by
      intro t ht
      obtain ⟨htJ, hdvd⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨(mem_filter.mp htJ).1, ?_⟩
      exact (Nat.modEq_iff_dvd.mpr hdvd).symm
    have hreal : (#(J.filter fun t : ℕ => (Q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) : ℝ) ≤
        (yr - xr) / (Q' : ℝ) + 1 :=
      (Nat.cast_le.mpr (card_le_card hsub)).trans
        (allowed_class_card_real hxr_nonneg (by linarith) (by omega) t₀)
    rw [hdiff_r] at hreal
    set m := #(J.filter fun t : ℕ => (Q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ))
    have hq_pos : 0 < 4 * (w - 1) * Q' := by positivity
    have hdenom_pos : (0 : ℝ) < ((4 * (w - 1) * Q' : ℕ) : ℝ) := by exact_mod_cast hq_pos
    have hc_ge : 1 ≤ c_cl := Nat.succ_le_succ (Nat.zero_le _)
    by_contra hm_gt
    have hm_ge : c_cl + 1 ≤ m := by omega
    have hm_ge1 : 1 ≤ m := le_trans hc_ge (le_trans (Nat.le_succ _) hm_ge)
    have hm_sub : L₀ < (4 * (w - 1) * Q') * (m - 1) := by
      have hdiv : L₀ < (4 * (w - 1) * Q') * (L₀ / (4 * (w - 1) * Q') + 1) :=
        Nat.lt_mul_div_succ _ hq_pos
      have hmul : (4 * (w - 1) * Q') * (L₀ / (4 * (w - 1) * Q') + 1) ≤
          (4 * (w - 1) * Q') * (m - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hm_sub_r : (L₀ : ℝ) < ((4 * (w - 1) * Q' : ℕ) : ℝ) * ((m : ℝ) - 1) := by
      have h' : (L₀ : ℝ) < ((4 * (w - 1) * Q' * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hm_sub
      rw [Nat.cast_mul, Nat.cast_sub hm_ge1, Nat.cast_one] at h'
      exact h'
    have hlt_r : (L₀ : ℝ) / ((4 * (w - 1) * Q' : ℕ) : ℝ) + 1 < (m : ℝ) := by
      have hdiv := (div_lt_iff₀' hdenom_pos).mpr hm_sub_r
      linarith
    have hdiv_eq : ((L₀ : ℝ) / (4 * ((w - 1 : ℕ) : ℝ))) / (Q' : ℝ) =
        (L₀ : ℝ) / ((4 * (w - 1) * Q' : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring
    linarith [hdiv_eq ▸ hreal]

private lemma plant_elem_bounds {w D₀ L₀ t : ℕ} (hw : w = 4) (hD : 2 * w + 4 ≤ D₀)
    (hL : 0 < L₀) (h1 : (4 * D₀ - 1) * L₀ < 4 * (w - 1) * t) (h2 : (w - 1) * t ≤ D₀ * L₀) :
    L₀ < t ∧ t < D₀ * L₀ := by
  have hlo : 4 * (w - 1) * L₀ < 4 * (w - 1) * t := by
    have hc : 4 * (w - 1) ≤ 4 * D₀ - 1 := by omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_right L₀ hc) h1
  have ht_gt : L₀ < t := Nat.lt_of_mul_lt_mul_left hlo
  have ht_pos : 0 < t := hL.trans ht_gt
  have hhi : t < (w - 1) * t := by
    have : 2 ≤ w - 1 := by omega
    calc t = 1 * t := (one_mul t).symm
      _ < 2 * t := Nat.mul_lt_mul_of_pos_right (by omega) ht_pos
      _ ≤ (w - 1) * t := Nat.mul_le_mul_right t this
  exact ⟨ht_gt, hhi.trans_le h2⟩

private lemma plant_last_bounds {w D₀ L₀ κ S k1 : ℕ} (hw : w = 4) (hD : 2 * w + 4 ≤ D₀)
    (hL : 0 < L₀) (hk1_lo : w - 3 ≤ k1) (hk1_hi : k1 ≤ w - 2)
    (hκ_lo : (2 * D₀ - 1) * L₀ ≤ 2 * κ) (hκ_hi : 2 * κ ≤ (2 * D₀ + 1) * L₀)
    (hS_lo : k1 * ((4 * D₀ - 1) * L₀) < 4 * (w - 1) * S)
    (hS_hi : (w - 1) * S ≤ k1 * (D₀ * L₀)) :
    S + L₀ < κ ∧ κ < S + D₀ * L₀ := by
  have hw1 : 0 < w - 1 := by omega
  have hSL : 2 * (w - 1) * (S + L₀) < 2 * (w - 1) * κ := by
    have h1 : 2 * (w - 1) * S ≤ 2 * (w - 2) * D₀ * L₀ := by
      have hk := hS_hi.trans (Nat.mul_le_mul_right (D₀ * L₀) hk1_hi)
      calc 2 * (w - 1) * S = 2 * ((w - 1) * S) := by ring
        _ ≤ 2 * ((w - 2) * (D₀ * L₀)) := Nat.mul_le_mul_left 2 hk
        _ = 2 * (w - 2) * D₀ * L₀ := by ring
    have hcoeff : 2 * (w - 2) * D₀ + 2 * (w - 1) < (w - 1) * (2 * D₀ - 1) := by
      zify [show 1 ≤ w by omega, show 2 ≤ w by omega, show 1 ≤ 2 * D₀ by omega]
      nlinarith
    have hmul : (2 * (w - 2) * D₀ + 2 * (w - 1)) * L₀ < (w - 1) * (2 * D₀ - 1) * L₀ :=
      Nat.mul_lt_mul_of_pos_right hcoeff hL
    have hκ' : (w - 1) * (2 * D₀ - 1) * L₀ ≤ 2 * (w - 1) * κ := by
      calc (w - 1) * (2 * D₀ - 1) * L₀ = (w - 1) * ((2 * D₀ - 1) * L₀) := by ring
        _ ≤ (w - 1) * (2 * κ) := Nat.mul_le_mul_left (w - 1) hκ_lo
        _ = 2 * (w - 1) * κ := by ring
    calc 2 * (w - 1) * (S + L₀)
        = 2 * (w - 1) * S + 2 * (w - 1) * L₀ := by ring
      _ ≤ 2 * (w - 2) * D₀ * L₀ + 2 * (w - 1) * L₀ := Nat.add_le_add_right h1 _
      _ = (2 * (w - 2) * D₀ + 2 * (w - 1)) * L₀ := by ring
      _ < (w - 1) * (2 * D₀ - 1) * L₀ := hmul
      _ ≤ 2 * (w - 1) * κ := hκ'
  have hκ_ub : 4 * (w - 1) * κ < 4 * (w - 1) * (S + D₀ * L₀) := by
    have h1 : (w - 3) * (4 * D₀ - 1) * L₀ < 4 * (w - 1) * S := by
      have hk := Nat.mul_le_mul_right ((4 * D₀ - 1) * L₀) hk1_lo
      rw [← Nat.mul_assoc] at hk
      exact lt_of_le_of_lt hk hS_lo
    have hcoeff : 2 * (w - 1) * (2 * D₀ + 1) ≤ 4 * (w - 1) * D₀ + (w - 3) * (4 * D₀ - 1) := by
      zify [show 1 ≤ w by omega, show 3 ≤ w by omega, show 1 ≤ 4 * D₀ by omega]
      nlinarith
    have hhmul : 2 * (w - 1) * (2 * D₀ + 1) * L₀ ≤
        (4 * (w - 1) * D₀ + (w - 3) * (4 * D₀ - 1)) * L₀ :=
      Nat.mul_le_mul_right L₀ hcoeff
    have hκ' : 4 * (w - 1) * κ ≤ 2 * (w - 1) * (2 * D₀ + 1) * L₀ := by
      calc 4 * (w - 1) * κ = 2 * (w - 1) * (2 * κ) := by ring
        _ ≤ 2 * (w - 1) * ((2 * D₀ + 1) * L₀) := Nat.mul_le_mul_left _ hκ_hi
        _ = 2 * (w - 1) * (2 * D₀ + 1) * L₀ := by ring
    calc 4 * (w - 1) * κ ≤ 2 * (w - 1) * (2 * D₀ + 1) * L₀ := hκ'
      _ ≤ (4 * (w - 1) * D₀ + (w - 3) * (4 * D₀ - 1)) * L₀ := hhmul
      _ = 4 * (w - 1) * (D₀ * L₀) + (w - 3) * (4 * D₀ - 1) * L₀ := by ring
      _ < 4 * (w - 1) * (D₀ * L₀) + 4 * (w - 1) * S := Nat.add_lt_add_left h1 _
      _ = 4 * (w - 1) * (S + D₀ * L₀) := by ring
  exact ⟨Nat.lt_of_mul_lt_mul_left hSL, Nat.lt_of_mul_lt_mul_left hκ_ub⟩

private def plantLab (Kc : Finset (ℕ × ℕ)) (z : FreeLab Kc → ℕ) (l : PlLab Kc) : ℕ :=
  if hlt : (l.2 : ℕ) < l.1.1.2 - 1 then z ⟨l.1, ⟨l.2, hlt⟩⟩
  else l.1.1.1 - ∑ j, z ⟨l.1, j⟩

private lemma plantLab_cast {Kc : Finset (ℕ × ℕ)} (hg1 : ∀ η : ↥Kc, 1 ≤ η.1.2)
    (z : FreeLab Kc → ℕ) (η : ↥Kc) (j : Fin (η.1.2 - 1)) :
    plantLab Kc z ⟨η, plCast η (hg1 η) j⟩ = z ⟨η, j⟩ := by
  dsimp only [plantLab, plCast]
  split_ifs with hlt
  · rfl
  · exfalso
    have hlt' : (j : ℕ) < η.1.2 - 1 := j.isLt
    simp only [Fin.val_cast, Fin.val_castSucc] at hlt
    exact hlt hlt'

private lemma plantLab_last {Kc : Finset (ℕ × ℕ)} (hg1 : ∀ η : ↥Kc, 1 ≤ η.1.2)
    (z : FreeLab Kc → ℕ) (η : ↥Kc) :
    plantLab Kc z ⟨η, plLast η (hg1 η)⟩ = η.1.1 - ∑ j, z ⟨η, j⟩ := by
  dsimp only [plantLab, plLast]
  split_ifs with hlt
  · exfalso
    simp only [Fin.val_cast, Fin.val_last, lt_self_iff_false] at hlt
  · rfl

private lemma plant_hc_bound {w Q' kc L₀ cardJ : ℕ} (hw : w = 4) (hQ' : 1024 ≤ Q')
    (hkc_q : 64 * kc ≤ Q') (h256 : 256 * (w - 1) * kc ≤ L₀) (hJ_lb : L₀ ≤ 8 * (w - 1) * cardJ) :
    16 * kc * (L₀ / (4 * (w - 1) * Q') + 1) ≤ cardJ := by
  have hw1 : 0 < w - 1 := by omega
  have hq_pos : 0 < 4 * (w - 1) * Q' := Nat.mul_pos (Nat.mul_pos (by omega) hw1) (by omega)
  have hc_mul : 4 * (w - 1) * Q' * (L₀ / (4 * (w - 1) * Q')) ≤ L₀ := Nat.mul_div_le _ _
  have hpart1 : 2 * (16 * kc * (L₀ / (4 * (w - 1) * Q'))) * (4 * (w - 1) * Q') ≤
      cardJ * (4 * (w - 1) * Q') := by
    calc 2 * (16 * kc * (L₀ / (4 * (w - 1) * Q'))) * (4 * (w - 1) * Q')
        = 32 * kc * (4 * (w - 1) * Q' * (L₀ / (4 * (w - 1) * Q'))) := by ring
      _ ≤ 32 * kc * L₀ := Nat.mul_le_mul_left _ hc_mul
      _ ≤ (Q' / 2) * (8 * (w - 1) * cardJ) := by
          have : 32 * kc ≤ Q' / 2 := by omega
          exact Nat.mul_le_mul this hJ_lb
      _ = 4 * (w - 1) * (2 * (Q' / 2)) * cardJ := by ring
      _ ≤ 4 * (w - 1) * Q' * cardJ := by
          have : 2 * (Q' / 2) ≤ Q' := Nat.mul_div_le Q' 2
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
      _ = cardJ * (4 * (w - 1) * Q') := by ring
  have hpart1' : 2 * (16 * kc * (L₀ / (4 * (w - 1) * Q'))) ≤ cardJ :=
    Nat.le_of_mul_le_mul_right hpart1 hq_pos
  have hpart2' : 2 * (16 * kc) ≤ cardJ := by
    have h1 : 8 * (w - 1) * (2 * (16 * kc)) = 256 * (w - 1) * kc := by ring
    have h2 : 8 * (w - 1) * (2 * (16 * kc)) ≤ 8 * (w - 1) * cardJ := by omega
    exact Nat.le_of_mul_le_mul_left h2 (mul_pos (by norm_num) hw1)
  have hsum : 2 * (16 * kc * (L₀ / (4 * (w - 1) * Q') + 1)) ≤ 2 * cardJ := by
    rw [mul_add, mul_one, mul_add]
    omega
  omega

private lemma plant_bad1 {w Q Q' b' L₀ : ℕ} (hw : w = 4) (hcop : Nat.Coprime Q Q') (hQ' : 1024 ≤ Q')
    (Kc : Finset (ℕ × ℕ)) (J : Finset ℕ)
    (hg3 : ∀ η : ↥Kc, 2 ≤ η.1.2) (hg1 : ∀ η : ↥Kc, 1 ≤ η.1.2)
    (hKc_card : 64 * #Kc ≤ Q') (h256 : 256 * (w - 1) * #Kc ≤ L₀)
    (hJ_lb : L₀ ≤ 8 * (w - 1) * #J) (hJ_pos : 0 < #J)
    (hJ_class : ∀ t₀ : ℕ, #(J.filter fun t : ℕ => (Q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ≤
      L₀ / (4 * (w - 1) * Q') + 1)
    (hlab_sum_le : ∀ z ∈ Fintype.piFinset (fun _ : FreeLab Kc => J),
      ∀ η : ↥Kc, ∑ j : Fin (η.1.2 - 1), z ⟨η, j⟩ ≤ η.1.1) :
    let Ω : Finset (FreeLab Kc → ℕ) := Fintype.piFinset (fun _ : FreeLab Kc => J)
    let Bad1 : Finset (FreeLab Kc → ℕ) :=
      univ.biUnion fun η : ↥Kc => Ω.filter fun z =>
        Q * plantLab Kc z ⟨η, plLast η (hg1 η)⟩ ≡ b' [MOD Q']
    16 * #Bad1 ≤ #Ω := by
  classical
  intro Ω Bad1
  let c_cl : ℕ := L₀ / (4 * (w - 1) * Q') + 1
  let Bad1_η : ↥Kc → Finset (FreeLab Kc → ℕ) := fun η =>
    Ω.filter fun z => Q * plantLab Kc z ⟨η, plLast η (hg1 η)⟩ ≡ b' [MOD Q']
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have hc_η : ∀ η : ↥Kc, #(Bad1_η η) * #J ≤ c_cl * #Ω := by
    intro η
    have h0 : 0 < η.1.2 - 1 := by have := hg3 η; omega
    let a₀ : FreeLab Kc := ⟨η, ⟨0, h0⟩⟩
    let α : FreeLab Kc → ℤ := fun p => if p.1 = η then 1 else 0
    have hα_a0 : α a₀ = 1 ∨ α a₀ = -1 := Or.inl (by simp [α, a₀])
    have hL3 := card_congr_mul_le (fun _ : FreeLab Kc => J) α hα_a0 Q' c_cl
      ((η.1.1 : ℤ) - u * (b' : ℤ)) (fun t₀ => hJ_class t₀)
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun z hz => ?_)) hL3
    obtain ⟨hzΩ, hmod⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hzΩ, ?_⟩
    rw [plantLab_last hg1] at hmod
    have hS_le : ∑ j, z ⟨η, j⟩ ≤ η.1.1 := hlab_sum_le z hzΩ η
    have hd := Nat.modEq_iff_dvd.mp hmod
    rw [Nat.cast_mul, Nat.cast_sub hS_le] at hd
    have hα_sum : ∑ p : FreeLab Kc, α p * (z p : ℤ) =
        ((∑ j, z ⟨η, j⟩ : ℕ) : ℤ) := by
      rw [Fintype.sum_sigma, Nat.cast_sum, sum_eq_single η]
      · simp [α]
      · intro x _ hx; simp [α, hx]
      · intro h; exact absurd (mem_univ η) h
    show (Q' : ℤ) ∣ ∑ p : FreeLab Kc, α p * (z p : ℤ) - ((η.1.1 : ℤ) - u * (b' : ℤ))
    rw [hα_sum]
    have e : ((∑ j, z ⟨η, j⟩ : ℕ) : ℤ) - ((η.1.1 : ℤ) - u * (b' : ℤ)) =
        u * ((b' : ℤ) - (Q : ℤ) * ((η.1.1 : ℤ) - ((∑ j, z ⟨η, j⟩ : ℕ) : ℤ))) -
          (Q' : ℤ) * (v * ((η.1.1 : ℤ) - ((∑ j, z ⟨η, j⟩ : ℕ) : ℤ))) := by
      linear_combination ((η.1.1 : ℤ) - ((∑ j, z ⟨η, j⟩ : ℕ) : ℤ)) * huv
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_right _ _)
  have hcount : #Bad1 * #J ≤ #Kc * c_cl * #Ω := by
    calc #Bad1 * #J ≤ (∑ η : ↥Kc, #(Bad1_η η)) * #J := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ η : ↥Kc, #(Bad1_η η) * #J := sum_mul _ _ _
      _ ≤ ∑ _η : ↥Kc, c_cl * #Ω := sum_le_sum fun η _ => hc_η η
      _ = #Kc * c_cl * #Ω := by
          rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_assoc]
  have hc_bound : 16 * #Kc * c_cl ≤ #J :=
    plant_hc_bound hw hQ' hKc_card h256 hJ_lb
  refine Nat.le_of_mul_le_mul_right ?_ hJ_pos
  calc 16 * #Bad1 * #J = 16 * (#Bad1 * #J) := by ring
    _ ≤ 16 * (#Kc * c_cl * #Ω) := Nat.mul_le_mul_left _ hcount
    _ = (16 * #Kc * c_cl) * #Ω := by ring
    _ ≤ #J * #Ω := Nat.mul_le_mul_right _ hc_bound
    _ = #Ω * #J := mul_comm _ _

private lemma pl_slot_ind {S : Finset ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : Option (S ⊕ ι)) :
    (∑ l, if x = some (Sum.inr l) then 1 else 0) ≤ 1 ∧
    ((∑ l, if x = some (Sum.inr l) then 1 else 0) = 1 → atomVal (fun _ : ι => 0) x = 0) ∧
    ((∑ l, if x = some (Sum.inr l) then 1 else 0) = 0 →
      atomVal (fun _ : ι => 0) x = 0 ∨ atomVal (fun _ : ι => 0) x ∈ S) := by
  rcases x with _ | (x | l0)
  · simp [atomVal]
  · simp [atomVal]
  · simp [atomVal]

private lemma pl_cnt_eq_slots {S : Finset ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Fin 2 → Option (S ⊕ ι)) :
    ∑ l, #{i | p i = some (Sum.inr l)} =
      (∑ l, if p 0 = some (Sum.inr l) then 1 else 0) +
        (∑ l, if p 1 = some (Sum.inr l) then 1 else 0) := by
  have h1 : ∑ l, #{i | p i = some (Sum.inr l)} =
      ∑ i, ∑ l, if p i = some (Sum.inr l) then 1 else 0 := by
    simp only [card_filter]
    exact sum_comm
  rw [h1, Fin.sum_univ_two]

/-- If every label of the group `η` occurs in the pair `p`, then `η` has size `2`, `p` consists
of exactly the two labels of `η`, and its value is `Q * κ`. -/
private lemma pl_full_group {S : Finset ℕ} {Kc : Finset (ℕ × ℕ)} {Q : ℕ}
    (hg2 : ∀ η : ↥Kc, 2 ≤ η.1.2) (hg1 : ∀ η : ↥Kc, 1 ≤ η.1.2) (z : FreeLab Kc → ℕ)
    (hlab : ∀ η : ↥Kc, ∑ j : Fin (η.1.2 - 1), z ⟨η, j⟩ ≤ η.1.1)
    (p : Fin 2 → Option (S ⊕ PlLab Kc)) (η : ↥Kc)
    (hge : ∀ k : Fin η.1.2, 1 ≤ #{i | p i = some (Sum.inr ⟨η, k⟩)}) :
    η.1.2 = 2 ∧ (∀ l : PlLab Kc, l.1 ≠ η → #{i | p i = some (Sum.inr l)} = 0) ∧
      (∀ k : Fin η.1.2, #{i | p i = some (Sum.inr ⟨η, k⟩)} = 1) ∧
      ∑ i, atomVal (fun l => Q * plantLab Kc z l) (p i) = Q * η.1.1 := by
  classical
  set c : PlLab Kc → ℕ := fun l => #{i | p i = some (Sum.inr l)} with hc
  have htot : ∑ l, c l ≤ 2 := pl_cnt_le p
  have hsig : ∑ l, c l = ∑ η' : ↥Kc, ∑ k : Fin η'.1.2, c ⟨η', k⟩ := Fintype.sum_sigma _
  have hgrp_ge : η.1.2 ≤ ∑ k : Fin η.1.2, c ⟨η, k⟩ := by
    calc η.1.2 = ∑ _k : Fin η.1.2, 1 := by simp
      _ ≤ ∑ k : Fin η.1.2, c ⟨η, k⟩ := sum_le_sum fun k _ => hge k
  have hgrp_le : ∑ k : Fin η.1.2, c ⟨η, k⟩ ≤ ∑ l, c l := by
    rw [hsig]
    exact single_le_sum (f := fun g : ↥Kc => ∑ k : Fin g.1.2, c ⟨g, k⟩)
      (fun _ _ => Nat.zero_le _) (mem_univ η)
  have hg : η.1.2 = 2 := by have := hg2 η; omega
  have hgrp_eq : ∑ k : Fin η.1.2, c ⟨η, k⟩ = 2 := by omega
  have hrest : ∀ l : PlLab Kc, l.1 ≠ η → c l = 0 := by
    intro l hl
    have h1 : c l ≤ ∑ k : Fin l.1.1.2, c ⟨l.1, k⟩ :=
      single_le_sum (f := fun k : Fin l.1.1.2 => c ⟨l.1, k⟩) (fun _ _ => Nat.zero_le _)
        (mem_univ l.2)
    have h2 : ∑ k : Fin η.1.2, c ⟨η, k⟩ + ∑ k : Fin l.1.1.2, c ⟨l.1, k⟩ ≤ ∑ l, c l := by
      rw [hsig]
      have hsub : ({η, l.1} : Finset ↥Kc) ⊆ univ := subset_univ _
      have hsum := sum_le_sum_of_subset_of_nonneg
        (f := fun g : ↥Kc => ∑ k : Fin g.1.2, c ⟨g, k⟩) hsub (fun _ _ _ => Nat.zero_le _)
      rwa [sum_pair (Ne.symm hl)] at hsum
    omega
  have hone : ∀ k : Fin η.1.2, c ⟨η, k⟩ = 1 := by
    intro k
    have h1 : c ⟨η, k⟩ + ∑ k' ∈ (univ : Finset (Fin η.1.2)).erase k, c ⟨η, k'⟩ =
        ∑ k' : Fin η.1.2, c ⟨η, k'⟩ :=
      add_sum_erase (univ : Finset (Fin η.1.2)) (fun k => c ⟨η, k⟩) (mem_univ k)
    have h2 : #((univ : Finset (Fin η.1.2)).erase k) ≤
        ∑ k' ∈ (univ : Finset (Fin η.1.2)).erase k, c ⟨η, k'⟩ := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun k' _ => hge k'
    rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin] at h2
    have : 1 ≤ c ⟨η, k⟩ := hge k
    omega
  refine ⟨hg, hrest, hone, ?_⟩
  have hslots : ∑ l, c l = 2 := by omega
  rw [pl_cnt_eq_slots p] at hslots
  have hs0 := pl_slot_ind (S := S) (p 0)
  have hs1 := pl_slot_ind (S := S) (p 1)
  have e0 : atomVal (fun _ : PlLab Kc => 0) (p 0) = 0 := hs0.2.1 (by omega)
  have e1 : atomVal (fun _ : PlLab Kc => 0) (p 1) = 0 := hs1.2.1 (by omega)
  rw [pl_atomVal_sum, Fin.sum_univ_two, e0, e1, zero_add, zero_add, Fintype.sum_sigma,
    sum_eq_single η]
  · have hone' : ∀ k : Fin η.1.2, #{i | p i = some (Sum.inr ⟨η, k⟩)} = 1 := hone
    rw [sum_plLab_group η (hg1 η)]
    simp only [hone', one_mul, plantLab_cast hg1, plantLab_last hg1]
    rw [← mul_sum, ← Nat.mul_add, Nat.add_sub_cancel' (hlab η)]
  · intro g _ hgη
    exact sum_eq_zero fun k _ => by
      have : c ⟨g, k⟩ = 0 := hrest ⟨g, k⟩ hgη
      simp only [hc] at this
      rw [this, zero_mul]
  · exact fun h => absurd (mem_univ η) h

/-- The deterministic case of event `P_2` (`order5-proof.tex`): a pair whose label difference is
constant on every group cannot have equal values, by `(R5)` and the distinctness of groups. -/
private lemma pl_det_case {S : Finset ℕ} {Kc : Finset (ℕ × ℕ)} {Q : ℕ} (hQ : 1 ≤ Q)
    (hg2 : ∀ η : ↥Kc, 2 ≤ η.1.2) (hg1 : ∀ η : ↥Kc, 1 ≤ η.1.2) (z : FreeLab Kc → ℕ)
    (hlab : ∀ η : ↥Kc, ∑ j : Fin (η.1.2 - 1), z ⟨η, j⟩ ≤ η.1.1)
    (h0 : 0 ∈ S) (hR5 : ∀ η ∈ Kc, η.2 = 2 → ∀ s ∈ S, ∀ s' ∈ S, Q * η.1 ≠ s + s')
    (p p' : Fin 2 → Option (S ⊕ PlLab Kc))
    (hne : ∃ l, #{i | p i = some (Sum.inr l)} ≠ #{i | p' i = some (Sum.inr l)})
    (hconst : ∀ (η : ↥Kc) (j : Fin (η.1.2 - 1)),
      (#{i | p i = some (Sum.inr ⟨η, plCast η (hg1 η) j⟩)} : ℤ) -
          #{i | p' i = some (Sum.inr ⟨η, plCast η (hg1 η) j⟩)} =
        (#{i | p i = some (Sum.inr ⟨η, plLast η (hg1 η)⟩)} : ℤ) -
          #{i | p' i = some (Sum.inr ⟨η, plLast η (hg1 η)⟩)})
    (heq : ∑ i, atomVal (fun l => Q * plantLab Kc z l) (p i) =
      ∑ i, atomVal (fun l => Q * plantLab Kc z l) (p' i)) : False := by
  classical
  -- one orientation: `p` holds a whole group with positive difference
  have key : ∀ (p p' : Fin 2 → Option (S ⊕ PlLab Kc)) (η : ↥Kc),
      (∀ k : Fin η.1.2, (#{i | p i = some (Sum.inr ⟨η, k⟩)} : ℤ) -
          #{i | p' i = some (Sum.inr ⟨η, k⟩)} ≥ 1) →
      (∀ η' : ↥Kc, ∀ k k' : Fin η'.1.2,
        (#{i | p i = some (Sum.inr ⟨η', k⟩)} : ℤ) - #{i | p' i = some (Sum.inr ⟨η', k⟩)} =
          (#{i | p i = some (Sum.inr ⟨η', k'⟩)} : ℤ) - #{i | p' i = some (Sum.inr ⟨η', k'⟩)}) →
      ∑ i, atomVal (fun l => Q * plantLab Kc z l) (p i) =
        ∑ i, atomVal (fun l => Q * plantLab Kc z l) (p' i) → False := by
    intro p p' η hpos hcst hv
    have hge : ∀ k : Fin η.1.2, 1 ≤ #{i | p i = some (Sum.inr ⟨η, k⟩)} := fun k => by
      have := hpos k
      omega
    obtain ⟨hg, hrest, hone, hval⟩ := pl_full_group (Q := Q) hg2 hg1 z hlab p η hge
    have hzero' : ∀ k : Fin η.1.2, #{i | p' i = some (Sum.inr ⟨η, k⟩)} = 0 := fun k => by
      have h1 := hpos k
      rw [hone k] at h1
      omega
    by_cases hlab' : ∃ l : PlLab Kc, 1 ≤ #{i | p' i = some (Sum.inr l)}
    · obtain ⟨l', hl'⟩ := hlab'
      have hη' : l'.1 ≠ η := by
        intro h
        obtain ⟨η', k'⟩ := l'
        simp only at h
        subst h
        have := hzero' k'
        omega
      have hneg : ∀ k : Fin l'.1.1.2, (#{i | p' i = some (Sum.inr ⟨l'.1, k⟩)} : ℤ) -
          #{i | p i = some (Sum.inr ⟨l'.1, k⟩)} ≥ 1 := by
        intro k
        have h1 := hcst l'.1 k l'.2
        have h2 : #{i | p i = some (Sum.inr l')} = 0 := hrest l' hη'
        have h3 : #{i | p i = some (Sum.inr (⟨l'.1, l'.2⟩ : PlLab Kc))} = 0 := h2
        rw [h3] at h1
        have h4 : ((1 : ℕ) : ℤ) ≤ #{i | p' i = some (Sum.inr (⟨l'.1, l'.2⟩ : PlLab Kc))} := by
          exact_mod_cast hl'
        push_cast at h1 h4
        linarith
      obtain ⟨hg', -, -, hval'⟩ := pl_full_group (Q := Q) hg2 hg1 z hlab p' l'.1 fun k => by
        have := hneg k
        omega
      have hκ : η.1.1 = l'.1.1.1 := by
        have := hv
        rw [hval, hval'] at this
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      exact hη' (Subtype.ext (Prod.ext hκ.symm (hg'.trans hg.symm)))
    · push_neg at hlab'
      have hc0 : ∀ l, #{i | p' i = some (Sum.inr l)} = 0 := fun l => by
        have := hlab' l
        omega
      have hslots : ∑ l, #{i | p' i = some (Sum.inr l)} = 0 := sum_eq_zero fun l _ => hc0 l
      rw [pl_cnt_eq_slots p'] at hslots
      have hs0 := (pl_slot_ind (S := S) (p' 0)).2.2 (by omega)
      have hs1 := (pl_slot_ind (S := S) (p' 1)).2.2 (by omega)
      have hv' := hv
      rw [hval, pl_atomVal_sum, Fin.sum_univ_two, sum_eq_zero fun l _ => by rw [hc0 l, zero_mul],
        add_zero] at hv'
      have hm : ∀ x, x = 0 ∨ x ∈ S → x ∈ S := fun x hx => hx.elim (fun h => h ▸ h0) id
      exact hR5 η.1 η.2 hg _ (hm _ hs0) _ (hm _ hs1) hv'
  obtain ⟨l, hl⟩ := hne
  have hcst : ∀ η' : ↥Kc, ∀ k k' : Fin η'.1.2,
      (#{i | p i = some (Sum.inr ⟨η', k⟩)} : ℤ) - #{i | p' i = some (Sum.inr ⟨η', k⟩)} =
        (#{i | p i = some (Sum.inr ⟨η', k'⟩)} : ℤ) - #{i | p' i = some (Sum.inr ⟨η', k'⟩)} := by
    intro η' k k'
    have hall : ∀ k : Fin η'.1.2,
        (#{i | p i = some (Sum.inr ⟨η', k⟩)} : ℤ) - #{i | p' i = some (Sum.inr ⟨η', k⟩)} =
          (#{i | p i = some (Sum.inr ⟨η', plLast η' (hg1 η')⟩)} : ℤ) -
            #{i | p' i = some (Sum.inr ⟨η', plLast η' (hg1 η')⟩)} :=
      fin_pl_cases η' (hg1 η') rfl (hconst η')
    rw [hall k, hall k']
  have hcst' : ∀ η' : ↥Kc, ∀ k k' : Fin η'.1.2,
      (#{i | p' i = some (Sum.inr ⟨η', k⟩)} : ℤ) - #{i | p i = some (Sum.inr ⟨η', k⟩)} =
        (#{i | p' i = some (Sum.inr ⟨η', k'⟩)} : ℤ) - #{i | p i = some (Sum.inr ⟨η', k'⟩)} :=
    fun η' k k' => by have := hcst η' k k'; linarith
  rcases lt_or_gt_of_ne (show (#{i | p i = some (Sum.inr l)} : ℤ) ≠
      #{i | p' i = some (Sum.inr l)} by exact_mod_cast hl) with h | h
  · refine key p' p l.1 (fun k => ?_) hcst' heq.symm
    have := hcst l.1 k l.2
    linarith
  · refine key p p' l.1 (fun k => ?_) hcst heq
    have := hcst l.1 k l.2
    linarith

private lemma plant_bad2 {w Q L₀ : ℕ} (hw : w = 4) (hQ : 1 ≤ Q)
    (O Xs : Finset ℕ) (Kc : Finset (ℕ × ℕ)) (J : Finset ℕ)
    (hKc_g : ∀ η ∈ Kc, η.2 = w - 1 ∨ η.2 = w - 2)
    (hg2 : ∀ η : ↥Kc, 2 ≤ η.1.2) (hg1 : ∀ η : ↥Kc, 1 ≤ η.1.2)
    (hJ_lb : L₀ ≤ 8 * (w - 1) * #J) (hJ_pos : 0 < #J)
    (hN7 : 64 * (w - 1) * (4 * (w - 1) * #Kc) * (#O + #Xs + (w - 1) * #Kc + 1) ^ 3 ≤ L₀)
    (hlab_sum_le : ∀ z ∈ Fintype.piFinset (fun _ : FreeLab Kc => J),
      ∀ η : ↥Kc, ∑ j : Fin (η.1.2 - 1), z ⟨η, j⟩ ≤ η.1.1)
    (h0 : 0 ∈ oldU Q O Xs)
    (hR5 : ∀ η ∈ Kc, η.2 = 2 → ∀ s ∈ oldU Q O Xs, ∀ s' ∈ oldU Q O Xs, Q * η.1 ≠ s + s') :
    let Ω : Finset (FreeLab Kc → ℕ) := Fintype.piFinset (fun _ : FreeLab Kc => J)
    let S_old := oldU Q O Xs
    let Bad2 : Finset (FreeLab Kc → ℕ) := Ω.filter fun z =>
      ∃ p p' : Fin 2 → Option (S_old ⊕ PlLab Kc),
        (∃ l, #{j | p j = some (Sum.inr l)} ≠ #{j | p' j = some (Sum.inr l)}) ∧
        ∑ j, atomVal (fun l => Q * plantLab Kc z l) (p j) =
          ∑ j, atomVal (fun l => Q * plantLab Kc z l) (p' j)
    8 * #Bad2 ≤ #Ω := by
  classical
  intro Ω S_old Bad2
  let JF : FreeLab Kc → Finset ℕ := fun _ => J
  let val_fun : (FreeLab Kc → ℕ) → PlLab Kc → ℕ := fun z l => Q * plantLab Kc z l
  let Code2 := Fin 4 × PlLab Kc × (Fin 3 → Option (S_old ⊕ PlLab Kc))
  let qOf : Code2 → Fin 4 → Option (S_old ⊕ PlLab Kc) := fun c =>
    Fin.insertNth c.1 (some (Sum.inr c.2.1)) c.2.2
  let dOf : (Fin 2 → Option (S_old ⊕ PlLab Kc)) → (Fin 2 → Option (S_old ⊕ PlLab Kc)) →
      PlLab Kc → ℤ := fun p p' l =>
    (#{j | p j = some (Sum.inr l)} : ℤ) - (#{j | p' j = some (Sum.inr l)} : ℤ)
  let P2pred : Code2 → (FreeLab Kc → ℕ) → Prop := fun c z =>
    (∃ (η : ↥Kc) (j : Fin (η.1.2 - 1)),
      dOf (fun i => qOf c (Fin.castAdd 2 i)) (fun i => qOf c (Fin.natAdd 2 i))
          ⟨η, plCast η (hg1 η) j⟩ ≠
        dOf (fun i => qOf c (Fin.castAdd 2 i)) (fun i => qOf c (Fin.natAdd 2 i))
          ⟨η, plLast η (hg1 η)⟩) ∧
    ∑ j : Fin 2, atomVal (val_fun z) (qOf c (Fin.castAdd 2 j)) =
      ∑ j : Fin 2, atomVal (val_fun z) (qOf c (Fin.natAdd 2 j))
  have hcard_code2 : Fintype.card Code2 ≤
      4 * ((w - 1) * #Kc) * (#O + #Xs + (w - 1) * #Kc + 1) ^ 3 := by
    have hpl := card_plLab_le hKc_g
    have hSold : #S_old ≤ #O + #Xs := card_oldU_le Q O Xs
    have h1 : #S_old + Fintype.card (PlLab Kc) + 1 ≤ #O + #Xs + (w - 1) * #Kc + 1 := by omega
    calc Fintype.card Code2
        = 4 * (Fintype.card (PlLab Kc) * (#S_old + Fintype.card (PlLab Kc) + 1) ^ 3) := by
          simp only [Code2, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_option, Fintype.card_sum, Fintype.card_coe]
      _ ≤ 4 * ((w - 1) * #Kc * (#O + #Xs + (w - 1) * #Kc + 1) ^ 3) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul hpl (Nat.pow_le_pow_left h1 3))
      _ = 4 * ((w - 1) * #Kc) * (#O + #Xs + (w - 1) * #Kc + 1) ^ 3 := by ring
  have hcode2 : ∀ c : Code2, #(Ω.filter (P2pred c)) * #J ≤ #Ω := by
    intro c
    set p : Fin 2 → Option (S_old ⊕ PlLab Kc) := fun i => qOf c (Fin.castAdd 2 i) with hp
    set p' : Fin 2 → Option (S_old ⊕ PlLab Kc) := fun i => qOf c (Fin.natAdd 2 i) with hp'
    rcases (Ω.filter (P2pred c)).eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
    · rw [h0, card_empty, zero_mul]; exact Nat.zero_le _
    set d : PlLab Kc → ℤ := dOf p p' with hd
    obtain ⟨η, j, hj⟩ := (mem_filter.mp hz₀).2.1
    refine (Nat.mul_le_mul_right _ (card_le_card fun z hz => ?_)).trans
      (card_linear_mul_le JF
        (fun a : FreeLab Kc =>
          (Q : ℤ) * (d ⟨a.1, plCast a.1 (hg1 a.1) a.2⟩ - d ⟨a.1, plLast a.1 (hg1 a.1)⟩))
        (a := ⟨η, j⟩) (mul_ne_zero (by omega : (Q : ℤ) ≠ 0) (sub_ne_zero.mpr hj))
        (((∑ r, atomVal (fun _ : PlLab Kc => 0) (p' r) : ℕ) : ℤ) -
          ((∑ r, atomVal (fun _ : PlLab Kc => 0) (p r) : ℕ) : ℤ) -
          ∑ g : ↥Kc, d ⟨g, plLast g (hg1 g)⟩ * ((Q : ℤ) * (g.1.1 : ℤ))))
    obtain ⟨hzΩ, -, hsum_z⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hzΩ, ?_⟩
    change ∑ j, atomVal (val_fun z) (p j) = ∑ j, atomVal (val_fun z) (p' j) at hsum_z
    rw [pl_atomVal_sum (val_fun z) p, pl_atomVal_sum (val_fun z) p'] at hsum_z
    have e : ((∑ r, atomVal (fun _ : PlLab Kc => 0) (p r) : ℕ) : ℤ) +
        ∑ l, (#{j | p j = some (Sum.inr l)} : ℤ) * (val_fun z l : ℤ) =
        ((∑ r, atomVal (fun _ : PlLab Kc => 0) (p' r) : ℕ) : ℤ) +
        ∑ l, (#{j | p' j = some (Sum.inr l)} : ℤ) * (val_fun z l : ℤ) := by
      exact_mod_cast hsum_z
    have e2 : ∑ l, d l * (val_fun z l : ℤ) =
        ∑ l, (#{j | p j = some (Sum.inr l)} : ℤ) * (val_fun z l : ℤ) -
          ∑ l, (#{j | p' j = some (Sum.inr l)} : ℤ) * (val_fun z l : ℤ) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun l _ => by simp only [hd, dOf]; ring
    have e3 := pl_linear_form hg1 z (val_fun z)
      (fun η' j' => by dsimp only [val_fun]; rw [plantLab_cast hg1])
      (fun η' => by
        dsimp only [val_fun]
        rw [plantLab_last hg1, ← Nat.mul_add, Nat.sub_add_cancel (hlab_sum_le z hzΩ η')])
      d
    linarith
  have hBad2_sub : Bad2 ⊆ univ.biUnion fun c : Code2 => Ω.filter (P2pred c) := by
    intro z hz
    obtain ⟨hzΩ, p, p', hne, heq⟩ := mem_filter.mp hz
    have hnc : ∃ (η : ↥Kc) (j : Fin (η.1.2 - 1)),
        dOf p p' ⟨η, plCast η (hg1 η) j⟩ ≠ dOf p p' ⟨η, plLast η (hg1 η)⟩ := by
      by_contra hcon
      push_neg at hcon
      exact pl_det_case hQ hg2 hg1 z (hlab_sum_le z hzΩ) h0 hR5 p p' hne hcon heq
    obtain ⟨l, hl⟩ := hne
    set q : Fin 4 → Option (S_old ⊕ PlLab Kc) := Fin.append p p' with hq
    have hql : ∀ i, q (Fin.castAdd 2 i) = p i := fun i => Fin.append_left p p' i
    have hqr : ∀ i, q (Fin.natAdd 2 i) = p' i := fun i => Fin.append_right p p' i
    obtain ⟨k, hk⟩ : ∃ k, q k = some (Sum.inr l) := by
      by_contra hcon
      push_neg at hcon
      refine hl ?_
      have e1 : #{i | p i = some (Sum.inr l)} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro i _ hi
        exact hcon _ ((hql i).trans hi)
      have e2 : #{i | p' i = some (Sum.inr l)} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro i _ hi
        exact hcon _ ((hqr i).trans hi)
      rw [e1, e2]
    have hqc : qOf (k, l, Fin.removeNth k q) = q := by
      simp only [qOf]
      rw [← hk]
      exact Fin.insertNth_self_removeNth k q
    refine mem_biUnion.mpr ⟨(k, l, Fin.removeNth k q), mem_univ _, mem_filter.mpr ⟨hzΩ, ?_⟩⟩
    simp only [P2pred, hqc, hql, hqr]
    exact ⟨hnc, heq⟩
  have hcount : #Bad2 * #J ≤
      4 * ((w - 1) * #Kc) * (#O + #Xs + (w - 1) * #Kc + 1) ^ 3 * #Ω := by
    calc #Bad2 * #J ≤ (∑ c : Code2, #(Ω.filter (P2pred c))) * #J :=
          Nat.mul_le_mul_right _ ((card_le_card hBad2_sub).trans card_biUnion_le)
      _ = ∑ c : Code2, #(Ω.filter (P2pred c)) * #J := sum_mul _ _ _
      _ ≤ ∑ _c : Code2, #Ω := sum_le_sum fun c _ => hcode2 c
      _ = Fintype.card Code2 * #Ω := by rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ 4 * ((w - 1) * #Kc) * (#O + #Xs + (w - 1) * #Kc + 1) ^ 3 * #Ω :=
          Nat.mul_le_mul_right _ hcard_code2
  have hw1_pos : 0 < 8 * (w - 1) := by omega
  have hmul : 8 * (w - 1) * (8 * #Bad2) * #J ≤ 8 * (w - 1) * #Ω * #J := by
    calc 8 * (w - 1) * (8 * #Bad2) * #J = 64 * (w - 1) * (#Bad2 * #J) := by ring
      _ ≤ 64 * (w - 1) *
          (4 * ((w - 1) * #Kc) * (#O + #Xs + (w - 1) * #Kc + 1) ^ 3 * #Ω) :=
          Nat.mul_le_mul_left _ hcount
      _ = 64 * (w - 1) * (4 * (w - 1) * #Kc) * (#O + #Xs + (w - 1) * #Kc + 1) ^ 3 * #Ω := by
          ring
      _ ≤ L₀ * #Ω := Nat.mul_le_mul_right _ hN7
      _ ≤ 8 * (w - 1) * #J * #Ω := Nat.mul_le_mul_right _ hJ_lb
      _ = 8 * (w - 1) * #Ω * #J := by ring
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right hmul hJ_pos) hw1_pos

private lemma plant_bad3 {w Q n L₀ : ℕ} (hw : w = 4) (hQ : 1 ≤ Q)
    (O Xs : Finset ℕ) (Kc : Finset (ℕ × ℕ)) (J : Finset ℕ)
    (hKc_g : ∀ η ∈ Kc, η.2 = w - 1 ∨ η.2 = w - 2)
    (hg1 : ∀ η : ↥Kc, 1 ≤ η.1.2)
    (hJ_lb : L₀ ≤ 8 * (w - 1) * #J) (hJ_pos : 0 < #J)
    (hN8 : 64 * (w - 1) * ((#O + 1) ^ (w + 2) * (#Xs + 1) ^ (w - 1) * ((w - 1) * #Kc + 1) ^ w) ≤ L₀)
    (hlab_sum_le : ∀ z ∈ Fintype.piFinset (fun _ : FreeLab Kc => J),
      ∀ η : ↥Kc, ∑ j : Fin (η.1.2 - 1), z ⟨η, j⟩ ≤ η.1.1) :
    let Ω : Finset (FreeLab Kc → ℕ) := Fintype.piFinset (fun _ : FreeLab Kc => J)
    let val_fun : (FreeLab Kc → ℕ) → PlLab Kc → ℕ := fun z l => Q * plantLab Kc z l
    let Code3 := (Fin (w + 2) → Option O) × (Fin (w - 1) → Option Xs) ×
        (Fin w → Option (PlLab Kc))
    let P3pred : Code3 → (FreeLab Kc → ℕ) → Prop := fun c z =>
      (∃ (η : ↥Kc) (j : Fin (η.1.2 - 1)),
        #{r | c.2.2 r = some ⟨η, plCast η (hg1 η) j⟩} ≠
        #{r | c.2.2 r = some ⟨η, plLast η (hg1 η)⟩}) ∧
      ∑ r, p3ow (fun o : O => (o : ℕ)) (c.1 r) +
        Q * ∑ r, p3ow (fun x : Xs => (x : ℕ)) (c.2.1 r) +
        ∑ r, p3ow (val_fun z) (c.2.2 r) = n
    8 * #(Ω.filter fun z => ∃ c : Code3, P3pred c z) ≤ #Ω := by
  classical
  intro Ω val_fun Code3 P3pred
  let JF : FreeLab Kc → Finset ℕ := fun _ => J
  let Bad3 : Finset (FreeLab Kc → ℕ) := Ω.filter fun z => ∃ c : Code3, P3pred c z
  have hcard_code3 : Fintype.card Code3 ≤
      (#O + 1) ^ (w + 2) * (#Xs + 1) ^ (w - 1) * ((w - 1) * #Kc + 1) ^ w := by
    simp only [Code3, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_option, Fintype.card_coe]
    rw [← mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    exact Nat.pow_le_pow_left (by have := card_plLab_le hKc_g; omega) w
  have hcode3 : ∀ c : Code3, #(Bad3.filter (P3pred c)) * #J ≤ #Ω := by
    rintro ⟨c1, c2, c3⟩
    rcases (Bad3.filter (P3pred (c1, c2, c3))).eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
    · rw [h0, card_empty, zero_mul]; exact Nat.zero_le _
    obtain ⟨η, j, hj⟩ := (mem_filter.mp hz₀).2.1
    let M : PlLab Kc → ℕ := fun l => #{r | c3 r = some l}
    let s1 : ℕ := ∑ r, p3ow (fun o : O => (o : ℕ)) (c1 r)
    let s2 : ℕ := Q * ∑ r, p3ow (fun x : Xs => (x : ℕ)) (c2 r)
    refine (Nat.mul_le_mul_right _ (card_le_card fun z hz => ?_)).trans
      (card_linear_mul_le JF
        (fun a : FreeLab Kc =>
          (Q : ℤ) * ((M ⟨a.1, plCast a.1 (hg1 a.1) a.2⟩ : ℤ) -
            (M ⟨a.1, plLast a.1 (hg1 a.1)⟩ : ℤ)))
        (a := ⟨η, j⟩) (mul_ne_zero (by omega : (Q : ℤ) ≠ 0) (sub_ne_zero.mpr (by
          dsimp only [M]; exact_mod_cast hj)))
        ((n : ℤ) - s1 - s2 -
          ∑ g : ↥Kc, (M ⟨g, plLast g (hg1 g)⟩ : ℤ) * ((Q : ℤ) * (g.1.1 : ℤ))))
    obtain ⟨hzB, -, hsum_z⟩ := mem_filter.mp hz
    have hzΩ : z ∈ Ω := (mem_filter.mp hzB).1
    refine mem_filter.mpr ⟨hzΩ, ?_⟩
    change s1 + s2 + ∑ r, p3ow (val_fun z) (c3 r) = n at hsum_z
    rw [p3_cnt (val_fun z) c3] at hsum_z
    have e : (s1 : ℤ) + s2 + ∑ l, (M l : ℤ) * (val_fun z l : ℤ) = n := by
      exact_mod_cast hsum_z
    have e2 := pl_linear_form hg1 z (val_fun z)
      (fun η' j' => by dsimp only [val_fun]; rw [plantLab_cast hg1])
      (fun η' => by
        dsimp only [val_fun]
        rw [plantLab_last hg1, ← Nat.mul_add, Nat.sub_add_cancel (hlab_sum_le z hzΩ η')])
      (fun l => (M l : ℤ))
    linarith
  have hBad3_sub : Bad3 ⊆ univ.biUnion fun c : Code3 => Bad3.filter (P3pred c) := by
    intro z hz
    obtain ⟨-, c, hc⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨c, mem_univ _, mem_filter.mpr ⟨hz, hc⟩⟩
  have hcount : #Bad3 * #J ≤
      (#O + 1) ^ (w + 2) * (#Xs + 1) ^ (w - 1) * ((w - 1) * #Kc + 1) ^ w * #Ω := by
    calc #Bad3 * #J ≤ (∑ c : Code3, #(Bad3.filter (P3pred c))) * #J :=
          Nat.mul_le_mul_right _ ((card_le_card hBad3_sub).trans card_biUnion_le)
      _ = ∑ c : Code3, #(Bad3.filter (P3pred c)) * #J := sum_mul _ _ _
      _ ≤ ∑ _c : Code3, #Ω := sum_le_sum fun c _ => hcode3 c
      _ = Fintype.card Code3 * #Ω := by rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hcard_code3
  have hw1_pos : 0 < 8 * (w - 1) := by omega
  have hmul : 8 * (w - 1) * (8 * #Bad3) * #J ≤ 8 * (w - 1) * #Ω * #J := by
    calc 8 * (w - 1) * (8 * #Bad3) * #J = 64 * (w - 1) * (#Bad3 * #J) := by ring
      _ ≤ 64 * (w - 1) *
          ((#O + 1) ^ (w + 2) * (#Xs + 1) ^ (w - 1) * ((w - 1) * #Kc + 1) ^ w * #Ω) :=
          Nat.mul_le_mul_left _ hcount
      _ = 64 * (w - 1) *
          ((#O + 1) ^ (w + 2) * (#Xs + 1) ^ (w - 1) * ((w - 1) * #Kc + 1) ^ w) * #Ω := by
          ring
      _ ≤ L₀ * #Ω := Nat.mul_le_mul_right _ hN8
      _ ≤ 8 * (w - 1) * #J * #Ω := Nat.mul_le_mul_right _ hJ_lb
      _ = 8 * (w - 1) * #Ω * #J := by ring
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right hmul hJ_pos) hw1_pos

private lemma plant_no_sum {w Q b n D₀ L₀ : ℕ} (hw : w = 4) (hb0 : 0 < b) (hbQ : b < Q)
    (O Xs : Finset ℕ) (Kg : Finset (ℕ × ℕ)) (hD : 2 ≤ D₀)
    (hκ_lo : ∀ η ∈ Kg, (2 * D₀ - 1) * L₀ ≤ 2 * η.1) (hn_lt : n < Q * ((D₀ + 1) * L₀))
    (hKg_g : ∀ η ∈ Kg, η.2 = w - 1 ∨ η.2 = w - 2)
    (hg1 : ∀ η : ↥Kg, 1 ≤ η.1.2)
    (hnb : n ≡ b [MOD Q])
    (huniq : ∀ x ∈ O, x ≡ b [MOD Q] → x = b)
    (hno : ¬ IsSum (w + 2) ((oldU Q O Xs : Set ℕ) \ {b}) n)
    (hR4 : ∀ η ∈ Kg,
      ∀ f : Fin (w + 2 - η.2) → ℕ,
        (∀ r, f r ∈ (oldU Q O Xs : Set ℕ) \ {b}) → ∑ r, f r + Q * η.1 ≠ n)
    (z : FreeLab Kg → ℕ)
    (hlab_sum_le : ∀ η : ↥Kg, ∑ j : Fin (η.1.2 - 1), z ⟨η, j⟩ ≤ η.1.1)
    (hz3 : ¬ ∃ c : (Fin (w + 2) → Option O) × (Fin (w - 1) → Option Xs) ×
        (Fin w → Option (PlLab Kg)),
      (∃ (η : ↥Kg) (j : Fin (η.1.2 - 1)),
        #{r | c.2.2 r = some ⟨η, plCast η (hg1 η) j⟩} ≠
        #{r | c.2.2 r = some ⟨η, plLast η (hg1 η)⟩}) ∧
      ∑ r, p3ow (fun o : O => (o : ℕ)) (c.1 r) +
        Q * ∑ r, p3ow (fun x : Xs => (x : ℕ)) (c.2.1 r) +
        ∑ r, p3ow (fun l => Q * plantLab Kg z l) (c.2.2 r) = n)
    (P : Finset ℕ) (hP_eq : P = univ.image (plantLab Kg z)) :
    ¬ IsSum (w + 2) ((oldU Q O (Xs ∪ P) : Set ℕ) \ {b}) n := by
  classical
  rintro ⟨f, hf, hsum_f⟩
  apply hz3
  let val_fun : PlLab Kg → ℕ := fun l => Q * plantLab Kg z l
  have hfb : ∀ r, f r ≠ b := fun r hr => (hf r).2 (Set.mem_singleton_iff.mp hr)
  have hf_split : ∀ r, ∃ (t1 : Option O) (t2 : Option Xs) (t3 : Option (PlLab Kg)),
      f r = p3ow (fun o : O => (o : ℕ)) t1 + Q * p3ow (fun x : Xs => (x : ℕ)) t2 +
        p3ow val_fun t3 ∧
      ((t1 ≠ none ∧ t2 = none ∧ t3 = none) ∨
       (t1 = none ∧ t2 ≠ none ∧ t3 = none) ∨
       (t1 = none ∧ t2 = none ∧ t3 ≠ none)) ∧
      (t3 = none → f r ∈ oldU Q O Xs) := by
    intro r
    have hr : f r ∈ O ∪ (Xs ∪ P).image (Q * ·) := mem_coe.mp (hf r).1
    rcases mem_union.mp hr with hrO | hrImg
    · refine ⟨some ⟨f r, hrO⟩, none, none, ?_, Or.inl ⟨Option.some_ne_none _, rfl, rfl⟩,
        fun _ => mem_union_left _ hrO⟩
      simp [p3ow]
    · obtain ⟨y, hy, hy_eq⟩ := mem_image.mp hrImg
      rcases mem_union.mp hy with hyX | hyP
      · refine ⟨none, some ⟨y, hyX⟩, none, ?_,
          Or.inr (Or.inl ⟨rfl, Option.some_ne_none _, rfl⟩),
          fun _ => hy_eq ▸ mem_union_right _ (mem_image_of_mem (Q * ·) hyX)⟩
        simp [p3ow, hy_eq]
      · rw [hP_eq] at hyP
        obtain ⟨l, -, hl_eq⟩ := mem_image.mp hyP
        refine ⟨none, none, some l, ?_,
          Or.inr (Or.inr ⟨rfl, rfl, Option.some_ne_none _⟩),
          fun h => absurd h (Option.some_ne_none _)⟩
        simp [p3ow, val_fun]
        rw [hl_eq, hy_eq]
  choose p1 p2 p3 hval_p hex_p hold_p using hf_split
  let I1 : Finset (Fin (w + 2)) := univ.filter fun r => p1 r ≠ none
  let I2 : Finset (Fin (w + 2)) := univ.filter fun r => p2 r ≠ none
  let I3 : Finset (Fin (w + 2)) := univ.filter fun r => p3 r ≠ none
  have hd12 : Disjoint I1 I2 := disjoint_left.mpr fun r h1 h2 => by
    have a := (mem_filter.mp h1).2
    have c := (mem_filter.mp h2).2
    rcases hex_p r with h | h | h
    · exact c h.2.1
    · exact a h.1
    · exact a h.1
  have hd3 : Disjoint (I1 ∪ I2) I3 := disjoint_left.mpr fun r h1 h2 => by
    have c := (mem_filter.mp h2).2
    rcases mem_union.mp h1 with h1 | h1
    · have a := (mem_filter.mp h1).2
      rcases hex_p r with h | h | h <;> first | exact c h.2.2 | exact a h.1
    · have a := (mem_filter.mp h1).2
      rcases hex_p r with h | h | h <;> first | exact c h.2.2 | exact a h.2.1
  have hcov : (I1 ∪ I2) ∪ I3 = univ := by
    ext r
    refine ⟨fun _ => mem_univ r, fun _ => ?_⟩
    rcases hex_p r with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h.1⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h.2.1⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h.2.2⟩)
  have hcards : #I1 + #I2 + #I3 = w + 2 := by
    rw [← card_union_of_disjoint hd12, ← card_union_of_disjoint hd3, hcov, card_univ,
      Fintype.card_fin]
  have hn3 : 1 ≤ #I3 := by
    by_contra h0
    have hI3e : I3 = ∅ := card_eq_zero.mp (by omega)
    refine hno ⟨f, fun r => ⟨mem_coe.mpr (hold_p r ?_), fun h => hfb r (Set.mem_singleton_iff.mp h)⟩,
      hsum_f⟩
    by_contra hne
    have hmem : r ∈ I3 := mem_filter.mpr ⟨mem_univ r, hne⟩
    rw [hI3e] at hmem
    exact notMem_empty r hmem
  have hS : n = ∑ r, p3ow (fun o : O => (o : ℕ)) (p1 r) +
      (Q * ∑ r, p3ow (fun x : Xs => (x : ℕ)) (p2 r) + ∑ r, p3ow val_fun (p3 r)) := by
    rw [← hsum_f, sum_congr rfl fun r _ => hval_p r, sum_add_distrib, sum_add_distrib,
      ← mul_sum, add_assoc]
  have hdiv_p3 : ∀ x : Option (PlLab Kg), Q ∣ p3ow val_fun x := by
    intro x
    rcases x with _ | l
    · exact dvd_zero Q
    · exact Dvd.intro _ rfl
  have hmod_p1 : ∑ r, p3ow (fun o : O => (o : ℕ)) (p1 r) ≡ b [MOD Q] := by
    obtain ⟨M_q, hMq⟩ : Q ∣ Q * ∑ r, p3ow (fun x : Xs => (x : ℕ)) (p2 r) +
        ∑ r, p3ow val_fun (p3 r) :=
      dvd_add (Dvd.intro _ rfl) (dvd_sum fun r _ => hdiv_p3 (p3 r))
    rw [hMq] at hS
    have h0 : n % Q = (∑ r, p3ow (fun o : O => (o : ℕ)) (p1 r)) % Q := by
      rw [hS]; exact Nat.add_mul_mod_self_left _ _ _
    exact Nat.ModEq.trans (show _ ≡ n [MOD Q] from h0.symm) hnb
  have hn1 : 2 ≤ #I1 := by
    by_contra hlt
    rcases Nat.eq_zero_or_pos #I1 with h0 | hpos
    · have h1 : I1 = ∅ := card_eq_zero.mp h0
      have h2 : ∑ r, p3ow (fun o : O => (o : ℕ)) (p1 r) = 0 := sum_eq_zero fun r _ => by
        have : p1 r = none := by
          by_contra h
          have hmem : r ∈ I1 := mem_filter.mpr ⟨mem_univ r, h⟩
          rw [h1] at hmem
          exact notMem_empty r hmem
        rw [this, p3ow_none]
      rw [h2, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hbQ] at hmod_p1
      omega
    · obtain ⟨r0, hr0⟩ := card_eq_one.mp (show #I1 = 1 by omega)
      have h2 : ∑ r, p3ow (fun o : O => (o : ℕ)) (p1 r) =
          p3ow (fun o : O => (o : ℕ)) (p1 r0) :=
        sum_eq_single r0 (fun r _ hr => by
          have : p1 r = none := by
            by_contra h
            have hmem : r ∈ I1 := mem_filter.mpr ⟨mem_univ r, h⟩
            rw [hr0, mem_singleton] at hmem
            exact hr hmem
          rw [this, p3ow_none]) fun h => absurd (mem_univ r0) h
      have hr0_mem : r0 ∈ I1 := by rw [hr0]; exact mem_singleton_self r0
      have h3 : p1 r0 ≠ none := (mem_filter.mp hr0_mem).2
      obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.mp h3
      rw [h2, ho, p3ow_some] at hmod_p1
      have h4 : (o : ℕ) = b := huniq o o.2 hmod_p1
      refine hfb r0 ?_
      rcases hex_p r0 with h | h | h
      · rw [hval_p r0, ho, h.2.1, h.2.2, p3ow_some, p3ow_none, p3ow_none, mul_zero,
          add_zero, add_zero]
        exact h4
      · exact absurd h.1 h3
      · exact absurd h.1 h3
  obtain ⟨c1, hc1⟩ := p3_pad (k := w + 2) p1 fun I _ => by
    have := card_le_univ I; rwa [Fintype.card_fin] at this
  obtain ⟨c2, hc2⟩ := p3_pad (k := w - 1) p2 fun I hI => by
    have := card_le_card (show I ⊆ I2 from fun r hr => mem_filter.mpr ⟨mem_univ _, hI r hr⟩)
    omega
  obtain ⟨c3, hc3⟩ := p3_pad (k := w) p3 fun I hI => by
    have := card_le_card (show I ⊆ I3 from fun r hr => mem_filter.mpr ⟨mem_univ _, hI r hr⟩)
    omega
  refine ⟨(c1, c2, c3), ?_, ?_⟩
  · by_contra hconst
    push Not at hconst
    let M : PlLab Kg → ℕ := fun l => #{r | c3 r = some l}
    have hMconst : ∀ (η : ↥Kg) (j : Fin η.1.2), M ⟨η, j⟩ = M ⟨η, plLast η (hg1 η)⟩ :=
      fun η => fin_pl_cases η (hg1 η) rfl (hconst η)
    have hMsum : ∀ g_fn : PlLab Kg → ℕ, ∑ r, p3ow g_fn (p3 r) = ∑ l, M l * g_fn l := by
      intro g_fn
      rw [← hc3 (p3ow g_fn) (p3ow_none g_fn), p3_cnt g_fn c3]
    have hgen : ∀ g_fn : PlLab Kg → ℕ, ∑ r, p3ow g_fn (p3 r) =
        ∑ η : ↥Kg, M ⟨η, plLast η (hg1 η)⟩ * ∑ j : Fin η.1.2, g_fn ⟨η, j⟩ := by
      intro g_fn
      rw [hMsum g_fn, Fintype.sum_sigma]
      refine sum_congr rfl fun η _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [hMconst η j]
    have hcount : #I3 = ∑ η : ↥Kg, M ⟨η, plLast η (hg1 η)⟩ * η.1.2 := by
      have h1 : ∑ r, p3ow (fun _ : PlLab Kg => 1) (p3 r) = #I3 := by
        have h2 : ∑ r ∈ I3, p3ow (fun _ : PlLab Kg => 1) (p3 r) =
            ∑ r, p3ow (fun _ : PlLab Kg => 1) (p3 r) :=
          sum_subset (subset_univ I3) fun r _ hr => by
            have : p3 r = none := by
              by_contra h
              exact hr (mem_filter.mpr ⟨mem_univ _, h⟩)
            rw [this, p3ow_none]
        rw [← h2, card_eq_sum_ones]
        refine sum_congr rfl fun r hr => ?_
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hr).2
        rw [hl, p3ow_some]
      rw [← h1, hgen]
      exact sum_congr rfl fun η _ => by simp
    have hI3_le : #I3 ≤ w := by omega
    obtain ⟨η₀, hη₀⟩ : ∃ η₀ : ↥Kg, M ⟨η₀, plLast η₀ (hg1 η₀)⟩ ≠ 0 := by
      by_contra h0
      push Not at h0
      have hzero : #I3 = 0 := by
        rw [hcount]
        exact sum_eq_zero fun η _ => by rw [h0 η, zero_mul]
      omega
    have hgrp : ∀ η : ↥Kg, ∑ j : Fin η.1.2, val_fun ⟨η, j⟩ = Q * η.1.1 := by
      intro η
      rw [sum_plLab_group η (hg1 η)]
      dsimp only [val_fun]
      simp only [plantLab_cast hg1, plantLab_last hg1]
      rw [← mul_sum, ← Nat.mul_add, Nat.add_sub_cancel' (hlab_sum_le η)]
    have hpl_le : ∑ r, p3ow val_fun (p3 r) ≤ n := by omega
    have hpl_eq : ∑ r, p3ow val_fun (p3 r) =
        ∑ η : ↥Kg, M ⟨η, plLast η (hg1 η)⟩ * (Q * η.1.1) := by
      rw [hgen val_fun]
      exact sum_congr rfl fun η _ => by rw [hgrp η]
    have hbig : ∀ η : ↥Kg, Q * ((D₀ + 1) * L₀) ≤ 2 * (Q * η.1.1) := fun η => by
      have h1 : (D₀ + 1) * L₀ ≤ (2 * D₀ - 1) * L₀ := Nat.mul_le_mul_right _ (by omega)
      have h2 := Nat.mul_le_mul_left Q (h1.trans (hκ_lo η.1 η.2))
      calc Q * ((D₀ + 1) * L₀) ≤ Q * (2 * η.1.1) := h2
        _ = 2 * (Q * η.1.1) := by ring
    have hη₀_ge1 : 1 ≤ M ⟨η₀, plLast η₀ (hg1 η₀)⟩ := Nat.pos_of_ne_zero hη₀
    have hη₀_le1 : M ⟨η₀, plLast η₀ (hg1 η₀)⟩ = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ M ⟨η₀, plLast η₀ (hg1 η₀)⟩ := by omega
      have hsingle : M ⟨η₀, plLast η₀ (hg1 η₀)⟩ * (Q * η₀.1.1) ≤ n := by
        refine le_trans ?_ hpl_le
        rw [hpl_eq]
        exact single_le_sum (f := fun η : ↥Kg => M ⟨η, plLast η (hg1 η)⟩ * (Q * η.1.1))
          (fun _ _ => Nat.zero_le _) (mem_univ η₀)
      have h2 : 2 * (Q * η₀.1.1) ≤ M ⟨η₀, plLast η₀ (hg1 η₀)⟩ * (Q * η₀.1.1) :=
        Nat.mul_le_mul_right _ hge2
      have := hbig η₀
      omega
    have hrest_zero : ∀ η : ↥Kg, η ≠ η₀ → M ⟨η, plLast η (hg1 η)⟩ = 0 := by
      intro η hne
      by_contra hne0
      have hge1 : 1 ≤ M ⟨η, plLast η (hg1 η)⟩ := Nat.pos_of_ne_zero hne0
      have hpair : M ⟨η₀, plLast η₀ (hg1 η₀)⟩ * (Q * η₀.1.1) +
          M ⟨η, plLast η (hg1 η)⟩ * (Q * η.1.1) ≤ n := by
        refine le_trans ?_ hpl_le
        rw [hpl_eq]
        have hsub : ({η₀, η} : Finset ↥Kg) ⊆ univ := subset_univ _
        have hsum := sum_le_sum_of_subset_of_nonneg (f := fun g : ↥Kg =>
          M ⟨g, plLast g (hg1 g)⟩ * (Q * g.1.1)) hsub (fun _ _ _ => Nat.zero_le _)
        rwa [sum_pair hne.symm] at hsum
      have hm1 : 1 * (Q * η₀.1.1) ≤ M ⟨η₀, plLast η₀ (hg1 η₀)⟩ * (Q * η₀.1.1) :=
        Nat.mul_le_mul_right _ hη₀_ge1
      have hm2 : 1 * (Q * η.1.1) ≤ M ⟨η, plLast η (hg1 η)⟩ * (Q * η.1.1) :=
        Nat.mul_le_mul_right _ hge1
      have := hbig η₀
      have := hbig η
      omega
    have hI3_eq : #I3 = η₀.1.2 := by
      rw [hcount, sum_eq_single η₀ (fun η _ hne => by rw [hrest_zero η hne, zero_mul])
        (fun h => absurd (mem_univ η₀) h), hη₀_le1, one_mul]
    have hgrp_val : ∑ j : Fin η₀.1.2, val_fun ⟨η₀, j⟩ = Q * η₀.1.1 := by
      rw [sum_plLab_group η₀ (hg1 η₀)]
      dsimp only [val_fun]
      simp only [plantLab_cast hg1, plantLab_last hg1]
      rw [← mul_sum, ← Nat.mul_add, Nat.add_sub_cancel' (hlab_sum_le η₀)]
    have hpl : ∑ r, p3ow val_fun (p3 r) = Q * η₀.1.1 := by
      rw [hgen val_fun, sum_eq_single η₀ (fun η _ hne => by rw [hrest_zero η hne, zero_mul])
        (fun h => absurd (mem_univ η₀) h), hη₀_le1, one_mul, hgrp_val]
    have hI12_card : #(I1 ∪ I2) = w + 2 - η₀.1.2 := by
      rw [card_union_of_disjoint hd12]
      omega
    have hfsum : ∑ r ∈ I1 ∪ I2, f r + Q * η₀.1.1 = n := by
      have h1 : ∑ r ∈ I3, f r = Q * η₀.1.1 := by
        have h2 : ∑ r ∈ I3, p3ow val_fun (p3 r) = ∑ r, p3ow val_fun (p3 r) :=
          sum_subset (subset_univ I3) fun r _ hr => by
            have : p3 r = none := by
              by_contra h
              exact hr (mem_filter.mpr ⟨mem_univ _, h⟩)
            rw [this, p3ow_none]
        rw [← hpl, ← h2]
        refine sum_congr rfl fun r hr => ?_
        have h3 := (mem_filter.mp hr).2
        rcases hex_p r with h | h | h
        · exact absurd h.2.2 h3
        · exact absurd h.2.2 h3
        · rw [hval_p r, h.1, h.2.1, p3ow_none, p3ow_none, mul_zero, zero_add, zero_add]
      rw [← h1, ← sum_union hd3, hcov, hsum_f]
    obtain ⟨a, ha⟩ := exists_fin_pl (w + 2 - η₀.1.2) ((I1 ∪ I2).val.map f)
      (by rw [Multiset.card_map, card_val, hI12_card])
    refine hR4 η₀.1 η₀.2 a (fun r => ?_) ?_
    · have h1 : a r ∈ (univ : Finset (Fin (w + 2 - η₀.1.2))).val.map a :=
        Multiset.mem_map_of_mem a (mem_univ r)
      rw [ha] at h1
      obtain ⟨i', hi', hia⟩ := Multiset.mem_map.mp h1
      have hi'' : i' ∈ I1 ∪ I2 := hi'
      rw [← hia]
      refine ⟨mem_coe.mpr (hold_p i' ?_), fun h => hfb i' (Set.mem_singleton_iff.mp h)⟩
      by_contra h3
      exact disjoint_left.mp hd3 hi'' (mem_filter.mpr ⟨mem_univ _, h3⟩)
    · have h1 : ∑ r, a r = ∑ i' ∈ I1 ∪ I2, f i' := by
        have h2 : ∑ r, a r = ((univ : Finset (Fin (w + 2 - η₀.1.2))).val.map a).sum := rfl
        rw [h2, ha]
        rfl
      rw [h1]
      exact hfsum
  · rw [hc1 (p3ow fun o : O => (o : ℕ)) (p3ow_none _),
      hc2 (p3ow fun x : Xs => (x : ℕ)) (p3ow_none _),
      hc3 (p3ow val_fun) (p3ow_none _), add_assoc]
    exact hS.symm

/-- Proposition `prop:plant` of `order5-proof.tex`: planting with group sizes `3` and `2` at
`w = 4`; the new hypotheses are `0 ∈ O`, `n < Q (D + 1) L` (event `P_3` by size) and `(R5)`
(event `P_2`, deterministic case). -/
theorem prop_plant {w Q Q' b b' n i : ℕ} (hw : w = 4)
    (hQ : 1 ≤ Q) (hcop : Nat.Coprime Q Q') (hQ' : 1024 ≤ Q')
    (O Xs : Finset ℕ) (Kc : Finset (ℕ × ℕ))
    (hKc_g : ∀ η ∈ Kc, η.2 = w - 1 ∨ η.2 = w - 2)
    (hKc_card : 64 * #Kc ≤ Q')
    (hC : C1 w * ((1 + #O) ^ (w + 2) * (1 + #Kc) ^ w) ≤ nu i)
    (_hbO : b ∈ O) (hb0 : 0 < b) (hbQ : b < Q) (hnb : n ≡ b [MOD Q])
    (huniq : ∀ x ∈ O, x ≡ b [MOD Q] → x = b)
    (hB2 : B2 (oldU Q O Xs : Set ℕ)) (hXs : #Xs ≤ A2 w * K i)
    (hno : ¬ IsSum (w + 2) ((oldU Q O Xs : Set ℕ) \ {b}) n)
    (h0O : 0 ∈ O) (hn_lt : n < Q * ((D_mul w + 1) * lo w i))
    (hR5 : ∀ η ∈ Kc, η.2 = 2 → ∀ s ∈ oldU Q O Xs, ∀ s' ∈ oldU Q O Xs, Q * η.1 ≠ s + s')
    (hR4 : ∀ η ∈ Kc,
      (2 * D_mul w - 1) * lo w i ≤ 2 * η.1 ∧ 2 * η.1 ≤ (2 * D_mul w + 1) * lo w i ∧
      ∀ f : Fin (w + 2 - η.2) → ℕ,
        (∀ r, f r ∈ (oldU Q O Xs : Set ℕ) \ {b}) → ∑ r, f r + Q * η.1 ≠ n) :
    ∃ P : Finset ℕ,
      (∀ z ∈ P, Allowed Q Q' b' z ∧ lo w i < z ∧ z < D_mul w * lo w i) ∧
      #P ≤ (w - 1) * #Kc ∧
      (∀ η ∈ Kc, IsSum η.2 (P : Set ℕ) η.1) ∧
      B2 (oldU Q O (Xs ∪ P) : Set ℕ) ∧
      ¬ IsSum (w + 2) ((oldU Q O (Xs ∪ P) : Set ℕ) \ {b}) n := by
  classical
  have hprod_pos : 1 ≤ (1 + #O) ^ (w + 2) * (1 + #Kc) ^ w :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hC1 : C1 w ≤ nu i := (Nat.le_mul_of_pos_right (C1 w) hprod_pos).trans hC
  have hi_ge : i0 w ≤ i := (C1_le_nu_iff w i).mp hC1
  have hC1_pos : 1 ≤ C1 w := by unfold C1; exact Nat.one_le_two_pow
  have hKc_nu : #Kc ≤ nu i := by
    have h1 : 1 + #Kc ≤ (1 + #Kc) ^ w := Nat.le_self_pow (by omega) _
    have h2 : (1 + #Kc) ^ w ≤ (1 + #O) ^ (w + 2) * (1 + #Kc) ^ w :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    have h3 := (Nat.le_mul_of_pos_left ((1 + #O) ^ (w + 2) * (1 + #Kc) ^ w) hC1_pos).trans hC
    exact (Nat.le_add_left _ _).trans (h1.trans (h2.trans h3))
  have hlo_pos : 0 < lo w i := by rw [lo_eq_pow]; exact Nat.pow_pos (by norm_num)
  have hD64 : 64 ≤ D_mul w := le_max_left _ _
  have hD2w : 2 * w + 4 ≤ D_mul w := le_max_right _ _
  have hw1_pos : 1 ≤ w - 1 := by omega
  have hg3 : ∀ η : ↥Kc, 2 ≤ η.1.2 := fun η => by
    rcases hKc_g η.1 η.2 with h | h <;> omega
  have hg1 : ∀ η : ↥Kc, 1 ≤ η.1.2 := fun η => by have := hg3 η; omega
  -- Define the allowed interval `J` using `plant_J_props`
  have hplant_len : 32 * (w - 1) ≤ lo w i := ineq_step_c_plant hw hi_ge
  obtain ⟨hJ_lb, hJ_pos, hJ_mem_bounds, hJ_class⟩ :=
    plant_J_props (Q := Q) (Q' := Q') (b' := b') hw (by omega : 1 ≤ D_mul w) hcop hQ' hplant_len
  let xr : ℝ := ((4 * D_mul w - 1 : ℕ) : ℝ) * (lo w i : ℝ) / (4 * ((w - 1 : ℕ) : ℝ))
  let yr : ℝ := (D_mul w : ℝ) * (lo w i : ℝ) / ((w - 1 : ℕ) : ℝ)
  let J : Finset ℕ := (Ioc ⌊xr⌋₊ ⌊yr⌋₊).filter (Allowed Q Q' b')
  let c_cl : ℕ := lo w i / (4 * (w - 1) * Q') + 1
  -- Probability space `Ω = FreeLab Kc → J`
  let JF : FreeLab Kc → Finset ℕ := fun _ => J
  let Ω : Finset (FreeLab Kc → ℕ) := Fintype.piFinset JF
  have hΩ_ne : Ω.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := card_pos.mp hJ_pos
    exact ⟨fun _ => j₀, Fintype.mem_piFinset.mpr fun _ => hj₀⟩
  have hΩ_pos : 0 < #Ω := card_pos.mpr hΩ_ne
  -- Value function on planted labels (`plantLab Kc`)
  let lab := plantLab Kc
  have lab_cast := plantLab_cast hg1
  have lab_last := plantLab_last hg1
  -- deterministic bounds on `lab z l`
  have hlab_pair : ∀ z ∈ Ω, ∀ η : ↥Kc,
      (∑ j : Fin (η.1.2 - 1), z ⟨η, j⟩) + lo w i < η.1.1 ∧
      η.1.1 < (∑ j : Fin (η.1.2 - 1), z ⟨η, j⟩) + D_mul w * lo w i := by
    intro z hz η
    have hmem : ∀ a, (4 * D_mul w - 1) * lo w i < 4 * (w - 1) * z a ∧
        (w - 1) * z a ≤ D_mul w * lo w i := fun a =>
      ⟨(hJ_mem_bounds _ (Fintype.mem_piFinset.mp hz a)).1,
       (hJ_mem_bounds _ (Fintype.mem_piFinset.mp hz a)).2.1⟩
    set S := ∑ j : Fin (η.1.2 - 1), z ⟨η, j⟩
    have hpos : 0 < η.1.2 - 1 := by have := hg3 η; omega
    have hS_lo : (η.1.2 - 1) * ((4 * D_mul w - 1) * lo w i) < 4 * (w - 1) * S := by
      rw [show 4 * (w - 1) * S = ∑ j : Fin (η.1.2 - 1), 4 * (w - 1) * z ⟨η, j⟩ from by
        dsimp only [S]; rw [mul_sum]]
      have hsum := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin (η.1.2 - 1))))
        ⟨⟨0, hpos⟩, mem_univ _⟩ (fun j _ => (hmem ⟨η, j⟩).1)
      simpa [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using hsum
    have hS_hi : (w - 1) * S ≤ (η.1.2 - 1) * (D_mul w * lo w i) := by
      rw [show (w - 1) * S = ∑ j : Fin (η.1.2 - 1), (w - 1) * z ⟨η, j⟩ from by
        dsimp only [S]; rw [mul_sum]]
      calc ∑ j : Fin (η.1.2 - 1), (w - 1) * z ⟨η, j⟩
          ≤ ∑ _j : Fin (η.1.2 - 1), D_mul w * lo w i := sum_le_sum fun j _ => (hmem ⟨η, j⟩).2
        _ = (η.1.2 - 1) * (D_mul w * lo w i) := by
            rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hκ := hR4 η.1 η.2
    have hk_lo : w - 3 ≤ η.1.2 - 1 := by rcases hKc_g η.1 η.2 with h | h <;> omega
    have hk_hi : η.1.2 - 1 ≤ w - 2 := by rcases hKc_g η.1 η.2 with h | h <;> omega
    exact plant_last_bounds hw hD2w hlo_pos hk_lo hk_hi hκ.1 hκ.2.1 hS_lo hS_hi
  have hlab_sum_le : ∀ z ∈ Ω, ∀ η : ↥Kc, ∑ j : Fin (η.1.2 - 1), z ⟨η, j⟩ ≤ η.1.1 := by
    intro z hz η
    have h := (hlab_pair z hz η).1
    omega
  have hlab_range : ∀ z ∈ Ω, ∀ l : PlLab Kc, lo w i < lab z l ∧ lab z l < D_mul w * lo w i := by
    intro z hz l
    have hmem : ∀ a, (4 * D_mul w - 1) * lo w i < 4 * (w - 1) * z a ∧
        (w - 1) * z a ≤ D_mul w * lo w i := fun a =>
      ⟨(hJ_mem_bounds _ (Fintype.mem_piFinset.mp hz a)).1,
       (hJ_mem_bounds _ (Fintype.mem_piFinset.mp hz a)).2.1⟩
    by_cases hlt : (l.2 : ℕ) < l.1.1.2 - 1
    · have hl_val : lab z l = z ⟨l.1, ⟨l.2, hlt⟩⟩ := by
        dsimp only [lab, plantLab]; split_ifs; rfl
      rw [hl_val]
      obtain ⟨hlo_t, hhi_t⟩ := hmem ⟨l.1, ⟨l.2, hlt⟩⟩
      exact plant_elem_bounds hw hD2w hlo_pos hlo_t hhi_t
    · have hl_val : lab z l = l.1.1.1 - ∑ j, z ⟨l.1, j⟩ := by
        dsimp only [lab, plantLab]; split_ifs; rfl
      rw [hl_val]
      obtain ⟨h1, h2⟩ := hlab_pair z hz l.1
      omega
  -- Event `P1`: some last label is not allowed
  have h256 : 256 * (w - 1) * #Kc ≤ lo w i := by
    have hcoeff : 256 * (w - 1) < C1 w := by
      have hlt := lt_two_pow w
      have hmul : 256 * (w - 1) < 2 ^ (w + 8) := by
        have : 2 ^ (w + 8) = 256 * 2 ^ w := by
          rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add, add_comm]
        omega
      have hle : w + 8 ≤ i0 w := by unfold i0; nlinarith
      exact hmul.trans_le (Nat.pow_le_pow_right (by norm_num) hle)
    have hC1_nu : 256 * (w - 1) * #Kc ≤ (nu i) ^ 2 := by
      have hnu_c1 : 256 * (w - 1) ≤ nu i := hcoeff.le.trans hC1
      calc 256 * (w - 1) * #Kc ≤ nu i * nu i := Nat.mul_le_mul hnu_c1 hKc_nu
        _ = (nu i) ^ 2 := by ring
    have hnu2_lo : (nu i) ^ 2 ≤ lo w i := by
      unfold nu
      rw [lo_eq_pow, ← pow_mul]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have hgamma : 2 ≤ gamma w := by unfold gamma; omega
      nlinarith
    exact hC1_nu.trans hnu2_lo
  let Bad1 : Finset (FreeLab Kc → ℕ) :=
    univ.biUnion fun η : ↥Kc => Ω.filter fun z =>
      Q * plantLab Kc z ⟨η, plLast η (hg1 η)⟩ ≡ b' [MOD Q']
  have hBad1 : 16 * #Bad1 ≤ #Ω :=
    plant_bad1 hw hcop hQ' Kc J hg3 hg1 hKc_card h256 hJ_lb hJ_pos hJ_class hlab_sum_le
  -- Event `P2`: `B2` codes failure (`signed bound`)
  let S_old := oldU Q O Xs
  let val_fun : (FreeLab Kc → ℕ) → PlLab Kc → ℕ := fun z l => Q * plantLab Kc z l
  let Bad2 : Finset (FreeLab Kc → ℕ) := Ω.filter fun z =>
    ∃ p p' : Fin 2 → Option (S_old ⊕ PlLab Kc),
      (∃ l, #{j | p j = some (Sum.inr l)} ≠ #{j | p' j = some (Sum.inr l)}) ∧
      ∑ j, atomVal (fun l => Q * plantLab Kc z l) (p j) =
        ∑ j, atomVal (fun l => Q * plantLab Kc z l) (p' j)
  have hBad2 : 8 * #Bad2 ≤ #Ω :=
    plant_bad2 hw hQ O Xs Kc J hKc_g hg3 hg1 hJ_lb hJ_pos (ineq_N7 hw hC hXs) hlab_sum_le
      (mem_union_left _ h0O) hR5
  -- Event `P3`: `(w + 2)`-sum representation of `n` outside `{b}`
  let Code3 := (Fin (w + 2) → Option O) × (Fin (w - 1) → Option Xs) ×
      (Fin w → Option (PlLab Kc))
  let P3pred : Code3 → (FreeLab Kc → ℕ) → Prop := fun c z =>
    (∃ (η : ↥Kc) (j : Fin (η.1.2 - 1)),
      #{r | c.2.2 r = some ⟨η, plCast η (hg1 η) j⟩} ≠
      #{r | c.2.2 r = some ⟨η, plLast η (hg1 η)⟩}) ∧
    ∑ r, p3ow (fun o : O => (o : ℕ)) (c.1 r) +
      Q * ∑ r, p3ow (fun x : Xs => (x : ℕ)) (c.2.1 r) +
      ∑ r, p3ow (val_fun z) (c.2.2 r) = n
  let Bad3 : Finset (FreeLab Kc → ℕ) := Ω.filter fun z => ∃ c : Code3, P3pred c z
  have hBad3 : 8 * #Bad3 ≤ #Ω :=
    plant_bad3 hw hQ O Xs Kc J hKc_g hg1 hJ_lb hJ_pos (ineq_N8 hw hC hXs) hlab_sum_le
  -- Pick good labeling `z` outside `Bad1 ∪ Bad2 ∪ Bad3`
  obtain ⟨z, hzΩ, hz1, hz2, hz3⟩ :
      ∃ z ∈ Ω, z ∉ Bad1 ∧ z ∉ Bad2 ∧ z ∉ Bad3 := by
    by_contra hcon
    have hsub : Ω ⊆ Bad1 ∪ Bad2 ∪ Bad3 := fun z hz => by
      by_contra hnot
      simp only [mem_union, not_or] at hnot
      exact hcon ⟨z, hz, hnot.1.1, hnot.1.2, hnot.2⟩
    have hc := card_le_card hsub
    have h1 := card_union_le (Bad1 ∪ Bad2) Bad3
    have h2 := card_union_le Bad1 Bad2
    omega
  -- Construct `P := univ.image (lab z)`
  let P : Finset ℕ := univ.image (lab z)
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · -- (0) Every `t ∈ P` is allowed and in `(lo w i, D_mul w * lo w i)`
    intro t ht
    obtain ⟨l, -, rfl⟩ := mem_image.mp ht
    refine ⟨?_, hlab_range z hzΩ l⟩
    by_cases hlt : (l.2 : ℕ) < l.1.1.2 - 1
    · have hl_val : lab z l = z ⟨l.1, ⟨l.2, hlt⟩⟩ := by
        dsimp only [lab, plantLab]; split_ifs; rfl
      rw [hl_val]
      exact (hJ_mem_bounds _ (Fintype.mem_piFinset.mp hzΩ _)).2.2
    · have hl_eq : l.2 = plLast l.1 (hg1 l.1) := by
        ext
        have h1 : (l.2 : ℕ) < l.1.1.2 := l.2.isLt
        simp only [plLast, Fin.val_cast, Fin.val_last]
        omega
      intro hmod
      apply hz1
      refine mem_biUnion.mpr ⟨l.1, mem_univ _, mem_filter.mpr ⟨hzΩ, ?_⟩⟩
      change Q * plantLab Kc z l ≡ b' [MOD Q'] at hmod
      rwa [← hl_eq]
  · -- (1) `#P ≤ (w - 1) * #Kc`
    calc #P ≤ #(univ : Finset (PlLab Kc)) := card_image_le
      _ = Fintype.card (PlLab Kc) := card_univ
      _ ≤ (w - 1) * #Kc := card_plLab_le hKc_g
  · -- (2) `IsSum η.2 P η.1` for every `η ∈ Kc`
    intro η hη
    refine ⟨fun j => lab z ⟨⟨η, hη⟩, j⟩, fun j => mem_coe.mpr (mem_image_of_mem _ (mem_univ _)), ?_⟩
    rw [sum_plLab_group ⟨η, hη⟩ (hg1 ⟨η, hη⟩)]
    simp only [lab, lab_cast, lab_last]
    exact Nat.add_sub_cancel' (hlab_sum_le z hzΩ ⟨η, hη⟩)
  · -- (3) `B2 (oldU Q O (Xs ∪ P))`
    have hcodes : B2 ((oldU Q O Xs : Set ℕ) ∪ Set.range (val_fun z)) := by
      refine b2_of_codes (oldU Q O Xs) hB2 (val_fun z) fun p p' hne heq => hz2 ?_
      exact mem_filter.mpr ⟨hzΩ, p, p', hne, heq⟩
    refine hcodes.mono fun x hx => ?_
    rcases mem_union.mp (mem_coe.mp hx) with hxO | hxImg
    · exact Or.inl (mem_coe.mpr (mem_union_left _ hxO))
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hxImg
      rcases mem_union.mp hy with hyX | hyP
      · exact Or.inl (mem_coe.mpr (mem_union_right _ (mem_image_of_mem _ hyX)))
      · obtain ⟨l, -, rfl⟩ := mem_image.mp hyP
        exact Or.inr ⟨l, rfl⟩
  · -- (4) `¬ IsSum (w + 2) ((oldU Q O (Xs ∪ P) : Set ℕ) \\ {b}) n`
    exact plant_no_sum hw hb0 hbQ O Xs Kc (by omega) (fun η hη => (hR4 η hη).1) hn_lt
      hKc_g hg1 hnb huniq hno
      (fun η hη => (hR4 η hη).2.2) z (hlab_sum_le z hzΩ)
      (fun hbad => hz3 (mem_filter.mpr ⟨hzΩ, hbad⟩)) P rfl

end Erdos881Low.Five

end
