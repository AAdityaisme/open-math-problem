/-
Copyright 2026 The crx-erdos-881 Authors.
SPDX-License-Identifier: Apache-2.0

Adapted from `Erdos881Low/Phase.lean` (general `w ≥ 5`) to `w = 4`, following Proposition
`prop:phase` of `order5-proof.tex`: the first-moment `B2` test is replaced by the defect filter
(Lemma `lem:filter`) and the bad event `P_c`.
-/
module

public import Erdos881Five.Params
public import Erdos881Low.Tools
public import Erdos881Low.Filter
public import Erdos881.LabelCount
public import Erdos881.ResidueTrap

/-!
# Proposition `prop:phase`: covering one phase while avoiding forbidden sums

This module proves `prop_phase` (Proposition `prop:phase` of `order5-proof.tex`) at `w = 4`.
-/

@[expose] public section

open Finset
open Erdos881No (IsSum card_linear_mul_le card_two_linear_mul_le card_congr_mul_le
  pow_mul_le_pow_succ card_avoid exists_good)

namespace Erdos881Low.Five

/-! ## Generic counting helpers (from `Erdos881/Core_BEL.lean`) -/

private theorem bel_markov {β : Type*} (Ω : Finset β) (f : β → ℕ) (M : ℕ) :
    #{z ∈ Ω | M ≤ f z} * M ≤ ∑ z ∈ Ω, f z :=
  calc #{z ∈ Ω | M ≤ f z} * M = ∑ z ∈ {z ∈ Ω | M ≤ f z}, M := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ z ∈ {z ∈ Ω | M ≤ f z}, f z := sum_le_sum fun z hz => (mem_filter.mp hz).2
    _ ≤ ∑ z ∈ Ω, f z := sum_le_sum_of_subset (filter_subset _ _)

private theorem bel_union_bound {β γ : Type*} [Fintype γ] (Ω Bad : Finset β) (P : γ → β → Prop)
    (hBad : ∀ z ∈ Bad, z ∈ Ω ∧ ∃ i, P i z) (N D : ℕ)
    (hP : ∀ i, ∀ S : Finset β, (∀ z ∈ S, z ∈ Ω ∧ P i z) → #S * D ≤ N) :
    #Bad * D ≤ Fintype.card γ * N := by
  classical
  have h1 : Bad ⊆ (univ : Finset γ).biUnion fun i => Bad.filter (P i) := fun z hz => by
    obtain ⟨-, i, hi⟩ := hBad z hz
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hz, hi⟩⟩
  calc #Bad * D ≤ (∑ i : γ, #(Bad.filter (P i))) * D :=
        Nat.mul_le_mul_right _ ((card_le_card h1).trans card_biUnion_le)
    _ = ∑ i : γ, #(Bad.filter (P i)) * D := sum_mul _ _ _
    _ ≤ ∑ _i : γ, N := sum_le_sum fun i _ => hP i _ fun z hz =>
        ⟨(hBad z (mem_filter.mp hz).1).1, (mem_filter.mp hz).2⟩
    _ = Fintype.card γ * N := by rw [sum_const, card_univ, smul_eq_mul]

private theorem bel_sum_count_mul_le {β γ : Type*} [Fintype γ] (Ω : Finset β) (P : β → γ → Prop)
    [∀ z i, Decidable (P z i)] (D : ℕ) (N : γ → ℕ) (h : ∀ i, #{z ∈ Ω | P z i} * D ≤ N i) :
    (∑ z ∈ Ω, #{i | P z i}) * D ≤ ∑ i, N i := by
  have hs : ∑ z ∈ Ω, #{i | P z i} = ∑ i, #{z ∈ Ω | P z i} := by
    simp only [card_filter]
    exact sum_comm
  rw [hs, sum_mul]
  exact sum_le_sum fun i _ => h i

private theorem bel_card_le_image_add {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α)
    (f : α → β) :
    #S ≤ #(S.image f) + #{p ∈ S ×ˢ S | p.1 ≠ p.2 ∧ f p.1 = f p.2} := by
  classical
  have hrep : ∀ v, v ∈ S.image f → ∃ a, a ∈ S ∧ f a = v := fun v hv => by
    obtain ⟨a, ha, hv⟩ := mem_image.mp hv
    exact ⟨a, ha, hv⟩
  have hne : ∀ v : β, ∃ a : Option α, v ∈ S.image f → ∃ a', a = some a' ∧ a' ∈ S ∧ f a' = v := by
    intro v
    by_cases hv : v ∈ S.image f
    · obtain ⟨a, ha, hf⟩ := hrep v hv
      exact ⟨some a, fun _ => ⟨a, rfl, ha, hf⟩⟩
    · exact ⟨none, fun h => absurd h hv⟩
  choose g hg using hne
  have hg' : ∀ a ∈ S, ∃ a', g (f a) = some a' ∧ a' ∈ S ∧ f a' = f a := fun a ha =>
    hg (f a) (mem_image_of_mem f ha)
  refine (card_le_card_of_injOn (t := (S.image f).disjSum
    {p ∈ S ×ˢ S | p.1 ≠ p.2 ∧ f p.1 = f p.2})
    (fun a => if g (f a) = some a then Sum.inl (f a) else Sum.inr (a, (g (f a)).getD a))
    ?_ ?_).trans_eq (card_disjSum _ _)
  · intro a ha
    have haS : a ∈ S := mem_coe.mp ha
    obtain ⟨a', h1, h2, h3⟩ := hg' a haS
    refine mem_coe.mpr ?_
    by_cases h : g (f a) = some a
    · simp only [h, ite_true]
      exact inl_mem_disjSum.mpr (mem_image_of_mem f haS)
    · simp only [h, ite_false]
      refine inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨haS, ?_⟩, ?_, ?_⟩)
      · simpa [h1] using h2
      · intro hEq
        apply h
        rw [h1] at hEq ⊢
        simp only [Option.getD_some] at hEq
        rw [← hEq]
      · simpa [h1] using h3.symm
  · intro a ha b hb hab
    by_cases h : g (f a) = some a
    · by_cases h' : g (f b) = some b
      · simp only [h, h', ite_true, Sum.inl.injEq] at hab
        rw [hab] at h
        exact Option.some.inj (h.symm.trans h')
      · simp [h, h'] at hab
    · by_cases h' : g (f b) = some b
      · simp [h, h'] at hab
      · simp only [h, h', ite_false, Sum.inr.injEq, Prod.mk.injEq] at hab
        exact hab.1

private theorem bel_exists_fin {α : Type*} (m : ℕ) (u : Multiset α) (h : u.card = m) :
    ∃ a : Fin m → α, (univ : Finset (Fin m)).val.map a = u := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep u
  have hl : l.length = m := h
  subst hl
  refine ⟨l.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get]
  rfl

/-! ## Linear forms on atoms -/

private lemma bel_sum_label {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] (g : κ → ι)
    (z : ι → ℤ) : ∑ i, z (g i) = ∑ l, (#{i | g i = l} : ℤ) * z l := by
  have h : ∀ i, z (g i) = ∑ l, if g i = l then z l else 0 := fun i => by simp
  rw [sum_congr rfl fun i _ => h i, sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

section atoms

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Old : Finset ℕ}

private lemma bel_atomVal_eq (val : ι → ℕ) (x : Option (Old ⊕ ι)) :
    atomVal val x = atomVal (fun _ : ι => 0) x +
      ∑ l, (if x = some (Sum.inr l) then 1 else 0) * val l := by
  rcases x with _ | (x | l0)
  · simp [atomVal]
  · simp [atomVal]
  · simp [atomVal]

private lemma bel_atomVal_sum {m : ℕ} (val : ι → ℕ) (p : Fin m → Option (Old ⊕ ι)) :
    ∑ i, atomVal val (p i) = ∑ i, atomVal (fun _ : ι => 0) (p i) +
      ∑ l, #{i | p i = some (Sum.inr l)} * val l := by
  rw [sum_congr rfl fun i _ => bel_atomVal_eq val (p i), sum_add_distrib]
  congr 1
  rw [sum_comm]
  simp only [card_filter, sum_mul]

private lemma bel_shAtomVal_eq (val : ι → ℕ) (x : Old ⊕ ι) :
    shAtomVal val x = shAtomVal (fun _ : ι => 0) x +
      ∑ l, (if x = Sum.inr l then 1 else 0) * val l := by
  rcases x with x | l0
  · simp [shAtomVal]
  · simp [shAtomVal]

private lemma bel_shAtomVal_sum {m : ℕ} (val : ι → ℕ) (p : Fin m → Old ⊕ ι) :
    ∑ i, shAtomVal val (p i) = ∑ i, shAtomVal (fun _ : ι => 0) (p i) +
      ∑ l, #{i | p i = Sum.inr l} * val l := by
  rw [sum_congr rfl fun i _ => bel_shAtomVal_eq val (p i), sum_add_distrib]
  congr 1
  rw [sum_comm]
  simp only [card_filter, sum_mul]

private lemma bel_ind_le (x : Option (Old ⊕ ι)) :
    (∑ l, if x = some (Sum.inr l) then 1 else 0) ≤ 1 := by
  rcases x with _ | (x | l0) <;> simp

private lemma bel_ind_eq (x : Option (Old ⊕ ι))
    (h : (∑ l, if x = some (Sum.inr l) then 1 else 0) = 1) : ∃ l, x = some (Sum.inr l) := by
  rcases x with _ | (x | l0)
  · simp at h
  · simp at h
  · exact ⟨l0, rfl⟩

private lemma bel_cnt_sum {m : ℕ} (p : Fin m → Option (Old ⊕ ι)) :
    ∑ l, #{i | p i = some (Sum.inr l)} =
      ∑ i, ∑ l, if p i = some (Sum.inr l) then 1 else 0 := by
  simp only [card_filter]
  exact sum_comm

/-- Event `B_{1, pair}`: length-2 codes that break `B2`. -/
private theorem phase_bad_B2 (J : ι → Finset ℕ) {D : ℕ} (hD : ∀ l, D ≤ #(J l)) {Q : ℕ}
    (hQ : 0 < Q) (Bad : Finset (ι → ℕ))
    (hBad : ∀ z ∈ Bad, z ∈ Fintype.piFinset J ∧ ∃ p p' : Fin 2 → Option (Old ⊕ ι),
      (∃ l, #{i | p i = some (Sum.inr l)} ≠ #{i | p' i = some (Sum.inr l)}) ∧
        ∑ i, atomVal (fun l => Q * z l) (p i) = ∑ i, atomVal (fun l => Q * z l) (p' i)) :
    #Bad * D ≤ (#Old + Fintype.card ι + 1) ^ 4 * #(Fintype.piFinset J) := by
  have hcard : Fintype.card ((Fin 2 → Option (Old ⊕ ι)) × (Fin 2 → Option (Old ⊕ ι))) =
      (#Old + Fintype.card ι + 1) ^ 4 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
      Fintype.card_sum, Fintype.card_coe]
    rw [← pow_add]
  rw [← hcard]
  refine bel_union_bound (Fintype.piFinset J) Bad
    (fun (c : (Fin 2 → Option (Old ⊕ ι)) × (Fin 2 → Option (Old ⊕ ι))) z =>
      (∃ l, #{i | c.1 i = some (Sum.inr l)} ≠ #{i | c.2 i = some (Sum.inr l)}) ∧
        ∑ i, atomVal (fun l => Q * z l) (c.1 i) = ∑ i, atomVal (fun l => Q * z l) (c.2 i))
    (fun z hz => ?_) _ D ?_
  · obtain ⟨h1, p, p', h2⟩ := hBad z hz
    exact ⟨h1, (p, p'), h2⟩
  · rintro ⟨p, p'⟩ S hS
    rcases S.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
    · rw [h0]; simp
    obtain ⟨l, hl⟩ := (hS z₀ hz₀).2.1
    simp only at hl
    refine (Nat.mul_le_mul ?_ (hD l)).trans (card_linear_mul_le J
      (fun l => (Q : ℤ) * ((#{i | p i = some (Sum.inr l)} : ℤ) -
        (#{i | p' i = some (Sum.inr l)} : ℤ))) (a := l) ?_
      ((∑ i, atomVal (fun _ : ι => 0) (p' i) : ℕ) - (∑ i, atomVal (fun _ : ι => 0) (p i) : ℕ) : ℤ))
    · refine card_le_card fun z hz => ?_
      obtain ⟨hz1, -, hz2⟩ := hS z hz
      refine mem_filter.mpr ⟨hz1, ?_⟩
      simp only at hz2
      rw [bel_atomVal_sum (fun l => Q * z l) p, bel_atomVal_sum (fun l => Q * z l) p'] at hz2
      have e : ((∑ i, atomVal (fun _ : ι => 0) (p i) : ℕ) : ℤ) +
          ∑ l, ((#{i | p i = some (Sum.inr l)} * (Q * z l) : ℕ) : ℤ) =
          ((∑ i, atomVal (fun _ : ι => 0) (p' i) : ℕ) : ℤ) +
          ∑ l, ((#{i | p' i = some (Sum.inr l)} * (Q * z l) : ℕ) : ℤ) := by
        rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add, ← Nat.cast_add, hz2]
      have e2 : ∑ l, (Q : ℤ) * ((#{i | p i = some (Sum.inr l)} : ℤ) -
          (#{i | p' i = some (Sum.inr l)} : ℤ)) * (z l : ℤ) =
          ∑ l, ((#{i | p i = some (Sum.inr l)} * (Q * z l) : ℕ) : ℤ) -
          ∑ l, ((#{i | p' i = some (Sum.inr l)} * (Q * z l) : ℕ) : ℤ) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
        ring
      rw [e2]
      linarith
    · have hQ' : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ.ne'
      refine mul_ne_zero hQ' (sub_ne_zero.mpr ?_)
      exact_mod_cast hl

/-- Event `B_{1, sh}`: length-2 codes that break `Bsh`. -/
private theorem phase_bad_Bsh (J : ι → Finset ℕ) {D : ℕ} (hD : ∀ l, D ≤ #(J l)) {Q : ℕ}
    (hQ : 0 < Q) (Pc : Finset (ℕ × ℕ)) (Bad : Finset (ι → ℕ))
    (hBad : ∀ z ∈ Bad, z ∈ Fintype.piFinset J ∧
      ∃ (p p' : Fin 2 → Old ⊕ ι) (cc' : Pc),
        (∃ l, #{i | p i = Sum.inr l} ≠ #{i | p' i = Sum.inr l}) ∧
        (∑ i, (shAtomVal (fun l => Q * z l) (p i) : ℤ)) -
          (∑ i, (shAtomVal (fun l => Q * z l) (p' i) : ℤ)) =
          ((cc'.1.2 : ℕ) : ℤ) - ((cc'.1.1 : ℕ) : ℤ)) :
    #Bad * D ≤ (#Old + Fintype.card ι) ^ 4 * #Pc * #(Fintype.piFinset J) := by
  have hcard : Fintype.card ((Fin 2 → Old ⊕ ι) × (Fin 2 → Old ⊕ ι) × Pc) =
      (#Old + Fintype.card ι) ^ 4 * #Pc := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_sum, Fintype.card_coe]
    ring
  rw [← hcard]
  refine bel_union_bound (Fintype.piFinset J) Bad
    (fun (c : (Fin 2 → Old ⊕ ι) × (Fin 2 → Old ⊕ ι) × Pc) z =>
      (∃ l, #{i | c.1 i = Sum.inr l} ≠ #{i | c.2.1 i = Sum.inr l}) ∧
        (∑ i, (shAtomVal (fun l => Q * z l) (c.1 i) : ℤ)) -
          (∑ i, (shAtomVal (fun l => Q * z l) (c.2.1 i) : ℤ)) =
          ((c.2.2.1.2 : ℕ) : ℤ) - ((c.2.2.1.1 : ℕ) : ℤ))
    (fun z hz => ?_) _ D ?_
  · obtain ⟨h1, p, p', cc', h2⟩ := hBad z hz
    exact ⟨h1, (p, p', cc'), h2⟩
  · rintro ⟨p, p', cc'⟩ S hS
    rcases S.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
    · rw [h0]; simp
    obtain ⟨l, hl⟩ := (hS z₀ hz₀).2.1
    simp only at hl
    let C₁ : ℕ := ∑ i, shAtomVal (fun _ : ι => 0) (p i)
    let C₂ : ℕ := ∑ i, shAtomVal (fun _ : ι => 0) (p' i)
    refine (Nat.mul_le_mul ?_ (hD l)).trans (card_linear_mul_le J
      (fun l => (Q : ℤ) * ((#{i | p i = Sum.inr l} : ℤ) -
        (#{i | p' i = Sum.inr l} : ℤ))) (a := l) ?_
      (((cc'.1.2 : ℕ) : ℤ) - ((cc'.1.1 : ℕ) : ℤ) + (C₂ : ℤ) - (C₁ : ℤ)))
    · refine card_le_card fun z hz => ?_
      obtain ⟨hz1, -, hz2⟩ := hS z hz
      refine mem_filter.mpr ⟨hz1, ?_⟩
      simp only at hz2
      have s1 : (∑ i, (shAtomVal (fun l => Q * z l) (p i) : ℤ)) =
          (C₁ : ℤ) + ∑ l, ((#{i | p i = Sum.inr l} * (Q * z l) : ℕ) : ℤ) := by
        dsimp only [C₁]
        rw [← Nat.cast_sum, bel_shAtomVal_sum (fun l => Q * z l) p, Nat.cast_add]
        congr 1
        exact Nat.cast_sum _ _
      have s2 : (∑ i, (shAtomVal (fun l => Q * z l) (p' i) : ℤ)) =
          (C₂ : ℤ) + ∑ l, ((#{i | p' i = Sum.inr l} * (Q * z l) : ℕ) : ℤ) := by
        dsimp only [C₂]
        rw [← Nat.cast_sum, bel_shAtomVal_sum (fun l => Q * z l) p', Nat.cast_add]
        congr 1
        exact Nat.cast_sum _ _
      have e2 : ∑ l, (Q : ℤ) * ((#{i | p i = Sum.inr l} : ℤ) -
          (#{i | p' i = Sum.inr l} : ℤ)) * (z l : ℤ) =
          ∑ l, ((#{i | p i = Sum.inr l} * (Q * z l) : ℕ) : ℤ) -
          ∑ l, ((#{i | p' i = Sum.inr l} * (Q * z l) : ℕ) : ℤ) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
        ring
      rw [e2]
      linarith
    · have hQ' : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ.ne'
      refine mul_ne_zero hQ' (sub_ne_zero.mpr ?_)
      exact_mod_cast hl

end atoms

/-! ## Labels of one phase -/

/-- Labels: `w - 1` rows of `K₀` small ones and `K₀` big ones. -/
abbrev Lab (w K₀ : ℕ) : Type := (Fin (w - 1) × Fin K₀) ⊕ Fin K₀

/-- The sum of a choice of small labels. -/
def ysum {w K₀ : ℕ} (y : Fin (w - 1) × Fin K₀ → ℕ) (ρ : Fin (w - 1) → Fin K₀) : ℕ :=
  ∑ r, y (r, ρ r)

/-- The `w` labels of a representation. -/
def rsLab {w K₀ : ℕ} (ρ : Fin (w - 1) → Fin K₀) (a : Fin K₀) :
    Option (Fin (w - 1)) → Lab w K₀
  | none => Sum.inr a
  | some r => Sum.inl (r, ρ r)

private lemma rsLab_injective {w K₀ : ℕ} (ρ : Fin (w - 1) → Fin K₀) (a : Fin K₀) :
    Function.Injective (rsLab ρ a) := by
  rintro (_ | r) (_ | r') h
  · rfl
  · simp [rsLab] at h
  · simp [rsLab] at h
  · simp only [rsLab, Sum.inl.injEq, Prod.mk.injEq] at h
    rw [h.1]

/-- Number of collisions between sums. -/
def bcoll {w K₀ : ℕ} (y : Fin (w - 1) × Fin K₀ → ℕ) : ℕ :=
  #{p : (Fin (w - 1) → Fin K₀) × (Fin (w - 1) → Fin K₀) |
    p.1 ≠ p.2 ∧ ysum y p.1 = ysum y p.2}

/-- Number of congruent pairs of sums. -/
def bcong {w K₀ : ℕ} (q' : ℕ) (y : Fin (w - 1) × Fin K₀ → ℕ) : ℕ :=
  #{p : (Fin (w - 1) → Fin K₀) × (Fin (w - 1) → Fin K₀) |
    (q' : ℤ) ∣ (ysum y p.1 : ℤ) - (ysum y p.2 : ℤ)}

/-- Big values that complete a choice of small labels to `u`. -/
def bcand {w K₀ : ℕ} (Jb : Finset ℕ) (u : ℕ) (y : Fin (w - 1) × Fin K₀ → ℕ) : Finset ℕ :=
  {v ∈ Jb | ∃ ρ : Fin (w - 1) → Fin K₀, v + ysum y ρ = u}

/-- The form `ysum ρ - ysum ρ'`. -/
def pairForm {w K₀ : ℕ} (ρ ρ' : Fin (w - 1) → Fin K₀) (l : Lab w K₀) : ℤ :=
  (#{r : Fin (w - 1) | (Sum.inl (r, ρ r) : Lab w K₀) = l} : ℤ) -
    (#{r : Fin (w - 1) | (Sum.inl (r, ρ' r) : Lab w K₀) = l} : ℤ)

private lemma ysum_sub_eq {w K₀ : ℕ} (z : Lab w K₀ → ℕ) (ρ ρ' : Fin (w - 1) → Fin K₀) :
    (ysum (fun q => z (Sum.inl q)) ρ : ℤ) - (ysum (fun q => z (Sum.inl q)) ρ' : ℤ) =
      ∑ l, pairForm ρ ρ' l * (z l : ℤ) := by
  have h1 := bel_sum_label (fun r : Fin (w - 1) => (Sum.inl (r, ρ r) : Lab w K₀))
    (fun l => (z l : ℤ))
  have h2 := bel_sum_label (fun r : Fin (w - 1) => (Sum.inl (r, ρ' r) : Lab w K₀))
    (fun l => (z l : ℤ))
  have h3 : ∑ l, pairForm ρ ρ' l * (z l : ℤ) =
      ∑ l, (#{r : Fin (w - 1) | (Sum.inl (r, ρ r) : Lab w K₀) = l} : ℤ) * (z l : ℤ) -
      ∑ l, (#{r : Fin (w - 1) | (Sum.inl (r, ρ' r) : Lab w K₀) = l} : ℤ) * (z l : ℤ) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [pairForm, sub_mul]
  have e1 : (ysum (fun q => z (Sum.inl q)) ρ : ℤ) =
      ∑ r : Fin (w - 1), (z (Sum.inl (r, ρ r)) : ℤ) := by
    rw [ysum, Nat.cast_sum]
  have e2 : (ysum (fun q => z (Sum.inl q)) ρ' : ℤ) =
      ∑ r : Fin (w - 1), (z (Sum.inl (r, ρ' r)) : ℤ) := by
    rw [ysum, Nat.cast_sum]
  rw [h3, e1, e2, ← h1, ← h2]

private lemma pairForm_coeff {w K₀ : ℕ} {ρ ρ' : Fin (w - 1) → Fin K₀} {r0 : Fin (w - 1)}
    (h : ρ r0 ≠ ρ' r0) :
    pairForm ρ ρ' (Sum.inl (r0, ρ r0)) = 1 := by
  have h1 : #{r : Fin (w - 1) | (Sum.inl (r, ρ r) : Lab w K₀) = Sum.inl (r0, ρ r0)} = 1 := by
    rw [card_eq_one]
    refine ⟨r0, ?_⟩
    ext r
    simp only [mem_filter, mem_univ, true_and, Sum.inl.injEq, Prod.mk.injEq, mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]⟩⟩
  have h2 : #{r : Fin (w - 1) | (Sum.inl (r, ρ' r) : Lab w K₀) = Sum.inl (r0, ρ r0)} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro r _ hr
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, h3⟩ := hr
    exact h h3.symm
  rw [pairForm, h1, h2]
  norm_num

private lemma bel_card_choices (w K₀ : ℕ) :
    Fintype.card (Fin (w - 1) → Fin K₀) = K₀ ^ (w - 1) := by
  simp only [Fintype.card_fun, Fintype.card_fin]

private lemma bel_card_pairs (w K₀ : ℕ) :
    Fintype.card ((Fin (w - 1) → Fin K₀) × (Fin (w - 1) → Fin K₀)) = (K₀ ^ (w - 1)) ^ 2 := by
  rw [Fintype.card_prod, bel_card_choices, sq]

private lemma bel_card_lab {w : ℕ} (hw : 1 ≤ w) (K₀ : ℕ) :
    Fintype.card (Lab w K₀) = w * K₀ := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  calc (w - 1) * K₀ + K₀ = (w - 1 + 1) * K₀ := by ring
    _ = w * K₀ := by rw [Nat.sub_add_cancel hw]

/-- Event 2: collisions, first moment. -/
private theorem phase_sum_coll {w K₀ D : ℕ} (J : Lab w K₀ → Finset ℕ) (hD : ∀ l, D ≤ #(J l)) :
    (∑ z ∈ Fintype.piFinset J, bcoll fun q => z (Sum.inl q)) * D ≤
      (K₀ ^ (w - 1)) ^ 2 * #(Fintype.piFinset J) := by
  have key := bel_sum_count_mul_le (Fintype.piFinset J)
    (fun (z : Lab w K₀ → ℕ) (p : (Fin (w - 1) → Fin K₀) × (Fin (w - 1) → Fin K₀)) =>
      p.1 ≠ p.2 ∧ ysum (fun q => z (Sum.inl q)) p.1 = ysum (fun q => z (Sum.inl q)) p.2) D
    (fun _ => #(Fintype.piFinset J)) ?_
  · rw [sum_const, card_univ, bel_card_pairs, smul_eq_mul] at key
    exact key
  · intro p
    by_cases hp : p.1 = p.2
    · have h0 : {z ∈ Fintype.piFinset J | p.1 ≠ p.2 ∧
          ysum (fun q => z (Sum.inl q)) p.1 = ysum (fun q => z (Sum.inl q)) p.2} = ∅ := by
        rw [filter_eq_empty_iff]
        intro z _ hz
        exact hz.1 hp
      rw [h0]
      simp
    · obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hp
      refine (Nat.mul_le_mul ?_ (hD (Sum.inl (r0, p.1 r0)))).trans
        (card_linear_mul_le J (pairForm p.1 p.2) (a := Sum.inl (r0, p.1 r0)) ?_ 0)
      · refine card_le_card fun z hz => ?_
        obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
        refine mem_filter.mpr ⟨hz1, ?_⟩
        rw [← ysum_sub_eq, hz2.2, sub_self]
      · rw [pairForm_coeff hr0]
        exact one_ne_zero

/-- Event 3: congruent pairs, first moment. -/
private theorem phase_sum_cong {w K₀ D c q' : ℕ} (J : Lab w K₀ → Finset ℕ)
    (hD : ∀ l, D ≤ #(J l))
    (hc : ∀ q, ∀ t₀ : ℕ,
      #((J (Sum.inl q)).filter fun t : ℕ => (q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ≤ c) :
    (∑ z ∈ Fintype.piFinset J, bcong q' fun q => z (Sum.inl q)) * D ≤
      (K₀ ^ (w - 1) * D + (K₀ ^ (w - 1)) ^ 2 * c) * #(Fintype.piFinset J) := by
  have key := bel_sum_count_mul_le (Fintype.piFinset J)
    (fun (z : Lab w K₀ → ℕ) (p : (Fin (w - 1) → Fin K₀) × (Fin (w - 1) → Fin K₀)) =>
      (q' : ℤ) ∣ (ysum (fun q => z (Sum.inl q)) p.1 : ℤ) -
        (ysum (fun q => z (Sum.inl q)) p.2 : ℤ)) D
    (fun p => ((if p.1 = p.2 then D else 0) + c) * #(Fintype.piFinset J)) ?_
  · have hd : ∑ p : (Fin (w - 1) → Fin K₀) × (Fin (w - 1) → Fin K₀),
        (if p.1 = p.2 then D else 0) = K₀ ^ (w - 1) * D := by
      rw [Fintype.sum_prod_type]
      have : ∀ a : Fin (w - 1) → Fin K₀,
          ∑ b : Fin (w - 1) → Fin K₀, (if a = b then D else 0) = D := fun a => by simp
      simp only [this]
      rw [sum_const, card_univ, bel_card_choices, smul_eq_mul]
    rw [← sum_mul, sum_add_distrib, hd, sum_const, card_univ, bel_card_pairs, smul_eq_mul] at key
    exact key
  · intro p
    by_cases hp : p.1 = p.2
    · rw [ite_eq_left]
      · refine (Nat.mul_le_mul_right _ (card_filter_le _ _)).trans ?_
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      · exact hp
    · simp only [hp, ite_false, zero_add]
      obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hp
      refine (Nat.mul_le_mul ?_ (hD (Sum.inl (r0, p.1 r0)))).trans
        (card_congr_mul_le J (pairForm p.1 p.2) (a := Sum.inl (r0, p.1 r0))
          (Or.inl (pairForm_coeff hr0)) q' c 0 (hc _))
      refine card_le_card fun z hz => ?_
      obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨hz1, ?_⟩
      rw [sub_zero, ← ysum_sub_eq]
      exact hz2

private lemma bel_nat1 {N e s im c co cand : ℕ} (h1 : e + s = N) (h2 : 4 * e < N) (h3 : s ≤ im + c)
    (h4 : c ≤ co) (h5 : 4 * co < N) (h6 : im ≤ cand) : N ≤ 2 * cand := by omega

private lemma bel_nat2 {N e co : ℕ} (h : e * e ≤ co) (h2 : 16 * co < N * N) : 4 * e < N := by
  by_contra hcon
  have hcon' : N ≤ 4 * e := not_lt.mp hcon
  have h3 : N * N ≤ 4 * e * (4 * e) := Nat.mul_le_mul hcon' hcon'
  have h4 : 4 * e * (4 * e) = 16 * (e * e) := by ring
  have h5 : 16 * (e * e) ≤ 16 * co := Nat.mul_le_mul_left 16 h
  rw [h4] at h3
  exact absurd (h3.trans h5) (not_le.mpr h2)

/-- Lower bound on `bcand`. -/
private theorem phase_cand_card {w K₀ q' : ℕ} (y : Fin (w - 1) × Fin K₀ → ℕ)
    (Jb : Finset ℕ) (u : ℕ) (hle : ∀ ρ, ysum y ρ ≤ u)
    (hbad : ∀ ρ ρ', u - ysum y ρ ∉ Jb → u - ysum y ρ' ∉ Jb →
      (q' : ℤ) ∣ (ysum y ρ : ℤ) - (ysum y ρ' : ℤ))
    (hcoll : 4 * bcoll y < K₀ ^ (w - 1)) (hcong : 16 * bcong q' y < (K₀ ^ (w - 1)) ^ 2) :
    K₀ ^ (w - 1) ≤ 2 * #(bcand Jb u y) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin (w - 1) → Fin K₀), ∀ ρ, ρ ∈ S ↔ u - ysum y ρ ∈ Jb :=
    ⟨univ.filter fun ρ => u - ysum y ρ ∈ Jb, fun ρ => by simp⟩
  have hN : #Sᶜ + #S = K₀ ^ (w - 1) := by
    rw [card_compl_add_card, bel_card_choices]
  have hE : #Sᶜ * #Sᶜ ≤ bcong q' y := by
    rw [← card_product, bcong]
    refine card_le_card fun p hp => ?_
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    refine mem_filter.mpr ⟨mem_univ _, hbad _ _ ?_ ?_⟩
    · exact fun h => (mem_compl.mp h1) ((hS _).mpr h)
    · exact fun h => (mem_compl.mp h2) ((hS _).mpr h)
  have h4 : 4 * #Sᶜ < K₀ ^ (w - 1) := bel_nat2 hE (by rw [← sq]; exact hcong)
  have hS2 := bel_card_le_image_add S fun ρ => u - ysum y ρ
  have hc2 : #{p ∈ S ×ˢ S | p.1 ≠ p.2 ∧ u - ysum y p.1 = u - ysum y p.2} ≤ bcoll y := by
    rw [bcoll]
    refine card_le_card fun p hp => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_univ _, h1, ?_⟩
    have h3 := hle p.1
    have h5 := hle p.2
    omega
  have him : #(S.image fun ρ => u - ysum y ρ) ≤ #(bcand Jb u y) := by
    refine card_le_card fun v hw => ?_
    obtain ⟨ρ, hρ, rfl⟩ := mem_image.mp hw
    refine mem_filter.mpr ⟨(hS ρ).mp hρ, ρ, ?_⟩
    have h3 := hle ρ
    omega
  exact bel_nat1 hN h4 hS2 hc2 hcoll him

/-- Big labels miss a large candidate set rarely. -/
private theorem phase_miss_card {K₀ : ℕ} (Jb C : Finset ℕ) (hC : C ⊆ Jb) {M : ℕ}
    (hM : M ≤ 2 * #C) :
    #{x ∈ Fintype.piFinset (fun _ : Fin K₀ => Jb) | ∀ a, x a ∉ C} * (K₀ * M) ≤
      2 * #Jb * #Jb ^ K₀ := by
  rw [card_avoid Jb C hC]
  have h1 := pow_mul_le_pow_succ (#Jb - #C) #C K₀
  rw [Nat.sub_add_cancel (card_le_card hC)] at h1
  calc (#Jb - #C) ^ K₀ * (K₀ * M) ≤ (#Jb - #C) ^ K₀ * (K₀ * (2 * #C)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM)
    _ = 2 * ((#Jb - #C) ^ K₀ * (K₀ * #C)) := by ring
    _ ≤ 2 * ((#Jb - #C) ^ K₀ * (#Jb + K₀ * #C)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    _ ≤ 2 * #Jb ^ (K₀ + 1) := Nat.mul_le_mul_left 2 h1
    _ = 2 * #Jb * #Jb ^ K₀ := by ring

private theorem phase_miss_total {w K₀ M : ℕ} (JY : Fin (w - 1) × Fin K₀ → Finset ℕ)
    (Jb : Finset ℕ) (Cand : (Fin (w - 1) × Fin K₀ → ℕ) → Finset ℕ) (hC : ∀ y, Cand y ⊆ Jb)
    (good : (Fin (w - 1) × Fin K₀ → ℕ) → Prop)
    (hgood : ∀ y ∈ Fintype.piFinset JY, good y → M ≤ 2 * #(Cand y))
    (Bad : Finset (Lab w K₀ → ℕ))
    (hBad : ∀ z ∈ Bad, z ∈ Fintype.piFinset (Sum.elim JY fun _ : Fin K₀ => Jb) ∧
      good (fun q => z (Sum.inl q)) ∧ ∀ a, z (Sum.inr a) ∉ Cand fun q => z (Sum.inl q)) :
    #Bad * (K₀ * M) ≤ 2 * #Jb * #(Fintype.piFinset (Sum.elim JY fun _ : Fin K₀ => Jb)) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin (w - 1) × Fin K₀ → ℕ),
      F = (Fintype.piFinset JY).filter good := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : (Fin (w - 1) × Fin K₀ → ℕ) → Finset (Fin K₀ → ℕ),
      ∀ y, X y = {x ∈ Fintype.piFinset (fun _ : Fin K₀ => Jb) | ∀ a, x a ∉ Cand y} :=
    ⟨_, fun _ => rfl⟩
  have h1 : #Bad ≤ ∑ y ∈ F, #(X y) := by
    have h2 : #Bad ≤ #(F.biUnion fun y => ({y} : Finset _) ×ˢ X y) := by
      refine card_le_card_of_injOn
        (fun z => ((fun q => z (Sum.inl q)), (fun a => z (Sum.inr a)))) ?_ ?_
      · intro z hz
        obtain ⟨hΩ, hg, hm⟩ := hBad z (mem_coe.mp hz)
        have hΩ' := Fintype.mem_piFinset.mp hΩ
        refine mem_coe.mpr (mem_biUnion.mpr ⟨fun q => z (Sum.inl q), ?_, ?_⟩)
        · rw [hF]
          exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun q => hΩ' (Sum.inl q), hg⟩
        · refine mem_product.mpr ⟨mem_singleton.mpr rfl, ?_⟩
          rw [hX]
          exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a => hΩ' (Sum.inr a), hm⟩
      · intro z _ z' _ h
        obtain ⟨e1, e2⟩ := Prod.mk.inj h
        funext l
        rcases l with q | a
        · exact congrFun e1 q
        · exact congrFun e2 a
    refine h2.trans (card_biUnion_le.trans (le_of_eq ?_))
    refine sum_congr rfl fun y _ => ?_
    rw [card_product, card_singleton, one_mul]
  have h2 : ∀ y ∈ F, #(X y) * (K₀ * M) ≤ 2 * #Jb * #Jb ^ K₀ := fun y hy => by
    rw [hF] at hy
    rw [hX]
    exact phase_miss_card Jb _ (hC y) (hgood y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
  have hΩ : #(Fintype.piFinset (Sum.elim JY fun _ : Fin K₀ => Jb)) =
      #(Fintype.piFinset JY) * #Jb ^ K₀ := by
    rw [Fintype.card_piFinset, Fintype.card_piFinset, Fintype.prod_sum_type]
    simp
  have hFle : #F ≤ #(Fintype.piFinset JY) := by
    rw [hF]
    exact card_filter_le _ _
  calc #Bad * (K₀ * M) ≤ (∑ y ∈ F, #(X y)) * (K₀ * M) := Nat.mul_le_mul_right _ h1
    _ = ∑ y ∈ F, #(X y) * (K₀ * M) := sum_mul _ _ _
    _ ≤ ∑ _y ∈ F, 2 * #Jb * #Jb ^ K₀ := sum_le_sum h2
    _ = #F * (2 * #Jb * #Jb ^ K₀) := by rw [sum_const, smul_eq_mul]
    _ ≤ #(Fintype.piFinset JY) * (2 * #Jb * #Jb ^ K₀) := Nat.mul_le_mul_right _ hFle
    _ = 2 * #Jb * #(Fintype.piFinset (Sum.elim JY fun _ : Fin K₀ => Jb)) := by
        rw [hΩ]; ring

/-! ## Spoiled representations (`P_h` and `P_t`) -/

private theorem phase_rs_card {w K₀ D : ℕ} (hw : 1 ≤ w) (J : Lab w K₀ → Finset ℕ)
    (hD : ∀ l, D ≤ #(J l)) (G X : Finset ℕ) (u : ℕ)
    (E : (Fin (w - 1) → Option (G ⊕ Lab w K₀)) → Prop)
    (hE : ∀ c', E c' → (∀ i, ∃ l, c' i = some (Sum.inr l)) → u ∉ X)
    (Bad : Finset (Lab w K₀ → ℕ))
    (hBad : ∀ z ∈ Bad, z ∈ Fintype.piFinset J ∧
      ∃ c : ((Fin (w - 1) → Fin K₀) × Fin K₀) × Option (Fin (w - 1)) ×
          (Fin (w - 1) → Option (G ⊕ Lab w K₀)) × X,
        E c.2.2.1 ∧ ∑ o, z (rsLab c.1.1 c.1.2 o) = u ∧
          z (rsLab c.1.1 c.1.2 c.2.1) + ∑ i, atomVal z (c.2.2.1 i) = (c.2.2.2 : ℕ)) :
    #Bad * (D * D) ≤
      (w * K₀ ^ w * (#G + w * K₀ + 1) ^ (w - 1) * #X) * #(Fintype.piFinset J) := by
  have hcard : Fintype.card (((Fin (w - 1) → Fin K₀) × Fin K₀) × Option (Fin (w - 1)) ×
      (Fin (w - 1) → Option (G ⊕ Lab w K₀)) × X) =
      w * K₀ ^ w * (#G + w * K₀ + 1) ^ (w - 1) * #X := by
    have h1 : Fintype.card (Option (G ⊕ Lab w K₀)) = #G + w * K₀ + 1 := by
      rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe, bel_card_lab hw]
    have h2 : Fintype.card (Fin (w - 1) → Option (G ⊕ Lab w K₀)) =
        (#G + w * K₀ + 1) ^ (w - 1) := by
      rw [Fintype.card_fun, h1, Fintype.card_fin]
    have h3 : Fintype.card (Option (Fin (w - 1))) = w := by
      rw [Fintype.card_option, Fintype.card_fin, Nat.sub_add_cancel hw]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      bel_card_choices, h2, h3, Fintype.card_fin, Fintype.card_coe]
    have hKw : K₀ ^ (w - 1) * K₀ = K₀ ^ w := by
      conv_rhs => rw [← Nat.sub_add_cancel hw, pow_succ]
    calc K₀ ^ (w - 1) * K₀ * (w * ((#G + w * K₀ + 1) ^ (w - 1) * #X))
        = w * (K₀ ^ (w - 1) * K₀) * (#G + w * K₀ + 1) ^ (w - 1) * #X := by ring
      _ = w * K₀ ^ w * (#G + w * K₀ + 1) ^ (w - 1) * #X := by rw [hKw]
  rw [← hcard]
  refine bel_union_bound (Fintype.piFinset J) Bad
    (fun (c : ((Fin (w - 1) → Fin K₀) × Fin K₀) × Option (Fin (w - 1)) ×
      (Fin (w - 1) → Option (G ⊕ Lab w K₀)) × X) z =>
      E c.2.2.1 ∧ ∑ o, z (rsLab c.1.1 c.1.2 o) = u ∧
        z (rsLab c.1.1 c.1.2 c.2.1) + ∑ i, atomVal z (c.2.2.1 i) = (c.2.2.2 : ℕ)) hBad _ _ ?_
  rintro ⟨⟨ρ, a⟩, o0, c', h⟩ S hS
  simp only at hS
  rcases S.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · rw [h0]; simp
  obtain ⟨α, hα⟩ : ∃ α : Lab w K₀ → ℤ, ∀ l, α l = (#{o | rsLab ρ a o = l} : ℤ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : Lab w K₀ → ℕ, ∀ l, n l = #{i | c' i = some (Sum.inr l)} :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Lab w K₀ → ℤ,
      ∀ l, β l = (if rsLab ρ a o0 = l then 1 else 0) + (n l : ℤ) := ⟨_, fun _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = ∑ i, atomVal (fun _ : Lab w K₀ => 0) (c' i) := ⟨_, rfl⟩
  have hαsum : ∀ z : Lab w K₀ → ℤ, ∑ o, z (rsLab ρ a o) = ∑ l, α l * z l := fun z => by
    rw [bel_sum_label (rsLab ρ a) z]
    exact sum_congr rfl fun l _ => by rw [hα]
  have hβsum : ∀ z : Lab w K₀ → ℤ,
      ∑ l, β l * z l = z (rsLab ρ a o0) + ∑ l, (n l : ℤ) * z l := fun z => by
    have : ∀ l, β l * z l = (if rsLab ρ a o0 = l then z l else 0) + (n l : ℤ) * z l :=
      fun l => by rw [hβ, add_mul, ite_mul, one_mul, zero_mul]
    rw [sum_congr rfl fun l _ => this l, sum_add_distrib]
    simp
  have hform1 : ∀ z ∈ S, ∑ l, α l * (z l : ℤ) = (u : ℤ) := fun z hz => by
    rw [← hαsum fun l => (z l : ℤ), ← Nat.cast_sum, (hS z hz).2.2.1]
  have hform2 : ∀ z ∈ S, ∑ l, β l * (z l : ℤ) = ((h : ℕ) : ℤ) - (C : ℤ) := fun z hz => by
    have e := (hS z hz).2.2.2
    rw [bel_atomVal_sum, ← hC] at e
    have e' : ((z (rsLab ρ a o0) : ℕ) : ℤ) + ((C : ℤ) + ∑ l, (n l : ℤ) * (z l : ℤ)) =
        ((h : ℕ) : ℤ) := by
      rw [← e, Nat.cast_add, Nat.cast_add, Nat.cast_sum]
      congr 2
      exact sum_congr rfl fun l _ => by rw [hn, Nat.cast_mul]
    rw [hβsum fun l => (z l : ℤ)]
    linarith
  have hαℓ : α (rsLab ρ a o0) = 1 := by
    rw [hα]
    have : #{o | rsLab ρ a o = rsLab ρ a o0} = 1 := by
      rw [card_eq_one]
      refine ⟨o0, ?_⟩
      ext o
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => rsLab_injective ρ a h, fun h => by rw [h]⟩
    rw [this]
    norm_num
  by_cases hb : ∃ b, α (rsLab ρ a o0) * β b - α b * β (rsLab ρ a o0) ≠ 0
  · obtain ⟨b, hb⟩ := hb
    refine (Nat.mul_le_mul ?_ (Nat.mul_le_mul (hD (rsLab ρ a o0)) (hD b))).trans
      (card_two_linear_mul_le J α β hb (u : ℤ) (((h : ℕ) : ℤ) - (C : ℤ)))
    exact card_le_card fun z hz =>
      mem_filter.mpr ⟨(hS z hz).1, hform1 z hz, hform2 z hz⟩
  · exfalso
    have hb' : ∀ b, β b = α b * β (rsLab ρ a o0) := fun b => by
      by_contra hne
      refine hb ⟨b, ?_⟩
      rw [hαℓ, one_mul]
      exact sub_ne_zero.mpr hne
    have hβℓ : (1 : ℤ) ≤ β (rsLab ρ a o0) := by
      rw [hβ]
      simp only [ite_true]
      have : (0 : ℤ) ≤ (n (rsLab ρ a o0) : ℤ) := Int.natCast_nonneg _
      linarith
    have hα1 : ∑ l, α l = (w : ℤ) := by
      have := hαsum fun _ => 1
      simp only [mul_one] at this
      rw [← this, sum_const, card_univ, Fintype.card_option, Fintype.card_fin]
      simp only [nsmul_eq_mul, mul_one]
      exact_mod_cast Nat.sub_add_cancel hw
    have hβ1 : ∑ l, β l = 1 + ((∑ l, n l : ℕ) : ℤ) := by
      have := hβsum fun _ => 1
      simp only [mul_one] at this
      rw [this, Nat.cast_sum]
    have hβ2 : ∑ l, β l = (w : ℤ) * β (rsLab ρ a o0) := by
      rw [sum_congr rfl fun l _ => hb' l, ← sum_mul, hα1]
    have hn1 : ∑ l, n l = ∑ i, ∑ l, if c' i = some (Sum.inr l) then 1 else 0 := by
      rw [← bel_cnt_sum c']
      exact sum_congr rfl fun l _ => hn l
    have hn2 : ∑ l, n l ≤ w - 1 := by
      rw [hn1]
      refine (sum_le_sum fun i _ => bel_ind_le (c' i)).trans ?_
      simp
    have hw_pos : (0 : ℤ) < (w : ℤ) := by exact_mod_cast hw
    have h1w : (1 : ℤ) + ((w - 1 : ℕ) : ℤ) = (w : ℤ) := by
      have : ((w - 1 : ℕ) : ℤ) = (w : ℤ) - 1 := Int.ofNat_sub hw
      omega
    have hle_w : (w : ℤ) * β (rsLab ρ a o0) ≤ (w : ℤ) := by
      rw [← hβ2, hβ1]
      have h3 : ((∑ l, n l : ℕ) : ℤ) ≤ ((w - 1 : ℕ) : ℤ) := by exact_mod_cast hn2
      omega
    have hge_w : (w : ℤ) ≤ (w : ℤ) * β (rsLab ρ a o0) := by nlinarith
    have hβ3 : β (rsLab ρ a o0) = 1 := by nlinarith
    have hn3 : ∑ l, n l = w - 1 := by
      have : (1 : ℤ) + ((∑ l, n l : ℕ) : ℤ) = (w : ℤ) := by
        rw [← hβ1, hβ2, hβ3, mul_one]
      omega
    have hall : ∀ i, ∃ l, c' i = some (Sum.inr l) := by
      intro i
      refine bel_ind_eq (c' i) (le_antisymm (bel_ind_le _) ?_)
      by_contra hlt
      have hlt' : (∑ l, if c' i = some (Sum.inr l) then 1 else 0) < 1 := not_le.mp hlt
      have : ∑ i, ∑ l, (if c' i = some (Sum.inr l) then 1 else 0) < ∑ _i : Fin (w - 1), 1 :=
        sum_lt_sum (fun i _ => bel_ind_le (c' i)) ⟨i, mem_univ i, hlt'⟩
      rw [← hn1, hn3] at this
      simp at this
    have hC0 : C = 0 := by
      rw [hC]
      refine sum_eq_zero fun i _ => ?_
      obtain ⟨l, hl⟩ := hall i
      rw [hl]
      rfl
    have hu : (u : ℤ) = ((h : ℕ) : ℤ) := by
      rw [← hform1 z₀ hz₀]
      have e := hform2 z₀ hz₀
      rw [hC0, Nat.cast_zero, sub_zero] at e
      rw [← e]
      exact sum_congr rfl fun l _ => by rw [hb' l, hβ3, mul_one]
    have hu' : u = (h : ℕ) := by exact_mod_cast hu
    exact hE c' (hS z₀ hz₀).2.1 hall (hu' ▸ h.2)

/-- Lift a multiset of at most `w - 1` values to atoms. -/
private theorem phase_lift {w K₀ : ℕ} (G : Finset ℕ) (z : Lab w K₀ → ℕ) (t : Multiset ℕ)
    (ht : ∀ x ∈ t, x ∈ G ∨ ∃ l, z l = x) (hcard : t.card ≤ w - 1) :
    ∃ c' : Fin (w - 1) → Option (G ⊕ Lab w K₀), ∑ i, atomVal z (c' i) = t.sum ∧
      (t.card < w - 1 → ∃ i, c' i = none) := by
  classical
  have hat : ∀ x : ℕ, ∃ o : Option (G ⊕ Lab w K₀),
      (x ∈ G ∨ ∃ l, z l = x) → atomVal z o = x := by
    intro x
    by_cases hx : x ∈ G
    · exact ⟨some (Sum.inl ⟨x, hx⟩), fun _ => rfl⟩
    · by_cases hl : ∃ l, z l = x
      · obtain ⟨l, hl⟩ := hl
        exact ⟨some (Sum.inr l), fun _ => hl⟩
      · exact ⟨none, fun h => absurd h (by tauto)⟩
  choose at_ hat using hat
  obtain ⟨c', hc'⟩ := bel_exists_fin (w - 1)
    (t.map at_ + Multiset.replicate ((w - 1) - t.card) none)
    (by simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]; omega)
  refine ⟨c', ?_, ?_⟩
  · have h1 : ∑ i, atomVal z (c' i) =
        (((univ : Finset (Fin (w - 1))).val.map c').map (atomVal z)).sum := by
      rw [Multiset.map_map]
      rfl
    rw [h1, hc', Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.map_map]
    have h2 : (t.map (atomVal z ∘ at_)) = t := by
      conv_rhs => rw [← Multiset.map_id t]
      exact Multiset.map_congr rfl fun x hx => hat x (ht x hx)
    have h3 : atomVal z (none : Option (G ⊕ Lab w K₀)) = 0 := rfl
    rw [h2, h3, Multiset.sum_replicate, smul_zero, add_zero]
  · intro hlt
    have h1 : (none : Option (G ⊕ Lab w K₀)) ∈ (univ : Finset (Fin (w - 1))).val.map c' := by
      rw [hc']
      refine Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨?_, rfl⟩))
      omega
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp h1
    exact ⟨i, hi⟩

/-! ## Defect witnesses: event `P_c` (`order5-proof.tex`, Proposition `prop:phase`) -/

/-- Two linear equations, the first the sum of a representation, the second a relation whose
coefficients sum to at most `2` in absolute value and are nonzero at a label of that
representation, have few common solutions. -/
private theorem phase_pc_two {w K₀ D : ℕ} (hw : 3 ≤ w) (J : Lab w K₀ → Finset ℕ)
    (hD : ∀ l, D ≤ #(J l)) (u : ℕ) (ρ : Fin (w - 1) → Fin K₀) (a : Fin K₀)
    (o0 : Option (Fin (w - 1))) (γ : Lab w K₀ → ℤ) (hγo : γ (rsLab ρ a o0) ≠ 0)
    (hγ1 : ∑ l, γ l ≤ 2) (hγ2 : -2 ≤ ∑ l, γ l) (Q : ℤ) (hQ : Q ≠ 0) (τ : ℤ)
    (S : Finset (Lab w K₀ → ℕ))
    (hS : ∀ z ∈ S, z ∈ Fintype.piFinset J ∧ ∑ o, z (rsLab ρ a o) = u ∧
      ∑ l, (Q * γ l) * (z l : ℤ) = τ) :
    #S * (D * D) ≤ #(Fintype.piFinset J) := by
  obtain ⟨α, hα⟩ : ∃ α : Lab w K₀ → ℤ, ∀ l, α l = (#{o | rsLab ρ a o = l} : ℤ) :=
    ⟨_, fun _ => rfl⟩
  have hαsum : ∀ z : Lab w K₀ → ℤ, ∑ o, z (rsLab ρ a o) = ∑ l, α l * z l := fun z => by
    rw [bel_sum_label (rsLab ρ a) z]
    exact sum_congr rfl fun l _ => by rw [hα]
  have hαℓ : α (rsLab ρ a o0) = 1 := by
    rw [hα]
    have : #{o | rsLab ρ a o = rsLab ρ a o0} = 1 := by
      rw [card_eq_one]
      refine ⟨o0, ?_⟩
      ext o
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => rsLab_injective ρ a h, fun h => by rw [h]⟩
    rw [this]
    norm_num
  have hα1 : ∑ l, α l = (w : ℤ) := by
    have := hαsum fun _ => 1
    simp only [mul_one] at this
    rw [← this, sum_const, card_univ, Fintype.card_option, Fintype.card_fin]
    simp only [nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ w)
  have hb : ∃ b, α (rsLab ρ a o0) * (Q * γ b) - α b * (Q * γ (rsLab ρ a o0)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hb' : ∀ b, γ b = α b * γ (rsLab ρ a o0) := fun b => by
      have h := hcon b
      rw [hαℓ, one_mul] at h
      have h2 : Q * (γ b - α b * γ (rsLab ρ a o0)) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h2 with h0 | h0
      · exact absurd h0 hQ
      · linarith
    have hsum : ∑ l, γ l = (w : ℤ) * γ (rsLab ρ a o0) := by
      rw [sum_congr rfl fun l _ => hb' l, ← sum_mul, hα1]
    have hw3 : (3 : ℤ) ≤ w := by exact_mod_cast hw
    rcases lt_or_gt_of_ne hγo with h | h
    · nlinarith
    · nlinarith
  obtain ⟨b, hb⟩ := hb
  refine (Nat.mul_le_mul le_rfl (Nat.mul_le_mul (hD (rsLab ρ a o0)) (hD b))).trans
    ((Nat.mul_le_mul_right _ ?_).trans
      (card_two_linear_mul_le J α (fun l => Q * γ l) hb (u : ℤ) τ))
  exact card_le_card fun z hz => mem_filter.mpr ⟨(hS z hz).1, by
    rw [← hαsum fun l => (z l : ℤ), ← Nat.cast_sum, (hS z hz).2.1], (hS z hz).2.2⟩

/-- The right-hand side of a defect witness: `0` for a `B2` defect and `c' - c` for a shifted
defect at the pair `(c, c')`. -/
def pcShift (Pc : Finset (ℕ × ℕ)) : Option Pc → ℤ
  | none => 0
  | some cc => ((cc.1.2 : ℕ) : ℤ) - ((cc.1.1 : ℕ) : ℤ)

/-- Four atoms with `x` inserted at slot `j`. -/
def pcQuad {α : Type*} (x : α) (j : Fin 4) (rest : Fin 3 → α) : Fin 4 → α :=
  Fin.insertNth j x rest

/-- A witness that the label `o` lies in the support of a defect: kind `(c1)` (an element of
`Old`), or kinds `(c2)`/`(c3)` (two pairs of atoms, one slot holding `o`). -/
def PcWit {w K₀ : ℕ} (Q : ℕ) (Old : Finset ℕ) (Pc : Finset (ℕ × ℕ)) (z : Lab w K₀ → ℕ)
    (o : Lab w K₀) :
    Old ⊕ (Fin 4 × (Fin 3 → Option (Old ⊕ Lab w K₀)) × Option Pc) → Prop
  | Sum.inl τ => Q * z o = (τ : ℕ)
  | Sum.inr (j, rest, opc) =>
      #{i : Fin 2 | pcQuad (some (Sum.inr o)) j rest (Fin.castAdd 2 i) = some (Sum.inr o)} ≠
        #{i : Fin 2 | pcQuad (some (Sum.inr o)) j rest (Fin.natAdd 2 i) = some (Sum.inr o)} ∧
      (∑ i : Fin 2, (atomVal (fun l => Q * z l)
          (pcQuad (some (Sum.inr o)) j rest (Fin.castAdd 2 i)) : ℤ)) -
        (∑ i : Fin 2, (atomVal (fun l => Q * z l)
          (pcQuad (some (Sum.inr o)) j rest (Fin.natAdd 2 i)) : ℤ)) = pcShift Pc opc

private lemma bel_cnt_le {ι : Type*} [Fintype ι] [DecidableEq ι] {Old : Finset ℕ} {m : ℕ}
    (p : Fin m → Option (Old ⊕ ι)) : ∑ l, #{i | p i = some (Sum.inr l)} ≤ m := by
  rw [bel_cnt_sum]
  refine (sum_le_sum fun i _ => bel_ind_le (p i)).trans ?_
  simp

private lemma bel_cnt_diff {ι : Type*} [Fintype ι] [DecidableEq ι] {Old : Finset ℕ}
    (p p' : Fin 2 → Option (Old ⊕ ι)) :
    ∑ l, ((#{i | p i = some (Sum.inr l)} : ℤ) - (#{i | p' i = some (Sum.inr l)} : ℤ)) ≤ 2 := by
  rw [sum_sub_distrib]
  have h1 : ((∑ l, #{i | p i = some (Sum.inr l)} : ℕ) : ℤ) ≤ 2 := by exact_mod_cast bel_cnt_le p
  rw [Nat.cast_sum] at h1
  have h2 : (0 : ℤ) ≤ ∑ l, (#{i | p' i = some (Sum.inr l)} : ℤ) :=
    sum_nonneg fun _ _ => by positivity
  linarith

/-- For a fixed code, the probability of `P_c` is at most `1 / D^2`. -/
private theorem phase_pc_code {w K₀ D Q : ℕ} (hw : 3 ≤ w) (hQ : 0 < Q) (J : Lab w K₀ → Finset ℕ)
    (hD : ∀ l, D ≤ #(J l)) (Old : Finset ℕ) (Pc : Finset (ℕ × ℕ)) (u : ℕ)
    (ρ : Fin (w - 1) → Fin K₀) (a : Fin K₀) (o0 : Option (Fin (w - 1)))
    (wit : Old ⊕ (Fin 4 × (Fin 3 → Option (Old ⊕ Lab w K₀)) × Option Pc))
    (S : Finset (Lab w K₀ → ℕ))
    (hS : ∀ z ∈ S, z ∈ Fintype.piFinset J ∧ ∑ o, z (rsLab ρ a o) = u ∧
      PcWit Q Old Pc z (rsLab ρ a o0) wit) :
    #S * (D * D) ≤ #(Fintype.piFinset J) := by
  classical
  set o := rsLab ρ a o0 with ho
  rcases wit with τ | ⟨j, rest, opc⟩
  · refine phase_pc_two hw J hD u ρ a o0 (fun l => if l = o then 1 else 0) (by simp [o])
      (by simp) (by simp) (Q : ℤ) (by exact_mod_cast hQ.ne') ((τ : ℕ) : ℤ) S fun z hz => ?_
    refine ⟨(hS z hz).1, (hS z hz).2.1, ?_⟩
    have h := (hS z hz).2.2
    simp only [PcWit] at h
    have e : ∀ l, ((Q : ℤ) * (if l = o then 1 else 0)) * (z l : ℤ) =
        if l = o then (Q : ℤ) * (z l : ℤ) else 0 := fun l => by split_ifs <;> ring
    rw [sum_congr rfl fun l _ => e l, sum_ite_eq' univ o, if_pos (mem_univ _)]
    exact_mod_cast h
  · rcases S.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
    · rw [h0]; simp
    set q := pcQuad (some (Sum.inr o)) j rest with hq
    set p : Fin 2 → Option (Old ⊕ Lab w K₀) := fun i => q (Fin.castAdd 2 i) with hp
    set p' : Fin 2 → Option (Old ⊕ Lab w K₀) := fun i => q (Fin.natAdd 2 i) with hp'
    have hcnt : #{i | p i = some (Sum.inr o)} ≠ #{i | p' i = some (Sum.inr o)} :=
      (hS z₀ hz₀).2.2.1
    obtain ⟨Cp, hCp⟩ : ∃ C : ℕ, C = ∑ i, atomVal (fun _ : Lab w K₀ => 0) (p i) := ⟨_, rfl⟩
    obtain ⟨Cp', hCp'⟩ : ∃ C : ℕ, C = ∑ i, atomVal (fun _ : Lab w K₀ => 0) (p' i) := ⟨_, rfl⟩
    refine phase_pc_two hw J hD u ρ a o0
      (fun l => (#{i | p i = some (Sum.inr l)} : ℤ) - (#{i | p' i = some (Sum.inr l)} : ℤ))
      (sub_ne_zero.mpr (by exact_mod_cast hcnt)) (bel_cnt_diff p p') ?_ (Q : ℤ)
      (by exact_mod_cast hQ.ne') (pcShift Pc opc - (Cp : ℤ) + (Cp' : ℤ)) S fun z hz => ?_
    · have h := bel_cnt_diff p' p
      rw [sum_sub_distrib] at h ⊢
      linarith
    refine ⟨(hS z hz).1, (hS z hz).2.1, ?_⟩
    have h := (hS z hz).2.2.2
    have e1 := bel_atomVal_sum (fun l => Q * z l) p
    have e2 := bel_atomVal_sum (fun l => Q * z l) p'
    rw [← hCp] at e1
    rw [← hCp'] at e2
    have e1' : (∑ i, (atomVal (fun l => Q * z l) (p i) : ℤ)) =
        (Cp : ℤ) + ∑ l, (#{i | p i = some (Sum.inr l)} : ℤ) * ((Q : ℤ) * (z l : ℤ)) := by
      rw [← Nat.cast_sum, e1]
      push_cast
      rfl
    have e2' : (∑ i, (atomVal (fun l => Q * z l) (p' i) : ℤ)) =
        (Cp' : ℤ) + ∑ l, (#{i | p' i = some (Sum.inr l)} : ℤ) * ((Q : ℤ) * (z l : ℤ)) := by
      rw [← Nat.cast_sum, e2]
      push_cast
      rfl
    have h' : (∑ i, (atomVal (fun l => Q * z l) (p i) : ℤ)) -
        (∑ i, (atomVal (fun l => Q * z l) (p' i) : ℤ)) = pcShift Pc opc := h
    rw [e1', e2'] at h'
    have e3 : ∑ l, ((Q : ℤ) * ((#{i | p i = some (Sum.inr l)} : ℤ) -
        (#{i | p' i = some (Sum.inr l)} : ℤ))) * (z l : ℤ) =
        ∑ l, (#{i | p i = some (Sum.inr l)} : ℤ) * ((Q : ℤ) * (z l : ℤ)) -
          ∑ l, (#{i | p' i = some (Sum.inr l)} : ℤ) * ((Q : ℤ) * (z l : ℤ)) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun l _ => by ring
    rw [e3]
    linarith

/-- Turn a pair of atom pairs in which `o` occurs with different multiplicities into a code. -/
private theorem pc_encode {w K₀ Q : ℕ} (Old : Finset ℕ) (Pc : Finset (ℕ × ℕ))
    (z : Lab w K₀ → ℕ) (o : Lab w K₀) (p p' : Fin 2 → Option (Old ⊕ Lab w K₀))
    (opc : Option Pc)
    (hcnt : #{i | p i = some (Sum.inr o)} ≠ #{i | p' i = some (Sum.inr o)})
    (hval : (∑ i, (atomVal (fun l => Q * z l) (p i) : ℤ)) -
      (∑ i, (atomVal (fun l => Q * z l) (p' i) : ℤ)) = pcShift Pc opc) :
    ∃ wit, PcWit Q Old Pc z o wit := by
  classical
  set q : Fin 4 → Option (Old ⊕ Lab w K₀) := Fin.append p p' with hq
  have hql : ∀ i, q (Fin.castAdd 2 i) = p i := fun i => Fin.append_left p p' i
  have hqr : ∀ i, q (Fin.natAdd 2 i) = p' i := fun i => Fin.append_right p p' i
  obtain ⟨j, hj⟩ : ∃ j, q j = some (Sum.inr o) := by
    by_contra hcon
    push_neg at hcon
    refine hcnt ?_
    have e1 : #{i | p i = some (Sum.inr o)} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i _ hi
      exact hcon _ ((hql i).trans hi)
    have e2 : #{i | p' i = some (Sum.inr o)} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i _ hi
      exact hcon _ ((hqr i).trans hi)
    rw [e1, e2]
  have hquad : pcQuad (some (Sum.inr o)) j (Fin.removeNth j q) = q := by
    rw [pcQuad, ← hj]
    exact Fin.insertNth_self_removeNth j q
  refine ⟨Sum.inr (j, Fin.removeNth j q, opc), ?_⟩
  simp only [PcWit, hquad, hql, hqr]
  exact ⟨hcnt, hval⟩

private lemma card_filter_fin_eq_count {α : Type*} [DecidableEq α] {m : ℕ} (p : Fin m → α)
    (x : α) : #{i | p i = x} = ((univ : Finset (Fin m)).val.map p).count x := by
  rw [Multiset.count_map, card_def, filter_val]
  congr 1
  exact Multiset.filter_congr fun i _ => eq_comm

/-- Encode a multiset of at most two elements of `Old ∪ Q·Z` as two atoms, so that the label `o`
stands exactly for the value `Q * z o` (which is not in `Old`). -/
private theorem pc_lift {w K₀ Q : ℕ} (Old : Finset ℕ) (z : Lab w K₀ → ℕ) (o : Lab w K₀)
    (ho : Q * z o ∉ Old) (s : Multiset ℕ) (hs : ∀ x ∈ s, x ∈ Old ∨ ∃ l, Q * z l = x)
    (hcard : s.card ≤ 2) :
    ∃ p : Fin 2 → Option (Old ⊕ Lab w K₀),
      ∑ i, atomVal (fun l => Q * z l) (p i) = s.sum ∧
        #{i | p i = some (Sum.inr o)} = s.count (Q * z o) := by
  classical
  have hat : ∀ x : ℕ, ∃ c : Option (Old ⊕ Lab w K₀), (x ∈ Old ∨ ∃ l, Q * z l = x) →
      atomVal (fun l => Q * z l) c = x ∧ (c = some (Sum.inr o) ↔ x = Q * z o) := by
    intro x
    by_cases hx : x ∈ Old
    · refine ⟨some (Sum.inl ⟨x, hx⟩), fun _ => ⟨rfl, ?_⟩⟩
      refine iff_of_false (by simp) ?_
      rintro rfl
      exact ho hx
    · by_cases hxo : x = Q * z o
      · exact ⟨some (Sum.inr o), fun _ => ⟨hxo.symm, iff_of_true rfl hxo⟩⟩
      · by_cases hl : ∃ l, Q * z l = x
        · obtain ⟨l, hl⟩ := hl
          refine ⟨some (Sum.inr l), fun _ => ⟨hl, iff_of_false ?_ hxo⟩⟩
          intro h
          simp only [Option.some.injEq, Sum.inr.injEq] at h
          exact hxo (h ▸ hl.symm)
        · exact ⟨none, fun h => absurd h (by tauto)⟩
  choose at_ hat using hat
  obtain ⟨p, hp⟩ := bel_exists_fin 2 (s.map at_ + Multiset.replicate (2 - s.card) none)
    (by simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]; omega)
  refine ⟨p, ?_, ?_⟩
  · have h1 : ∑ i, atomVal (fun l => Q * z l) (p i) =
        (((univ : Finset (Fin 2)).val.map p).map (atomVal fun l => Q * z l)).sum := by
      rw [Multiset.map_map]
      rfl
    rw [h1, hp, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.map_map]
    have h2 : s.map ((atomVal fun l => Q * z l) ∘ at_) = s := by
      conv_rhs => rw [← Multiset.map_id s]
      exact Multiset.map_congr rfl fun x hx => (hat x (hs x hx)).1
    have h3 : atomVal (fun l => Q * z l) (none : Option (Old ⊕ Lab w K₀)) = 0 := rfl
    rw [h2, h3, Multiset.sum_replicate, smul_zero, add_zero]
  · rw [card_filter_fin_eq_count, hp, Multiset.count_add, Multiset.count_replicate,
      if_neg (by simp), add_zero, Multiset.count_map, Multiset.count_eq_card_filter_eq]
    congr 1
    exact Multiset.filter_congr fun x hx => by
      rw [eq_comm, (hat x (hs x hx)).2, eq_comm]

/-! ## Abstract phase theorem -/

private lemma bel_scale {x D N W m : ℕ} (hD : 0 < D) (h : x * D ≤ N * W) (h2 : m * N ≤ D) :
    m * x ≤ W := by
  refine Nat.le_of_mul_le_mul_right ?_ hD
  calc m * x * D = m * (x * D) := by ring
    _ ≤ m * (N * W) := Nat.mul_le_mul_left m h
    _ = m * N * W := by ring
    _ ≤ D * W := Nat.mul_le_mul_right W h2
    _ = W * D := Nat.mul_comm _ _

private lemma bel_nat4 {a m h t d W x : ℕ} (h1 : 32 * a * m ≤ W) (h2 : 32 * a * h ≤ W)
    (h3 : 32 * a * t ≤ W) (h4 : 32 * a * d ≤ W) (hx : x ≤ m + h + t + d) : 8 * a * x ≤ W := by
  have h5 : 8 * a * x ≤ 8 * a * (m + h + t + d) := Nat.mul_le_mul_left _ hx
  have e : 4 * (8 * a * (m + h + t + d)) = 32 * a * m + 32 * a * h + 32 * a * t + 32 * a * d := by
    ring
  linarith

/-- The `P_c` code type: a representation, one of its labels, and a defect witness. -/
abbrev PcCode (w K₀ : ℕ) (Old : Finset ℕ) (Pc : Finset (ℕ × ℕ)) : Type :=
  ((Fin (w - 1) → Fin K₀) × Fin K₀) × Option (Fin (w - 1)) ×
    (Old ⊕ (Fin 4 × (Fin 3 → Option (Old ⊕ Lab w K₀)) × Option Pc))

private lemma card_pcCode {w : ℕ} (hw : 1 ≤ w) (K₀ : ℕ) (Old : Finset ℕ)
    (Pc : Finset (ℕ × ℕ)) :
    Fintype.card (PcCode w K₀ Old Pc) =
      w * K₀ ^ w * (#Old + 4 * (#Old + w * K₀ + 1) ^ 3 * (1 + #Pc)) := by
  have h1 : Fintype.card (Option (Old ⊕ Lab w K₀)) = #Old + w * K₀ + 1 := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe, bel_card_lab hw]
  have h3 : Fintype.card (Option (Fin (w - 1))) = w := by
    rw [Fintype.card_option, Fintype.card_fin, Nat.sub_add_cancel hw]
  have hKw : K₀ ^ (w - 1) * K₀ = K₀ ^ w := by
    conv_rhs => rw [← Nat.sub_add_cancel hw, pow_succ]
  simp only [PcCode, Fintype.card_prod, Fintype.card_sum, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, Fintype.card_option, h1, h3]
  rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe, bel_card_lab hw] at *
  rw [← hKw]
  ring

private theorem phase_abstract {w K₀ D ν₀ c Q Q' : ℕ} (hw : 3 ≤ w)
    (Js Jb U G H Tt Old : Finset ℕ) (Pc : Finset (ℕ × ℕ))
    (hK : 0 < K₀) (hD0 : 0 < D) (hQ : 0 < Q) (hJs : D ≤ #Js) (hJb : D ≤ #Jb)
    (hOld : B2 (Old : Set ℕ))
    (hPc : ∀ p ∈ Pc, 0 < p.1 ∧ p.1 < p.2 ∧ p.1 ∈ Old ∧ p.2 ∈ Old)
    (hBsh : Bsh (Old : Set ℕ) (Pc : Set (ℕ × ℕ)))
    (hcls : ∀ t₀ : ℕ, #(Js.filter fun t : ℕ => (Q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ≤ c)
    (hcand1 : ∀ u ∈ U, ∀ y : Fin (w - 1) × Fin K₀ → ℕ, (∀ q, y q ∈ Js) → ∀ ρ, ysum y ρ ≤ u)
    (hcand2 : ∀ u ∈ U, ∀ y : Fin (w - 1) × Fin K₀ → ℕ, (∀ q, y q ∈ Js) → ∀ ρ ρ',
      u - ysum y ρ ∉ Jb → u - ysum y ρ' ∉ Jb → (Q' : ℤ) ∣ (ysum y ρ : ℤ) - (ysum y ρ' : ℤ))
    (hUH : ∀ u ∈ U, u ∉ H) (hG : FF w H Tt G)
    (n1 : 32 * (ν₀ * (w * K₀ ^ w * (#Old + 4 * (#Old + w * K₀ + 1) ^ 3 * (1 + #Pc)))) ≤ D * D)
    (n2 : 32 * K₀ ^ (w - 1) ≤ D)
    (n3 : 128 * (K₀ ^ (w - 1) * D + (K₀ ^ (w - 1)) ^ 2 * c) ≤ (K₀ ^ (w - 1)) ^ 2 * D)
    (n4 : 64 * (ν₀ * #Jb) ≤ K₀ ^ w)
    (n5 : 32 * (ν₀ * (w * K₀ ^ w * (#G + w * K₀ + 1) ^ (w - 1) * #H)) ≤ D * D)
    (n6 : 32 * (ν₀ * (w * K₀ ^ w * (#G + w * K₀ + 1) ^ (w - 1) * #Tt)) ≤ D * D) :
    ∃ V Bad : Finset ℕ, (∀ z ∈ V, z ∈ Js ∪ Jb) ∧ #V ≤ w * K₀ ∧
      B2 (oldU Q Old V : Set ℕ) ∧ Bsh (oldU Q Old V : Set ℕ) (Pc : Set (ℕ × ℕ)) ∧
      FF w H Tt (G ∪ V) ∧ Bad ⊆ U ∧ ν₀ * #Bad ≤ #U ∧
      ∀ u ∈ U, u ∉ Bad → IsSum w (V : Set ℕ) u := by
  have hw1 : 1 ≤ w := by omega
  obtain ⟨J, hJ⟩ : ∃ J : Lab w K₀ → Finset ℕ, J = Sum.elim (fun _ => Js) (fun _ => Jb) :=
    ⟨_, rfl⟩
  have hJl : ∀ q, J (Sum.inl q) = Js := fun q => by rw [hJ]; rfl
  have hJr : ∀ a, J (Sum.inr a) = Jb := fun a => by rw [hJ]; rfl
  have hDJ : ∀ l, D ≤ #(J l) := by
    rintro (q | a)
    · rw [hJl]; exact hJs
    · rw [hJr]; exact hJb
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Finset (Lab w K₀ → ℕ), Ω = Fintype.piFinset J := ⟨_, rfl⟩
  have hΩ0 : 0 < #Ω := by
    rw [hΩ, Fintype.card_piFinset]
    exact prod_pos fun l _ => lt_of_lt_of_le hD0 (hDJ l)
  -- the bad events
  obtain ⟨Pm, hPm⟩ : ∃ Pm : ℕ → (Lab w K₀ → ℕ) → Prop, ∀ u z, Pm u z ↔
      (4 * bcoll (fun q => z (Sum.inl q)) < K₀ ^ (w - 1) ∧
        16 * bcong Q' (fun q => z (Sum.inl q)) < (K₀ ^ (w - 1)) ^ 2) ∧
        ∀ a, z (Sum.inr a) ∉ bcand Jb u fun q => z (Sum.inl q) := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨Ph, hPh⟩ : ∃ Ph : ℕ → (Lab w K₀ → ℕ) → Prop, ∀ u z, Ph u z ↔
      ∃ c : ((Fin (w - 1) → Fin K₀) × Fin K₀) × Option (Fin (w - 1)) ×
          (Fin (w - 1) → Option (G ⊕ Lab w K₀)) × H,
        True ∧ ∑ o, z (rsLab c.1.1 c.1.2 o) = u ∧
          z (rsLab c.1.1 c.1.2 c.2.1) + ∑ i, atomVal z (c.2.2.1 i) = (c.2.2.2 : ℕ) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨Pt, hPt⟩ : ∃ Pt : ℕ → (Lab w K₀ → ℕ) → Prop, ∀ u z, Pt u z ↔
      ∃ c : ((Fin (w - 1) → Fin K₀) × Fin K₀) × Option (Fin (w - 1)) ×
          (Fin (w - 1) → Option (G ⊕ Lab w K₀)) × Tt,
        (∃ i, c.2.2.1 i = none) ∧ ∑ o, z (rsLab c.1.1 c.1.2 o) = u ∧
          z (rsLab c.1.1 c.1.2 c.2.1) + ∑ i, atomVal z (c.2.2.1 i) = (c.2.2.2 : ℕ) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨Pd, hPd⟩ : ∃ Pd : ℕ → (Lab w K₀ → ℕ) → Prop, ∀ u z, Pd u z ↔
      ∃ c : PcCode w K₀ Old Pc, ∑ o, z (rsLab c.1.1 c.1.2 o) = u ∧
        PcWit Q Old Pc z (rsLab c.1.1 c.1.2 c.2.1) c.2.2 :=
    ⟨_, fun _ _ => Iff.rfl⟩
  classical
  obtain ⟨P4, hP4⟩ : ∃ P4 : (Lab w K₀ → ℕ) → Prop, ∀ z, P4 z ↔
      #U < ν₀ * #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z ∨ Pd u z) :=
    ⟨_, fun _ => Iff.rfl⟩
  -- event 2
  have b2 : 8 * #(Ω.filter fun z => K₀ ^ (w - 1) ≤ 4 * bcoll fun q => z (Sum.inl q)) ≤ #Ω := by
    have h1 := bel_markov Ω (fun z => 4 * bcoll fun q => z (Sum.inl q)) (K₀ ^ (w - 1))
    rw [← mul_sum] at h1
    have h2 := phase_sum_coll J hDJ
    rw [← hΩ] at h2
    refine bel_scale (D := K₀ ^ (w - 1) * D) (N := 4 * (K₀ ^ (w - 1)) ^ 2) (by positivity) ?_ ?_
    · calc _ = #(Ω.filter fun z => K₀ ^ (w - 1) ≤ 4 * bcoll fun q => z (Sum.inl q)) *
            K₀ ^ (w - 1) * D := by ring
        _ ≤ 4 * (∑ z ∈ Ω, bcoll fun q => z (Sum.inl q)) * D := Nat.mul_le_mul_right D h1
        _ = 4 * ((∑ z ∈ Ω, bcoll fun q => z (Sum.inl q)) * D) := by ring
        _ ≤ 4 * ((K₀ ^ (w - 1)) ^ 2 * #Ω) := Nat.mul_le_mul_left 4 h2
        _ = 4 * (K₀ ^ (w - 1)) ^ 2 * #Ω := by ring
    · calc 8 * (4 * (K₀ ^ (w - 1)) ^ 2) = K₀ ^ (w - 1) * (32 * K₀ ^ (w - 1)) := by ring
        _ ≤ K₀ ^ (w - 1) * D := Nat.mul_le_mul_left _ n2
  -- event 3
  have b3 :
      8 * #(Ω.filter fun z => (K₀ ^ (w - 1)) ^ 2 ≤ 16 * bcong Q' fun q => z (Sum.inl q)) ≤
        #Ω := by
    have h1 := bel_markov Ω (fun z => 16 * bcong Q' fun q => z (Sum.inl q)) ((K₀ ^ (w - 1)) ^ 2)
    rw [← mul_sum] at h1
    have h2 := phase_sum_cong (q' := Q') (c := c) J hDJ (fun q t₀ => by rw [hJl]; exact hcls t₀)
    rw [← hΩ] at h2
    refine bel_scale (D := (K₀ ^ (w - 1)) ^ 2 * D)
      (N := 16 * (K₀ ^ (w - 1) * D + (K₀ ^ (w - 1)) ^ 2 * c)) (by positivity) ?_ ?_
    · calc _ = #(Ω.filter fun z =>
            (K₀ ^ (w - 1)) ^ 2 ≤ 16 * bcong Q' fun q => z (Sum.inl q)) *
            (K₀ ^ (w - 1)) ^ 2 * D := by ring
        _ ≤ 16 * (∑ z ∈ Ω, bcong Q' fun q => z (Sum.inl q)) * D := Nat.mul_le_mul_right D h1
        _ = 16 * ((∑ z ∈ Ω, bcong Q' fun q => z (Sum.inl q)) * D) := by ring
        _ ≤ 16 * ((K₀ ^ (w - 1) * D + (K₀ ^ (w - 1)) ^ 2 * c) * #Ω) :=
            Nat.mul_le_mul_left 16 h2
        _ = 16 * (K₀ ^ (w - 1) * D + (K₀ ^ (w - 1)) ^ 2 * c) * #Ω := by ring
    · calc 8 * (16 * (K₀ ^ (w - 1) * D + (K₀ ^ (w - 1)) ^ 2 * c))
          = 128 * (K₀ ^ (w - 1) * D + (K₀ ^ (w - 1)) ^ 2 * c) := by ring
        _ ≤ (K₀ ^ (w - 1)) ^ 2 * D := n3
  -- one target
  have bu : ∀ u ∈ U, 8 * ν₀ * #(Ω.filter fun z => Pm u z ∨ Ph u z ∨ Pt u z ∨ Pd u z) ≤ #Ω := by
    intro u hu
    have hm : 32 * ν₀ * #(Ω.filter (Pm u)) ≤ #Ω := by
      have h := phase_miss_total (M := K₀ ^ (w - 1)) (fun _ => Js) Jb (bcand Jb u)
        (fun y => filter_subset _ _)
        (fun y => 4 * bcoll y < K₀ ^ (w - 1) ∧ 16 * bcong Q' y < (K₀ ^ (w - 1)) ^ 2)
        (fun y hy hg => by
          have hy' := Fintype.mem_piFinset.mp hy
          exact phase_cand_card y Jb u (hcand1 u hu y hy') (hcand2 u hu y hy') hg.1 hg.2)
        (Ω.filter (Pm u)) (fun z hz => by
          obtain ⟨h1, h2⟩ := mem_filter.mp hz
          refine ⟨?_, (hPm u z).mp h2⟩
          rw [hΩ, hJ] at h1
          exact h1)
      rw [← hJ, ← hΩ] at h
      have hKw : K₀ * K₀ ^ (w - 1) = K₀ ^ w := by
        conv_rhs => rw [← Nat.sub_add_cancel hw1, pow_succ']
      refine bel_scale (D := K₀ * K₀ ^ (w - 1)) (N := 2 * #Jb) (by positivity) h ?_
      calc 32 * ν₀ * (2 * #Jb) = 64 * (ν₀ * #Jb) := by ring
        _ ≤ K₀ ^ w := n4
        _ = K₀ * K₀ ^ (w - 1) := hKw.symm
    have hh : 32 * ν₀ * #(Ω.filter (Ph u)) ≤ #Ω := by
      have h := phase_rs_card hw1 J hDJ G H u (fun _ => True) (fun _ _ _ => hUH u hu)
        (Ω.filter (Ph u)) (fun z hz => by
          obtain ⟨h1, h2⟩ := mem_filter.mp hz
          exact ⟨hΩ ▸ h1, (hPh u z).mp h2⟩)
      rw [← hΩ] at h
      refine bel_scale (by positivity) h ?_
      rw [Nat.mul_assoc]
      exact n5
    have ht : 32 * ν₀ * #(Ω.filter (Pt u)) ≤ #Ω := by
      have h := phase_rs_card hw1 J hDJ G Tt u (fun c' => ∃ i, c' i = none)
        (fun c' hc' hall => by
          obtain ⟨i, hi⟩ := hc'
          obtain ⟨l, hl⟩ := hall i
          rw [hi] at hl
          exact absurd hl (by simp))
        (Ω.filter (Pt u)) (fun z hz => by
          obtain ⟨h1, h2⟩ := mem_filter.mp hz
          exact ⟨hΩ ▸ h1, (hPt u z).mp h2⟩)
      rw [← hΩ] at h
      refine bel_scale (by positivity) h ?_
      rw [Nat.mul_assoc]
      exact n6
    have hd : 32 * ν₀ * #(Ω.filter (Pd u)) ≤ #Ω := by
      have h := bel_union_bound Ω (Ω.filter (Pd u))
        (fun (c : PcCode w K₀ Old Pc) z => ∑ o, z (rsLab c.1.1 c.1.2 o) = u ∧
          PcWit Q Old Pc z (rsLab c.1.1 c.1.2 c.2.1) c.2.2)
        (fun z hz => ⟨(mem_filter.mp hz).1, (hPd u z).mp (mem_filter.mp hz).2⟩) #Ω (D * D)
        (fun ⟨⟨ρ, a⟩, o0, wit⟩ S hS => by
          rw [hΩ]
          exact phase_pc_code hw hQ J hDJ Old Pc u ρ a o0 wit S fun z hz =>
            ⟨hΩ ▸ (hS z hz).1, (hS z hz).2.1, (hS z hz).2.2⟩)
      rw [card_pcCode hw1] at h
      refine bel_scale (by positivity) h ?_
      rw [Nat.mul_assoc]
      exact n1
    refine bel_nat4 hm hh ht hd ?_
    have hsub : Ω.filter (fun z => Pm u z ∨ Ph u z ∨ Pt u z ∨ Pd u z) ⊆
        Ω.filter (Pm u) ∪ (Ω.filter (Ph u) ∪ (Ω.filter (Pt u) ∪ Ω.filter (Pd u))) := by
      intro z hz
      obtain ⟨h1, h2⟩ := mem_filter.mp hz
      rcases h2 with h2 | h2 | h2 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨h1, h2⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h1, h2⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h1, h2⟩)))
      · exact mem_union_right _ (mem_union_right _ (mem_union_right _
          (mem_filter.mpr ⟨h1, h2⟩)))
    have c0 := card_le_card hsub
    have c1 := card_union_le (Ω.filter (Pm u))
      (Ω.filter (Ph u) ∪ (Ω.filter (Pt u) ∪ Ω.filter (Pd u)))
    have c2 := card_union_le (Ω.filter (Ph u)) (Ω.filter (Pt u) ∪ Ω.filter (Pd u))
    have c3 := card_union_le (Ω.filter (Pt u)) (Ω.filter (Pd u))
    omega
  -- event 4
  have b4 : 8 * #(Ω.filter P4) ≤ #Ω := by
    rcases U.eq_empty_or_nonempty with h0 | hne
    · have : Ω.filter P4 = ∅ := by
        rw [filter_eq_empty_iff]
        intro z _ hz
        rw [hP4, h0] at hz
        simp at hz
      rw [this]
      simp
    · have hU0 : 0 < #U := card_pos.mpr hne
      have h1 := bel_markov Ω
        (fun z => ν₀ * #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z ∨ Pd u z)) #U
      have h2 : #(Ω.filter P4) ≤
          #(Ω.filter fun z =>
            #U ≤ ν₀ * #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z ∨ Pd u z)) := by
        refine card_le_card fun z hz => ?_
        obtain ⟨h3, h4⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨h3, ((hP4 z).mp h4).le⟩
      have hs : ∑ z ∈ Ω, #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z ∨ Pd u z) =
          ∑ u ∈ U, #(Ω.filter fun z => Pm u z ∨ Ph u z ∨ Pt u z ∨ Pd u z) := by
        simp only [card_filter]
        exact sum_comm
      refine Nat.le_of_mul_le_mul_right ?_ hU0
      calc 8 * #(Ω.filter P4) * #U = 8 * (#(Ω.filter P4) * #U) := by ring
        _ ≤ 8 * ∑ z ∈ Ω, ν₀ * #(U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z ∨ Pd u z) :=
            Nat.mul_le_mul_left 8 ((Nat.mul_le_mul_right _ h2).trans h1)
        _ = ∑ u ∈ U, 8 * ν₀ * #(Ω.filter fun z => Pm u z ∨ Ph u z ∨ Pt u z ∨ Pd u z) := by
            rw [← mul_sum, hs, ← mul_sum]
            ring
        _ ≤ ∑ _u ∈ U, #Ω := sum_le_sum bu
        _ = #Ω * #U := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  -- choose a good labelling
  obtain ⟨z, hzΩ, hz2, hz3, hz4⟩ : ∃ z, z ∈ Ω ∧
      ¬ K₀ ^ (w - 1) ≤ 4 * bcoll (fun q => z (Sum.inl q)) ∧
      ¬ (K₀ ^ (w - 1)) ^ 2 ≤ 16 * bcong Q' (fun q => z (Sum.inl q)) ∧ ¬ P4 z := by
    by_contra hcon
    have hsub : Ω ⊆
        (Ω.filter fun z => K₀ ^ (w - 1) ≤ 4 * bcoll fun q => z (Sum.inl q)) ∪
          ((Ω.filter fun z =>
            (K₀ ^ (w - 1)) ^ 2 ≤ 16 * bcong Q' fun q => z (Sum.inl q)) ∪ Ω.filter P4) := by
      intro z hz
      by_contra hz'
      rw [mem_union, mem_union, not_or, not_or] at hz'
      obtain ⟨q2, q3, q4⟩ := hz'
      exact hcon ⟨z, hz, fun h => q2 (mem_filter.mpr ⟨hz, h⟩), fun h => q3 (mem_filter.mpr ⟨hz, h⟩),
        fun h => q4 (mem_filter.mpr ⟨hz, h⟩)⟩
    have c0 := card_le_card hsub
    have c2 := card_union_le (Ω.filter fun z => K₀ ^ (w - 1) ≤ 4 * bcoll fun q => z (Sum.inl q))
      ((Ω.filter fun z =>
        (K₀ ^ (w - 1)) ^ 2 ≤ 16 * bcong Q' fun q => z (Sum.inl q)) ∪ Ω.filter P4)
    have c3 := card_union_le
      (Ω.filter fun z => (K₀ ^ (w - 1)) ^ 2 ≤ 16 * bcong Q' fun q => z (Sum.inl q))
      (Ω.filter P4)
    omega
  have hzJ : ∀ l, z l ∈ J l := fun l => by
    rw [hΩ] at hzΩ
    exact Fintype.mem_piFinset.mp hzΩ l
  -- the defect filter of `Old ∪ Q·Z` (Lemma `lem:filter`), then the forbidden-sum filter
  set Y : Set ℕ := Set.range fun l => Q * z l with hY
  obtain ⟨Clean, hClean⟩ : ∃ Clean : ℕ → Prop, ∀ y, Clean y ↔ y ∉ Old ∧
      (∀ s t : Multiset ℕ, (∀ x ∈ s, x ∈ (Old : Set ℕ) ∪ Y ∧ x ≠ 0) →
        (∀ x ∈ t, x ∈ (Old : Set ℕ) ∪ Y ∧ x ≠ 0) →
        s.card ≤ 2 → t.card ≤ 2 → s.sum = t.sum → s.count y = t.count y) ∧
      (∀ ⦃c c' : ℕ⦄, (c, c') ∈ (Pc : Set (ℕ × ℕ)) → ∀ c₁ ∈ (Old : Set ℕ) ∪ Y,
        ∀ c₂ ∈ (Old : Set ℕ) ∪ Y, ∀ c₃ ∈ (Old : Set ℕ) ∪ Y, ∀ c₄ ∈ (Old : Set ℕ) ∪ Y,
          c₁ + c₂ + c' = c₃ + c₄ + c →
            ({c₁, c₂, c'} : Multiset ℕ).count y = ({c₃, c₄, c} : Multiset ℕ).count y) :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = (univ.image z).filter fun v =>
      Clean (Q * v) ∧
      ¬ (v ∉ G ∧ ∃ s : Multiset ℕ, v ∈ s ∧ (∀ x ∈ s, x ∈ G ∨ ∃ l, z l = x) ∧
        ((s ≠ 0 ∧ s.card < w ∧ s.sum ∈ Tt) ∨ (s.card = w ∧ s.sum ∈ H))) := ⟨_, rfl⟩
  have hVmem : ∀ v, v ∈ V ↔ (∃ l, z l = v) ∧ Clean (Q * v) ∧
      ¬ (v ∉ G ∧ ∃ s : Multiset ℕ, v ∈ s ∧ (∀ x ∈ s, x ∈ G ∨ ∃ l, z l = x) ∧
        ((s ≠ 0 ∧ s.card < w ∧ s.sum ∈ Tt) ∨ (s.card = w ∧ s.sum ∈ H))) := fun v => by
    rw [hV, mem_filter, mem_image]
    simp only [mem_univ, true_and]
  have hfilter : B2 (oldU Q Old V : Set ℕ) ∧ Bsh (oldU Q Old V : Set ℕ) (Pc : Set (ℕ × ℕ)) := by
    refine defect_filter (Y := Y) hOld hBsh
      (fun p hp => ⟨(hPc p (mem_coe.mp hp)).2.2.1, (hPc p (mem_coe.mp hp)).2.2.2⟩) ?_
    intro x hx
    have hx' : x ∈ Old ∪ V.image (Q * ·) := mem_coe.mp hx
    rcases mem_union.mp hx' with h | h
    · exact Or.inl (mem_coe.mpr h)
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp h
      obtain ⟨⟨l, hl⟩, hcl, -⟩ := (hVmem v).mp hv
      obtain ⟨h1, h2, h3⟩ := (hClean _).mp hcl
      exact Or.inr ⟨⟨l, by simp [hl]⟩, h1, h2, h3⟩
  refine ⟨V, U.filter fun u => Pm u z ∨ Ph u z ∨ Pt u z ∨ Pd u z, ?_, ?_, hfilter.1,
      hfilter.2, ?_, filter_subset _ _, ?_, ?_⟩
  · intro v hv
    obtain ⟨⟨l, hl⟩, -⟩ := (hVmem v).mp hv
    rcases l with q | a
    · have h := hzJ (Sum.inl q)
      rw [hJl, hl] at h
      exact mem_union_left _ h
    · have h := hzJ (Sum.inr a)
      rw [hJr, hl] at h
      exact mem_union_right _ h
  · rw [hV]
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    rw [card_univ, bel_card_lab hw1]
  · intro s hsG
    by_cases hall : ∀ x ∈ s, x ∈ G
    · exact hG s hall
    · obtain ⟨v, hvs, hvG⟩ : ∃ v, v ∈ s ∧ v ∉ G := by
        by_contra hc
        exact hall fun x hx => by
          by_contra hx'
          exact hc ⟨x, hx, hx'⟩
      have hvV : v ∈ V := (mem_union.mp (hsG v hvs)).resolve_left hvG
      have hns := ((hVmem v).mp hvV).2.2
      have hsv : ∀ x ∈ s, x ∈ G ∨ ∃ l, z l = x := fun x hx =>
        (mem_union.mp (hsG x hx)).imp id fun h => ((hVmem x).mp h).1
      exact ⟨fun hs0 hc hmem => hns ⟨hvG, s, hvs, hsv, Or.inl ⟨hs0, hc, hmem⟩⟩,
        fun hc hmem => hns ⟨hvG, s, hvs, hsv, Or.inr ⟨hc, hmem⟩⟩⟩
  · exact not_lt.mp fun h => hz4 ((hP4 z).mpr h)
  · intro u hu huB
    have hnb : ¬ (Pm u z ∨ Ph u z ∨ Pt u z ∨ Pd u z) := fun h => huB (mem_filter.mpr ⟨hu, h⟩)
    rw [not_or, not_or, not_or] at hnb
    obtain ⟨hnm, hnh, hnt, hnd⟩ := hnb
    have hcand : ∃ a, z (Sum.inr a) ∈ bcand Jb u fun q => z (Sum.inl q) := by
      by_contra hc
      exact hnm ((hPm u z).mpr ⟨⟨not_le.mp hz2, not_le.mp hz3⟩, fun a ha => hc ⟨a, ha⟩⟩)
    obtain ⟨a, ha⟩ := hcand
    rw [bcand] at ha
    obtain ⟨ρ, hρ⟩ := (mem_filter.mp ha).2
    have hsum : ∑ o, z (rsLab ρ a o) = u := by
      rw [Fintype.sum_option]
      exact hρ
    have hYmem : ∀ x, x ∈ (Old : Set ℕ) ∪ Y → x ∈ Old ∨ ∃ l, Q * z l = x := fun x hx =>
      hx.imp (fun h => mem_coe.mp h) id
    have hclean : ∀ o, Clean (Q * z (rsLab ρ a o)) := by
      intro o0
      set o := rsLab ρ a o0 with ho
      have hnw : ∀ wit, ¬ PcWit Q Old Pc z o wit := fun wit hw' =>
        hnd ((hPd u z).mpr ⟨((ρ, a), o0, wit), hsum, hw'⟩)
      have hO : Q * z o ∉ Old := fun h => hnw (Sum.inl ⟨_, h⟩) rfl
      refine (hClean _).mpr ⟨hO, ?_, ?_⟩
      · intro s t hs ht hs2 ht2 hst
        by_contra hne
        obtain ⟨p, hp1, hp2⟩ := pc_lift Old z o hO s (fun x hx => hYmem x (hs x hx).1) hs2
        obtain ⟨p', hp1', hp2'⟩ := pc_lift Old z o hO t (fun x hx => hYmem x (ht x hx).1) ht2
        obtain ⟨wit, hwit⟩ := pc_encode Old Pc z o p p' none (by rw [hp2, hp2']; exact hne)
          (by rw [← Nat.cast_sum, ← Nat.cast_sum, hp1, hp1', hst, sub_self]; rfl)
        exact hnw wit hwit
      · intro c c' hcc' c₁ hc₁ c₂ hc₂ c₃ hc₃ c₄ hc₄ hsum'
        by_contra hne
        have hcc'' : (c, c') ∈ Pc := mem_coe.mp hcc'
        obtain ⟨-, -, hcO, hc'O⟩ := hPc _ hcc''
        have hco : c ≠ Q * z o := fun h => hO (h ▸ hcO)
        have hc'o : c' ≠ Q * z o := fun h => hO (h ▸ hc'O)
        have e1 : ({c₁, c₂, c'} : Multiset ℕ).count (Q * z o) =
            ({c₁, c₂} : Multiset ℕ).count (Q * z o) := by
          simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
            Ne.symm hc'o]
        have e2 : ({c₃, c₄, c} : Multiset ℕ).count (Q * z o) =
            ({c₃, c₄} : Multiset ℕ).count (Q * z o) := by
          simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
            Ne.symm hco]
        rw [e1, e2] at hne
        obtain ⟨p, hp1, hp2⟩ := pc_lift Old z o hO {c₃, c₄}
          (fun x hx => by
            rcases Multiset.mem_cons.mp hx with h | h
            · exact h ▸ hYmem _ hc₃
            · exact (Multiset.mem_singleton.mp h) ▸ hYmem _ hc₄) (by simp)
        obtain ⟨p', hp1', hp2'⟩ := pc_lift Old z o hO {c₁, c₂}
          (fun x hx => by
            rcases Multiset.mem_cons.mp hx with h | h
            · exact h ▸ hYmem _ hc₁
            · exact (Multiset.mem_singleton.mp h) ▸ hYmem _ hc₂) (by simp)
        obtain ⟨wit, hwit⟩ := pc_encode Old Pc z o p p' (some ⟨(c, c'), hcc''⟩)
          (by rw [hp2, hp2']; exact fun h => hne h.symm)
          (by
            rw [← Nat.cast_sum, ← Nat.cast_sum, hp1, hp1']
            simp only [pcShift, Multiset.insert_eq_cons, Multiset.sum_cons,
              Multiset.sum_singleton]
            push_cast
            omega)
        exact hnw wit hwit
    have hgood : ∀ o, z (rsLab ρ a o) ∈ V := by
      intro o
      rw [hVmem]
      refine ⟨⟨_, rfl⟩, hclean o, ?_⟩
      rintro ⟨-, s, hvs, hsv, hviol⟩
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hvs
      have ht : ∀ x ∈ t, x ∈ G ∨ ∃ l, z l = x := fun x hx => hsv x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.card_cons, Multiset.sum_cons] at hviol
      rcases hviol with ⟨_, hc, hm⟩ | ⟨hc, hm⟩
      · obtain ⟨c', e1, e2⟩ := phase_lift G z t ht (by omega)
        refine hnt ((hPt u z).mpr ⟨((ρ, a), o, c', ⟨_, hm⟩), e2 (by omega), hsum, ?_⟩)
        show z (rsLab ρ a o) + ∑ i, atomVal z (c' i) = z (rsLab ρ a o) + t.sum
        rw [e1]
      · obtain ⟨c', e1, -⟩ := phase_lift G z t ht (by omega)
        refine hnh ((hPh u z).mpr ⟨((ρ, a), o, c', ⟨_, hm⟩), trivial, hsum, ?_⟩)
        show z (rsLab ρ a o) + ∑ i, atomVal z (c' i) = z (rsLab ρ a o) + t.sum
        rw [e1]
    refine ⟨fun i => z (rsLab ρ a (finSuccEquiv (w - 1) (Fin.cast (by omega) i))),
      fun i => mem_coe.mpr (hgood _), ?_⟩
    rw [← hsum]
    have e1 := Equiv.sum_comp (Fin.castOrderIso (by omega : w = (w - 1) + 1)).toEquiv
      fun j => z (rsLab ρ a (finSuccEquiv (w - 1) j))
    have e2 := Equiv.sum_comp (finSuccEquiv (w - 1)) fun o => z (rsLab ρ a o)
    exact e1.trans e2

private lemma modEq_dvd_sub {Q Q' x y : ℕ} (hcop : Nat.Coprime Q Q')
    (h : Q * x ≡ Q * y [MOD Q']) : (Q' : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
  have h1 : x ≡ y [MOD Q'] := Nat.ModEq.cancel_left_of_coprime hcop.symm h
  exact Nat.modEq_iff_dvd.mp h1.symm

/-- Proposition `prop:phase` (one phase) at `w = 4`. -/
theorem prop_phase {w Q Q' b' i σ : ℕ} (hw : w = 4)
    (hQ : 1 ≤ Q) (hcop : Nat.Coprime Q Q') (hQ' : 1024 ≤ Q')
    (hC : C1 w * (σ + 1) ≤ nu i)
    (H Tt Old G U : Finset ℕ) (Pc : Finset (ℕ × ℕ))
    (_hOld0 : 0 ∈ Old) (hOldB2 : B2 (Old : Set ℕ))
    (hPc : ∀ p ∈ Pc, 0 < p.1 ∧ p.1 < p.2 ∧ p.1 ∈ Old ∧ p.2 ∈ Old)
    (hOldBsh : Bsh (Old : Set ℕ) (Pc : Set (ℕ × ℕ)))
    (hH : #H ≤ σ) (hTt : #Tt ≤ σ) (hPc_card : #Pc ≤ σ)
    (hOld_card : #Old ≤ (nu i) ^ 11)
    (_hGO : ∀ g ∈ G, Q * g ∈ Old) (hG_card : #G ≤ 2 * A1 w * K i)
    (hFF : FF w H Tt G)
    (hU : ∀ u ∈ U, lo w i ≤ u ∧ u ≤ hi w i ∧ u ∉ H) :
    ∃ V Bad : Finset ℕ,
      (∀ z ∈ V, Allowed Q Q' b' z ∧ lo w i < M_Q w * z ∧ M_Q w * z ≤ M_Q w * hi w i) ∧
      #V ≤ w * K i ∧
      B2 (oldU Q Old V : Set ℕ) ∧
      Bsh (oldU Q Old V : Set ℕ) (Pc : Set (ℕ × ℕ)) ∧
      FF w H Tt (G ∪ V) ∧
      Bad ⊆ U ∧
      nu i * #Bad ≤ #U ∧
      ∀ u ∈ U, u ∉ Bad → IsSum w (V : Set ℕ) u := by
  classical
  have hi_ge : i0 w ≤ i := i0_le_of_C1_mul hC
  have hi_pos : 1 ≤ i := by unfold i0 at hi_ge; omega
  set E := E_param w i
  have hDE_mul : D_E w * E = lo w i := D_E_mul_E_param hw hi_pos
  have hE512 : 512 < E := E_param_gt_512 hw hi_ge
  have hDE_2MQ : D_E w = 2 * M_Q w := D_E_eq_two_mul_M_Q (by omega : 1 ≤ w)
  have h8w_DE : 8 * w ≤ D_E w := eight_w_le_D_E
  have hlo_8wE : 8 * w * E ≤ lo w i := by
    rw [← hDE_mul]
    exact Nat.mul_le_mul_right E h8w_DE
  let Js : Finset ℕ := (Ioc (2 * E) (4 * E)).filter (Allowed Q Q' b')
  let Jb : Finset ℕ := (Ioc (4 * w * E) (hi w i)).filter (Allowed Q Q' b')
  have hJs_dens : E ≤ #Js := by
    have h := allowed_density_nat (a := 2 * E) (b := 4 * E) (by omega) hcop hQ' (b' := b')
    change 4 * E - 2 * E ≤ 2 * #Js at h
    omega
  have hJb_dens : E ≤ #Jb := by
    have h := allowed_density_nat (a := 4 * w * E) (b := hi w i)
      (four_le_hi_sub_4wE hw hi_ge) hcop hQ' (b' := b')
    have h2E : 2 * E ≤ hi w i - 4 * w * E := two_mul_E_le_hi_sub_4wE hw hi_ge
    change hi w i - 4 * w * E ≤ 2 * #Jb at h
    omega
  have hJb_card : #Jb ≤ hi w i := by
    have hsub : Jb ⊆ Ioc (4 * w * E) (hi w i) := filter_subset _ _
    have h1 := card_le_card hsub
    rw [Nat.card_Ioc] at h1
    omega
  have hJs_le : ∀ z ∈ Js, z ≤ 4 * E := fun z hz => (mem_Ioc.mp (mem_filter.mp hz).1).2
  have hys : ∀ (y : Fin (w - 1) × Fin (K i) → ℕ), (∀ q, y q ∈ Js) →
      ∀ ρ, ysum y ρ ≤ 4 * (w - 1) * E := by
    intro y hy ρ
    have h1 : ysum y ρ ≤ ∑ _r : Fin (w - 1), 4 * E :=
      sum_le_sum fun r _ => hJs_le _ (hy (r, ρ r))
    refine h1.trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hUE : ∀ u ∈ U, 8 * w * E ≤ u ∧ u ≤ hi w i := fun u hu =>
    ⟨hlo_8wE.trans (hU u hu).1, (hU u hu).2.1⟩
  have hn1 : 32 * (nu i * (w * K i ^ w * (#Old + 4 * (#Old + w * K i + 1) ^ 3 * (1 + #Pc)))) ≤
      E * E := ineq_Nc hw hC hOld_card hPc_card
  have hn2 : 32 * (K i) ^ (w - 1) ≤ E := ineq_N2 hw hi_ge
  have hn3 : 128 * ((K i) ^ (w - 1) * E + ((K i) ^ (w - 1)) ^ 2 * (2 * E / 1024 + 1)) ≤
      ((K i) ^ (w - 1)) ^ 2 * E := ineq_N3 hw hi_ge le_rfl
  have hn4 : 64 * (nu i * #Jb) ≤ (K i) ^ w :=
    (Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left (nu i) hJb_card)).trans
      (by simpa [Nat.mul_assoc] using ineq_N4 hw hi_ge)
  have hn56_H : 32 * (nu i * (w * (K i) ^ w * (#G + w * K i + 1) ^ (w - 1) * #H)) ≤ E * E :=
    calc 32 * (nu i * (w * (K i) ^ w * (#G + w * K i + 1) ^ (w - 1) * #H))
        ≤ 32 * (nu i * (w * (K i) ^ w * (#G + w * K i + 1) ^ (w - 1) * σ)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hH))
      _ = 32 * nu i * w * (K i) ^ w * (#G + w * K i + 1) ^ (w - 1) * σ := by ring
      _ ≤ E ^ 2 := ineq_N56 hw hC hG_card
      _ = E * E := sq E
  have hn56_T : 32 * (nu i * (w * (K i) ^ w * (#G + w * K i + 1) ^ (w - 1) * #Tt)) ≤ E * E :=
    calc 32 * (nu i * (w * (K i) ^ w * (#G + w * K i + 1) ^ (w - 1) * #Tt))
        ≤ 32 * (nu i * (w * (K i) ^ w * (#G + w * K i + 1) ^ (w - 1) * σ)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hTt))
      _ = 32 * nu i * w * (K i) ^ w * (#G + w * K i + 1) ^ (w - 1) * σ := by ring
      _ ≤ E ^ 2 := ineq_N56 hw hC hG_card
      _ = E * E := sq E
  have hmain := phase_abstract (w := w) (K₀ := K i) (D := E) (ν₀ := nu i)
    (c := 2 * E / 1024 + 1) (Q := Q) (Q' := Q') (by omega) Js Jb U G H Tt Old Pc
    (K_pos i) (by omega) hQ hJs_dens hJb_dens hOldB2 hPc hOldBsh
    (fun t₀ => by
      have hsub : (Js.filter fun t : ℕ => (Q' : ℤ) ∣ (t : ℤ) - (t₀ : ℤ)) ⊆
          (Ioc (2 * E) (4 * E)).filter fun t : ℕ => t ≡ t₀ [MOD Q'] := by
        intro t ht
        obtain ⟨htJ, htd⟩ := mem_filter.mp ht
        refine mem_filter.mpr ⟨(mem_filter.mp htJ).1, ?_⟩
        exact (Nat.modEq_iff_dvd.mpr htd).symm
      refine (card_le_card hsub).trans ?_
      have hcls' := allowed_class_card_nat (2 * E) (4 * E) Q' (by omega) t₀
      have hdiv : (4 * E - 2 * E) / Q' ≤ 2 * E / 1024 := by
        rw [show 4 * E - 2 * E = 2 * E by omega]
        exact Nat.div_le_div_left hQ' (by norm_num)
      omega)
    (fun u hu y hy ρ => by
      have h1 := hys y hy ρ
      have h2 := (hUE u hu).1
      have hwE : 4 * (w - 1) * E ≤ 8 * w * E := Nat.mul_le_mul_right E (by omega)
      omega)
    (fun u hu y hy ρ ρ' h1 h2 => by
      have k1 := hys y hy ρ
      have k2 := hys y hy ρ'
      obtain ⟨k3, k4⟩ := hUE u hu
      have hw4 : 4 * (w - 1) * E + 4 * w * E + 4 * E = 8 * w * E := by
        have hsub : 4 * (w - 1) + 4 * w + 4 = 8 * w := by omega
        calc 4 * (w - 1) * E + 4 * w * E + 4 * E = (4 * (w - 1) + 4 * w + 4) * E := by ring
          _ = 8 * w * E := by rw [hsub]
      have key : ∀ s, s ≤ 4 * (w - 1) * E → u - s ∉ Jb → Q * (u - s) ≡ b' [MOD Q'] :=
        fun s hs hn => by
          by_contra hne
          exact hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hne⟩)
      have h3 := modEq_dvd_sub hcop ((key _ k2 h2).trans (key _ k1 h1).symm)
      have e : ((u - ysum y ρ' : ℕ) : ℤ) - ((u - ysum y ρ : ℕ) : ℤ) =
          (ysum y ρ : ℤ) - (ysum y ρ' : ℤ) := by omega
      rwa [e] at h3)
    (fun u hu => (hU u hu).2.2) hFF
    hn1 hn2 hn3 hn4 hn56_H hn56_T
  obtain ⟨V, Bad, hV1, hV2, hV3, hV4, hV5, hB1, hB2, hB3⟩ := hmain
  refine ⟨V, Bad, fun z hz => ?_, hV2, hV3, hV4, hV5, hB1, hB2, hB3⟩
  have hMQ_pos : 0 < M_Q w := M_Q_pos
  have h4E_hi : 4 * E ≤ hi w i := by
    have h1 : 4 * w * E + 2 * E ≤ hi w i := four_w_E_add_two_E_le_hi hw hi_ge
    have h2 : 4 ≤ 4 * w := by omega
    have h3 : 4 * E ≤ 4 * w * E := Nat.mul_le_mul_right E h2
    omega
  rcases mem_union.mp (hV1 z hz) with h | h
  · obtain ⟨h1, h3⟩ := mem_filter.mp h
    obtain ⟨h1a, h1b⟩ := mem_Ioc.mp h1
    refine ⟨h3, ?_, ?_⟩
    · calc lo w i = D_E w * E := hDE_mul.symm
        _ = M_Q w * (2 * E) := by rw [hDE_2MQ]; ring
        _ < M_Q w * z := Nat.mul_lt_mul_of_pos_left h1a hMQ_pos
    · exact Nat.mul_le_mul_left _ (h1b.trans h4E_hi)
  · obtain ⟨h1, h3⟩ := mem_filter.mp h
    obtain ⟨h1a, h1b⟩ := mem_Ioc.mp h1
    refine ⟨h3, ?_, Nat.mul_le_mul_left _ h1b⟩
    have h2E_4wE : 2 * E ≤ 4 * w * E := Nat.mul_le_mul_right E (by omega)
    calc lo w i = D_E w * E := hDE_mul.symm
      _ = M_Q w * (2 * E) := by rw [hDE_2MQ]; ring
      _ ≤ M_Q w * (4 * w * E) := Nat.mul_le_mul_left _ h2E_4wE
      _ < M_Q w * z := Nat.mul_lt_mul_of_pos_left h1a hMQ_pos

end Erdos881Low.Five

end
