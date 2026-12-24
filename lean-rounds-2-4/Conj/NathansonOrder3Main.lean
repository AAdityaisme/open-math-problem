-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Conj.NathansonOrder3Master
import Conj.NathansonOrder3Sparse

/-!
# Nathanson's partition problem at order 3: the characterization

For `χ : ℕ → Fin 3` with three infinite colour classes, `A χ` is an asymptotic basis of order 3
(Fact 0), and it is not minimal if and only if some relation `y ◁ x` (every `y`-position `b`
has `b ≥ 1` and `χ (b - 1) = x`) has a witness (`nathanson_order_three`).

The non-minimal direction is `not_minimal_of_witness` (`NathansonOrder3.lean`). The minimal
direction (`RESULT.md` 3.6) splits on five "lead" conditions `H1`–`H5` of
`NathansonOrder3Master.lean`: under no witness each holds, except in the situations of
Propositions D2 (`a = 1`) and D4 (`a = 2`), handled in `NathansonOrder3Sparse.lean`.
-/

namespace NathansonOrder3

open Finset

/-! ### Fact 0 -/

lemma pow_mem_A (χ : ℕ → Fin 3) (t : ℕ) : 2 ^ t ∈ A χ :=
  ⟨{t}, by simp, by simp, val_singleton t⟩

lemma two_pow_pred {t : ℕ} (ht : 1 ≤ t) : 2 ^ (t - 1) + 2 ^ (t - 1) = 2 ^ t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  simp [pow_succ]; ring

/-- **Fact 0** (Nathanson). `A χ` is an asymptotic basis of order 3. -/
theorem basis_A (χ : ℕ → Fin 3) : IsAsymptoticBasis3 (A χ) := by
  refine ⟨4, fun n hn => ?_⟩
  obtain ⟨S, rfl⟩ := exists_val n
  have P := pow_mem_A χ
  rcases Nat.lt_or_ge S.card 3 with hc | hc
  · interval_cases h : S.card
    · rw [Finset.card_eq_zero.mp h] at hn; simp [val] at hn
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
      rw [val_singleton] at hn ⊢
      have ha : 3 ≤ a := by
        by_contra hlt
        interval_cases a <;> simp at hn
      refine ⟨2 ^ (a - 1), P _, 2 ^ (a - 2), P _, 2 ^ (a - 2), P _, ?_⟩
      obtain ⟨s, rfl⟩ : ∃ s, a = s + 2 := ⟨a - 2, by omega⟩
      simp only [show s + 2 - 1 = s + 1 by omega, show s + 2 - 2 = s by omega, pow_succ]
      ring
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
      rw [val_pair hab]
      rcases Nat.eq_zero_or_pos a with ha | ha
      · have hb : 1 ≤ b := by omega
        refine ⟨2 ^ a, P _, 2 ^ (b - 1), P _, 2 ^ (b - 1), P _, ?_⟩
        rw [add_assoc, two_pow_pred hb]
      · refine ⟨2 ^ (a - 1), P _, 2 ^ (a - 1), P _, 2 ^ b, P _, ?_⟩
        rw [two_pow_pred ha]
  · obtain ⟨g, hsurj, hmono⟩ := three_parts χ S hc
    have hlt : val S < 2 ^ val S := Nat.lt_two_pow_self
    obtain ⟨e₁, e₂, e₃, h₁, h₂, h₃, hs⟩ := rep_of_parts (q := val S) g hsurj hmono (fun k hk => by
      have hmem : val S ∈ S := (Finset.mem_filter.mp (hk ▸ Finset.mem_singleton_self _)).1
      have := Finset.single_le_sum (f := fun i => 2 ^ i) (fun _ _ => Nat.zero_le _) hmem
      simp only [val] at hlt this
      omega)
    exact ⟨e₁, h₁.1, e₂, h₂.1, e₃, h₃.1, hs⟩

/-! ### Combinatorics of the relations (Lemmas R and W) -/

section comb

variable {χ : ℕ → Fin 3}

/-- `Y ◁ X`: every `Y`-position `b` has `b ≥ 1` and `χ (b - 1) = X`. -/
def Rel (χ : ℕ → Fin 3) (y x : Fin 3) : Prop := ∀ b, χ b = y → 1 ≤ b ∧ χ (b - 1) = x

/-- A witness for `y ◁ x`. -/
def Wit (χ : ℕ → Fin 3) (x y : Fin 3) : Prop :=
  ∃ p, χ p = x ∧ (χ (p + 1) = x ∨ (1 ≤ p ∧ χ (p + 1) ≠ y))

/-- No relation has a witness. -/
def NoWit (χ : ℕ → Fin 3) : Prop := ∀ x y, x ≠ y → Rel χ y x → ¬ Wit χ x y

/-- (S1) and (S3) for `X`: under `Y ◁ X` without witness, an `x` is never followed by an `x`, and
an `x` at `p ≥ 1` is followed by a `y`. -/
lemma succ_of_noWit {x y : Fin 3} (hxy : x ≠ y) (hrel : Rel χ y x) (hnw : NoWit χ) {p : ℕ}
    (hp : χ p = x) : χ (p + 1) ≠ x ∧ (1 ≤ p → χ (p + 1) = y) := by
  have h := hnw x y hxy hrel
  refine ⟨fun e => h ⟨p, hp, Or.inl e⟩, fun hp1 => ?_⟩
  by_contra e
  exact h ⟨p, hp, Or.inr ⟨hp1, e⟩⟩

lemma exists_others : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide

/-- **Lemma R** (no fork). `j ◁ i` and `k ◁ i` cannot both hold without a witness. -/
lemma no_fork {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hnw : NoWit χ)
    (hj : Rel χ j i) (hk : Rel χ k i) : False := by
  have cov := fun col => fin3_cover i j k col hij hik hjk
  have h0 : χ 0 = i := by
    rcases cov (χ 0) with e | e | e
    · exact e
    · exact absurd (hj 0 e).1 (by omega)
    · exact absurd (hk 0 e).1 (by omega)
  have h1 : χ 1 ≠ i := (succ_of_noWit hij hj hnw h0).1
  have h2 : χ 2 = i := by
    rcases cov (χ 2) with e | e | e
    · exact e
    · exact absurd (hj 2 e).2 h1
    · exact absurd (hk 2 e).2 h1
  have := (succ_of_noWit hij hj hnw h2).2 (by omega)
  have := (succ_of_noWit hik hk hnw h2).2 (by omega)
  exact hjk (by rw [← ‹χ (2 + 1) = j›, ‹χ (2 + 1) = k›])

variable {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hnw : NoWit χ)
  {F₀ : Finset ℕ} (hne : F₀.Nonempty) (hF₀ : ∀ b ∈ F₀, χ b = i)
include hij hik hjk hnw

/-- `H3` holds: otherwise `j ◁ i` and `k ◁ i`. -/
lemma lead_H3 : ∃ b, χ b ≠ i ∧ Lead χ i b := by
  by_contra hno
  push Not at hno
  have rel : ∀ col, col ≠ i → Rel χ col i := fun col hcol b hb => by
    have := hno b (by rw [hb]; exact hcol)
    simp only [Lead, not_or, not_not] at this
    exact ⟨by omega, this.2⟩
  exact no_fork hij hik hjk hnw (rel j hij.symm) (rel k hik.symm)

include hne hF₀

/-- `H1` holds unless `a = 1`, `χ 1 = k` and `j ◁ i` (the situation of D2). -/
lemma lead_H1 : (∃ b, χ b = j ∧ (Lead χ i b ∨ (b - 1 ∈ F₀ ∧ Lead χ i (b - 1)))) ∨
    (F₀ = {0} ∧ χ 0 = i ∧ χ 1 = k ∧ Rel χ j i) := by
  by_cases hrel : Rel χ j i
  · by_cases hp : ∃ p ∈ F₀, χ (p + 1) = j
    · obtain ⟨p, hp, hpj⟩ := hp
      refine Or.inl ⟨p + 1, hpj, Or.inr ⟨by simpa using hp, ?_⟩⟩
      simp only [Nat.add_sub_cancel, Lead]
      by_contra hc
      push Not at hc
      have := (succ_of_noWit hij hrel hnw hc.2).1
      rw [show p - 1 + 1 = p by omega, hF₀ p hp] at this
      exact this rfl
    · push Not at hp
      have zero : ∀ p ∈ F₀, p = 0 := fun p hpF => by
        by_contra h0
        exact hp p hpF ((succ_of_noWit hij hrel hnw (hF₀ p hpF)).2 (by omega))
      obtain ⟨b₀, hb₀⟩ := hne
      have h0 : (0 : ℕ) ∈ F₀ := zero b₀ hb₀ ▸ hb₀
      refine Or.inr ⟨Finset.eq_singleton_iff_unique_mem.mpr ⟨h0, zero⟩, hF₀ 0 h0, ?_, hrel⟩
      have h1i := (succ_of_noWit hij hrel hnw (hF₀ 0 h0)).1
      have h1j := hp 0 h0
      rcases fin3_cover i j k (χ (0 + 1)) hij hik hjk with e | e | e
      · exact absurd e h1i
      · exact absurd e h1j
      · exact e
  · simp only [Rel, not_forall] at hrel
    obtain ⟨b, hb, hb'⟩ := hrel
    refine Or.inl ⟨b, hb, Or.inl ?_⟩
    simp only [Lead]
    by_contra hc
    push Not at hc
    exact hb' ⟨by omega, hc.2⟩

omit hij in
/-- `H4` holds unless `a = 2`, `χ 0 = j` and `k ◁ j` (the situation of D4). -/
lemma lead_H4 : (∃ b, (χ b = k ∨ b ∈ F₀) ∧ Lead χ j b) ∨
    (F₀ = {1} ∧ χ 0 = j ∧ χ 1 = i ∧ Rel χ k j) := by
  by_cases hrel : Rel χ k j
  · by_cases hL : ∃ b ∈ F₀, Lead χ j b
    · obtain ⟨b, hb, hL⟩ := hL
      exact Or.inl ⟨b, Or.inr hb, hL⟩
    · push Not at hL
      have one : ∀ b ∈ F₀, b = 1 ∧ χ 0 = j := fun b hb => by
        have h := hL b hb
        simp only [Lead, not_or, not_not] at h
        have hs := succ_of_noWit hjk hrel hnw h.2
        rw [show b - 1 + 1 = b by omega, hF₀ b hb] at hs
        by_contra hc
        have hb2 : 2 ≤ b := by
          by_contra hlt
          exact hc ⟨by omega, by rw [show b - 1 = 0 by omega] at h; exact h.2⟩
        exact hik (hs.2 (by omega))
      obtain ⟨b₀, hb₀⟩ := hne
      have h1 : (1 : ℕ) ∈ F₀ := (one b₀ hb₀).1 ▸ hb₀
      exact Or.inr ⟨Finset.eq_singleton_iff_unique_mem.mpr ⟨h1, fun b hb => (one b hb).1⟩,
        (one 1 h1).2, hF₀ 1 h1, hrel⟩
  · simp only [Rel, not_forall] at hrel
    obtain ⟨b, hb, hb'⟩ := hrel
    refine Or.inl ⟨b, Or.inl hb, ?_⟩
    simp only [Lead]
    by_contra hc
    push Not at hc
    exact hb' ⟨by omega, hc.2⟩

end comb

/-! ### The minimal direction -/

section minimal

variable {χ : ℕ → Fin 3} (hinf : ∀ c, {b | χ b = c}.Infinite)
include hinf

/-- Arbitrarily large `r ∈ W_z` with `r - 1 ∉ W_z`. -/
lemma exists_r {z : Fin 3} (K : ℕ) : ∃ r, K < r ∧ χ r = z ∧ χ (r - 1) ≠ z := by
  obtain ⟨w, hwz⟩ : ∃ w : Fin 3, w ≠ z := ⟨z + 1, by revert z; decide⟩
  obtain ⟨t, ht, hKt⟩ := (hinf w).exists_gt K
  have ex : ∃ r, t < r ∧ χ r = z := by
    obtain ⟨r, hr, htr⟩ := (hinf z).exists_gt t
    exact ⟨r, htr, hr⟩
  classical
  refine ⟨Nat.find ex, by have := (Nat.find_spec ex).1; omega, (Nat.find_spec ex).2, ?_⟩
  intro hc
  have h1 := (Nat.find_spec ex).1
  rcases Nat.eq_or_lt_of_le (show t ≤ Nat.find ex - 1 by omega) with e | e
  · rw [← e] at hc; exact hwz (by simpa using ht ▸ hc)
  · exact Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega) ⟨e, hc⟩

omit hinf in
lemma big_pow {K r : ℕ} (h : K < r) : K < 3 + 2 ^ r := by
  have := @Nat.lt_two_pow_self r; omega

/-- For every `a ∈ A χ`, arbitrarily large `n` have all their representations containing `a`. -/
theorem forced (hnw : NoWit χ) {a : ℕ} (ha : a ∈ A χ) (K : ℕ) :
    ∃ n, K < n ∧ ∀ e₁ ∈ A χ, ∀ e₂ ∈ A χ, ∀ e₃ ∈ A χ, e₁ + e₂ + e₃ = n →
      e₁ = a ∨ e₂ = a ∨ e₃ = a := by
  obtain ⟨F₀, i, hne, hF₀, rfl⟩ := mem_A ha
  obtain ⟨j, k, hij, hik, hjk⟩ := exists_others i
  -- D2: `a = 1`
  have caseD2 : ∀ y z : Fin 3, i ≠ y → i ≠ z → y ≠ z → F₀ = {0} → χ 0 = i → χ 1 = z →
      Rel χ y i → ∃ n, K < n ∧ ∀ e₁ ∈ A χ, ∀ e₂ ∈ A χ, ∀ e₃ ∈ A χ, e₁ + e₂ + e₃ = n →
        e₁ = val F₀ ∨ e₂ = val F₀ ∨ e₃ = val F₀ := by
    intro y z hiy hiz hyz hF h0 h1 hrel
    obtain ⟨r, hKr, hr, -⟩ := exists_r hinf (z := z) (K + 2)
    refine ⟨3 + 2 ^ r, big_pow (by omega), fun e₁ h₁ e₂ h₂ e₃ h₃ hs => ?_⟩
    rw [hF, val_singleton]
    exact forced_D2 hiy hiz hyz h0 h1 (fun s hs hsx => (succ_of_noWit hiy hrel hnw hsx).2 hs)
      (by omega) hr h₁ h₂ h₃ hs
  -- D4: `a = 2`
  have caseD4 : ∀ x y : Fin 3, x ≠ y → x ≠ i → y ≠ i → F₀ = {1} → χ 0 = x → χ 1 = i →
      Rel χ y x → ∃ n, K < n ∧ ∀ e₁ ∈ A χ, ∀ e₂ ∈ A χ, ∀ e₃ ∈ A χ, e₁ + e₂ + e₃ = n →
        e₁ = val F₀ ∨ e₂ = val F₀ ∨ e₃ = val F₀ := by
    intro x y hxy hxi hyi hF h0 h1 hrel
    obtain ⟨r, hKr, hr, hr1⟩ := exists_r hinf (z := i) (K + 2)
    refine ⟨3 + 2 ^ r, big_pow (by omega), fun e₁ h₁ e₂ h₂ e₃ h₃ hs => ?_⟩
    rw [hF, val_singleton]
    exact forced_D4 hxy hxi hyi h0 h1 (fun s hs hsx => (succ_of_noWit hxy hrel hnw hsx).2 hs)
      (by omega) hr hr1 h₁ h₂ h₃ hs
  rcases lead_H1 hij hik hjk hnw hne hF₀ with H1 | ⟨hF, h0, h1, hrel⟩
  swap; · exact caseD2 j k hij hik hjk hF h0 h1 hrel
  rcases lead_H1 hik hij hjk.symm hnw hne hF₀ with H2 | ⟨hF, h0, h1, hrel⟩
  swap; · exact caseD2 k j hik hij hjk.symm hF h0 h1 hrel
  rcases lead_H4 hik hjk hnw hne hF₀ with H4 | ⟨hF, h0, h1, hrel⟩
  swap; · exact caseD4 j k hjk hij.symm hik.symm hF h0 h1 hrel
  rcases lead_H4 hij hjk.symm hnw hne hF₀ with H5 | ⟨hF, h0, h1, hrel⟩
  swap; · exact caseD4 k j hjk.symm hik.symm hij.symm hF h0 h1 hrel
  have H3 := lead_H3 hij hik hjk hnw
  obtain ⟨b1, hb1⟩ := H1; obtain ⟨b2, hb2⟩ := H2; obtain ⟨b3, hb3⟩ := H3
  obtain ⟨b4, hb4⟩ := H4; obtain ⟨b5, hb5⟩ := H5
  obtain ⟨bj, hbj, hKbj⟩ := (hinf j).exists_gt K
  obtain ⟨bk, hbk, -⟩ := (hinf k).exists_gt 0
  set M := b1 + b2 + b3 + b4 + b5 + bj + bk + F₀.sup id + 1 with hM
  have hF₀M : ∀ b ∈ F₀, b < M := fun b hb => by
    have := Finset.le_sup (f := id) hb; simp only [id] at this; omega
  refine ⟨val (fullSet χ i F₀ M), ?_, fun e₁ h₁ e₂ h₂ e₃ h₃ hs =>
    contains_of_full hij hik hjk hne hF₀ hF₀M ⟨bj, by omega, hbj⟩ ⟨bk, by omega, hbk⟩
      ⟨b1, by omega, hb1⟩ ⟨b2, by omega, hb2⟩ ⟨b3, by omega, hb3⟩ ⟨b4, by omega, hb4⟩
      ⟨b5, by omega, hb5⟩ h₁ h₂ h₃ hs⟩
  have hmem : bj ∈ fullSet χ i F₀ M :=
    mem_fullSet.mpr (Or.inr ⟨by omega, by rw [show χ bj = j from hbj]; exact hij.symm⟩)
  have := Finset.single_le_sum (f := fun i => 2 ^ i) (fun _ _ => Nat.zero_le _) hmem
  have := @Nat.lt_two_pow_self bj
  simp only [val] at *
  omega

/-- **Minimal direction.** Without a witness, no element of `A χ` can be removed. -/
theorem minimal_of_noWit (hnw : NoWit χ) : ∀ a ∈ A χ, ¬ IsAsymptoticBasis3 (A χ \ {a}) := by
  rintro a ha ⟨K, hK⟩
  obtain ⟨n, hKn, hn⟩ := forced hinf hnw ha K
  obtain ⟨e₁, h₁, e₂, h₂, e₃, h₃, hs⟩ := hK n hKn
  rcases hn e₁ h₁.1 e₂ h₂.1 e₃ h₃.1 hs with e | e | e
  · exact h₁.2 e
  · exact h₂.2 e
  · exact h₃.2 e

end minimal

/-- **Theorem** (`RESULT.md` section 2). Let `χ : ℕ → Fin 3` have three infinite colour classes.
Some `a ∈ A χ` can be removed from the asymptotic basis `A χ` of order 3 if and only if some
relation `y ◁ x` has a witness. -/
theorem nathanson_order_three (χ : ℕ → Fin 3) (hinf : ∀ c, {b | χ b = c}.Infinite) :
    (∃ a ∈ A χ, IsAsymptoticBasis3 (A χ \ {a})) ↔
      ∃ x y, x ≠ y ∧ (∀ b, χ b = y → 1 ≤ b ∧ χ (b - 1) = x) ∧
        ∃ p, χ p = x ∧ (χ (p + 1) = x ∨ (1 ≤ p ∧ χ (p + 1) ≠ y)) := by
  constructor
  · rintro ⟨a, ha, hbasis⟩
    by_contra hno
    refine minimal_of_noWit hinf (fun x y hxy hrel hw => hno ⟨x, y, hxy, hrel, hw⟩) a ha hbasis
  · rintro ⟨x, y, hxy, hrel, p, hp, hw⟩
    exact ⟨_, (not_minimal_of_witness χ x y hxy hrel p hp hw).1,
      (not_minimal_of_witness χ x y hxy hrel p hp hw).2⟩

end NathansonOrder3

#print axioms NathansonOrder3.basis_A
#print axioms NathansonOrder3.minimal_of_noWit
#print axioms NathansonOrder3.nathanson_order_three
