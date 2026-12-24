-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# Nathanson's partition problem at order 3: the non-minimal direction

`conjectures/nathanson-partition-order-3/RESULT.md`, Theorem N.

Colour the positions `0, 1, 2, …` with three colours `χ : ℕ → Fin 3`. `A χ` is the set of positive
integers all of whose binary digits sit at positions of one colour (Nathanson's
`A(W₁) ∪ A(W₂) ∪ A(W₃)` for the partition into colour classes).

Theorem `not_minimal_of_witness`: if every position of colour `y` is positive and preceded by a
position of colour `x` (`W_y − 1 ⊆ W_x`), and `p` has colour `x` while `p + 1` has colour `x`, or
`p ≥ 1` and `p + 1` has the third colour, then every `n > 2 ^ (p + 3)` is a sum of three elements
of `A χ` other than `2 ^ (p + 1)`. So `A χ` is not a minimal asymptotic basis of order 3.

This file does not contain the converse (the minimal direction of the characterization).
-/

namespace NathansonOrder3

open Finset

/-- The number whose binary digits are the positions in `F`. -/
def val (F : Finset ℕ) : ℕ := ∑ i ∈ F, 2 ^ i

/-- Sums of distinct powers of two whose exponents all have the same colour. -/
def A (χ : ℕ → Fin 3) : Set ℕ :=
  {m | ∃ F : Finset ℕ, F.Nonempty ∧ (∀ i ∈ F, ∀ j ∈ F, χ i = χ j) ∧ val F = m}

/-- An element of `A χ` other than `2 ^ q`. -/
def Good (χ : ℕ → Fin 3) (q m : ℕ) : Prop := m ∈ A χ ∧ m ≠ 2 ^ q

/-- `n` is a sum of three elements of `A χ`, none equal to `2 ^ q`. -/
def Rep (χ : ℕ → Fin 3) (q n : ℕ) : Prop :=
  ∃ e₁ e₂ e₃, Good χ q e₁ ∧ Good χ q e₂ ∧ Good χ q e₃ ∧ e₁ + e₂ + e₃ = n

lemma val_singleton (i : ℕ) : val {i} = 2 ^ i := by simp [val]

lemma val_injective : Function.Injective val :=
  Finset.geomSum_injective (n := 2) le_rfl

lemma val_pair {i j : ℕ} (h : i ≠ j) : val {i, j} = 2 ^ i + 2 ^ j := by
  simp [val, Finset.sum_pair h]

lemma good_val {χ : ℕ → Fin 3} {q : ℕ} {F : Finset ℕ} (hne : F.Nonempty)
    (hmono : ∀ i ∈ F, ∀ j ∈ F, χ i = χ j) (hq : F ≠ {q}) : Good χ q (val F) := by
  refine ⟨⟨F, hne, hmono, rfl⟩, fun h => hq ?_⟩
  apply val_injective
  rw [h, val_singleton]

lemma good_pow {χ : ℕ → Fin 3} {q i : ℕ} (h : i ≠ q) : Good χ q (2 ^ i) := by
  have hne : ({i} : Finset ℕ) ≠ {q} := by simpa using h
  have := good_val (χ := χ) (q := q) (F := {i}) (by simp) (by simp) hne
  rwa [val_singleton] at this

lemma good_pair {χ : ℕ → Fin 3} {q i j : ℕ} (hij : i ≠ j) (hc : χ i = χ j) :
    Good χ q (2 ^ i + 2 ^ j) := by
  have hmono : ∀ a ∈ ({i, j} : Finset ℕ), ∀ b ∈ ({i, j} : Finset ℕ), χ a = χ b := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, hc]
  have hne : ({i, j} : Finset ℕ) ≠ {q} := by
    intro h
    have := congrArg Finset.card h
    rw [Finset.card_pair hij, Finset.card_singleton] at this
    omega
  have := good_val (q := q) (by simp) hmono hne
  rwa [val_pair hij] at this

lemma fin3_pigeon : ∀ d a b c : Fin 3, a ≠ d → b ≠ d → c ≠ d → a = b ∨ a = c ∨ b = c := by
  decide

lemma fin3_two : ∀ a b d d' : Fin 3, a ≠ b → d ≠ a → d ≠ b → d' ≠ a → d' ≠ b → d = d' := by
  decide

/-- Adding a position `a` to the piece of a position `j` of the same colour. -/
lemma parts_insert {χ : ℕ → Fin 3} {S : Finset ℕ} {a j : ℕ} (ha : a ∉ S) {g : ℕ → Fin 3}
    (hsurj : ∀ k, ∃ i ∈ S, g i = k) (hmono : ∀ i ∈ S, ∀ j ∈ S, g i = g j → χ i = χ j)
    (hj : j ∈ S) (hja : χ j = χ a) :
    (∀ k, ∃ i ∈ insert a S, Function.update g a (g j) i = k) ∧
      (∀ i ∈ insert a S, ∀ i' ∈ insert a S,
        Function.update g a (g j) i = Function.update g a (g j) i' → χ i = χ i') := by
  have hne : ∀ i ∈ S, i ≠ a := fun i hi h => ha (h ▸ hi)
  refine ⟨?_, ?_⟩
  · intro k
    obtain ⟨i, hi, hik⟩ := hsurj k
    exact ⟨i, Finset.mem_insert_of_mem hi, by rw [Function.update_of_ne (hne i hi)]; exact hik⟩
  · intro i hi i' hi' h
    rcases Finset.mem_insert.mp hi with hia | hi
    · rcases Finset.mem_insert.mp hi' with hi'a | hi'
      · rw [hia, hi'a]
      · rw [hia, Function.update_self, Function.update_of_ne (hne i' hi')] at h
        rw [hia, ← hja]; exact hmono j hj i' hi' h
    · rcases Finset.mem_insert.mp hi' with hi'a | hi'
      · rw [hi'a, Function.update_self, Function.update_of_ne (hne i hi)] at h
        rw [hi'a, ← hja]; exact hmono i hi j hj h
      · rw [Function.update_of_ne (hne i hi), Function.update_of_ne (hne i' hi')] at h
        exact hmono i hi i' hi' h

/-- A set of at least three positions splits into three nonempty pieces, each of one colour.
The pieces are the fibres of `g`. -/
lemma three_parts (χ : ℕ → Fin 3) (S : Finset ℕ) (hS : 3 ≤ S.card) :
    ∃ g : ℕ → Fin 3, (∀ k, ∃ i ∈ S, g i = k) ∧
      (∀ i ∈ S, ∀ j ∈ S, g i = g j → χ i = χ j) := by
  induction S using Finset.induction_on with
  | empty => simp at hS
  | insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hS
    have hne : ∀ i ∈ S, i ≠ a := fun i hi h => ha (h ▸ hi)
    by_cases h3 : 3 ≤ S.card
    · obtain ⟨g, hsurj, hmono⟩ := ih h3
      by_cases hex : ∃ j ∈ S, χ j = χ a
      · obtain ⟨j, hj, hja⟩ := hex
        exact ⟨_, parts_insert ha hsurj hmono hj hja⟩
      · push Not at hex
        obtain ⟨r0, hr0, hg0⟩ := hsurj 0
        obtain ⟨r1, hr1, hg1⟩ := hsurj 1
        obtain ⟨r2, hr2, hg2⟩ := hsurj 2
        have key : ∃ k₁ k₂ : Fin 3, k₁ ≠ k₂ ∧
            ∀ i ∈ S, ∀ j ∈ S, g i = k₁ → g j = k₂ → χ i = χ j := by
          rcases fin3_pigeon (χ a) (χ r0) (χ r1) (χ r2) (hex r0 hr0) (hex r1 hr1) (hex r2 hr2)
            with h | h | h
          · exact ⟨0, 1, by decide, fun i hi j hj hi0 hj1 =>
              (hmono i hi r0 hr0 (hi0.trans hg0.symm)).trans
                (h.trans (hmono r1 hr1 j hj (hg1.trans hj1.symm)))⟩
          · exact ⟨0, 2, by decide, fun i hi j hj hi0 hj1 =>
              (hmono i hi r0 hr0 (hi0.trans hg0.symm)).trans
                (h.trans (hmono r2 hr2 j hj (hg2.trans hj1.symm)))⟩
          · exact ⟨1, 2, by decide, fun i hi j hj hi0 hj1 =>
              (hmono i hi r1 hr1 (hi0.trans hg1.symm)).trans
                (h.trans (hmono r2 hr2 j hj (hg2.trans hj1.symm)))⟩
        obtain ⟨k₁, k₂, hk, hsame⟩ := key
        refine ⟨fun i => if i = a then k₂ else if g i = k₂ then k₁ else g i, ?_, ?_⟩
        · intro k
          by_cases hk2 : k = k₂
          · exact ⟨a, Finset.mem_insert_self a S, by simp [hk2]⟩
          · obtain ⟨i, hi, hik⟩ := hsurj k
            refine ⟨i, Finset.mem_insert_of_mem hi, ?_⟩
            have : g i ≠ k₂ := hik ▸ hk2
            show (if i = a then k₂ else if g i = k₂ then k₁ else g i) = k
            simp only [hne i hi, this, ite_false]; exact hik
        · intro i hi j hj h
          rcases Finset.mem_insert.mp hi with hia | hi
          · rcases Finset.mem_insert.mp hj with hja | hj
            · rw [hia, hja]
            · exfalso
              simp only [hia, ite_true, hne j hj, ite_false] at h
              split_ifs at h with hgj
              · exact hk h.symm
              · exact hgj h.symm
          · rcases Finset.mem_insert.mp hj with hja | hj
            · exfalso
              simp only [hja, ite_true, hne i hi, ite_false] at h
              split_ifs at h with hgi
              · exact hk h
              · exact hgi h
            · simp only [hne i hi, hne j hj, ite_false] at h
              split_ifs at h with hgi hgj hgj
              · exact hmono i hi j hj (hgi.trans hgj.symm)
              · exact (hsame j hj i hi h.symm hgi).symm
              · exact hsame i hi j hj h hgj
              · exact hmono i hi j hj h
    · have h2 : S.card = 2 := by omega
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
      have hau : a ≠ u := fun h => ha (by simp [h])
      have hav : a ≠ v := fun h => ha (by simp [h])
      refine ⟨fun i => if i = a then 0 else if i = u then 1 else 2, ?_, ?_⟩
      · intro k
        fin_cases k
        · exact ⟨a, by simp, by simp⟩
        · exact ⟨u, by simp, by simp [hau.symm]⟩
        · exact ⟨v, by simp, by simp [hav.symm, huv.symm]⟩
      · intro i hi j hj h
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        have hij : i = j := by
          rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
            simp [hi, hj, hau.symm, hav.symm, huv.symm] at h ⊢
        rw [hij]

/-- Three nonempty one-colour pieces, none equal to `{q}`, give a representation. -/
lemma rep_of_parts {χ : ℕ → Fin 3} {q : ℕ} {S : Finset ℕ} (g : ℕ → Fin 3)
    (hsurj : ∀ k, ∃ i ∈ S, g i = k) (hmono : ∀ i ∈ S, ∀ j ∈ S, g i = g j → χ i = χ j)
    (hq : ∀ k, S.filter (fun i => g i = k) ≠ {q}) : Rep χ q (val S) := by
  have hgood : ∀ k, Good χ q (val (S.filter (fun i => g i = k))) := by
    intro k
    obtain ⟨r, hr, hrk⟩ := hsurj k
    refine good_val ⟨r, Finset.mem_filter.mpr ⟨hr, hrk⟩⟩ ?_ (hq k)
    intro i hi j hj
    rw [Finset.mem_filter] at hi hj
    exact hmono i hi.1 j hj.1 (hi.2.trans hj.2.symm)
  refine ⟨_, _, _, hgood 0, hgood 1, hgood 2, ?_⟩
  have := Finset.sum_fiberwise S g (fun i => 2 ^ i)
  rw [Fin.sum_univ_three] at this
  exact this

lemma exists_val (n : ℕ) : ∃ S : Finset ℕ, val S = n :=
  ⟨Finset.equivBitIndices n, Finset.equivBitIndices.symm_apply_apply n⟩

lemma fin3_third : ∀ x y cq cr : Fin 3, x ≠ y → cq ≠ x → cq ≠ y → cr ≠ cq → cr ≠ y → cr = x := by
  decide

/-- Two digits, none at `p + 1`. -/
lemma rep_two {χ : ℕ → Fin 3} {p r s : ℕ} (hsr : s < r) (hsq : s ≠ p + 1)
    (hn : 2 ^ (p + 3) < 2 ^ r + 2 ^ s) : Rep χ (p + 1) (2 ^ r + 2 ^ s) := by
  have hr : p + 3 ≤ r := by
    by_contra h
    have h1 : 2 ^ r ≤ 2 ^ (p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ s < 2 ^ r := Nat.pow_lt_pow_right (by norm_num) hsr
    have h3 : 2 ^ (p + 3) = 2 * 2 ^ (p + 2) := by ring
    omega
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  exact ⟨2 ^ k, 2 ^ k, 2 ^ s, good_pow (by omega), good_pow (by omega), good_pow hsq, by ring⟩

section main

variable {χ : ℕ → Fin 3} {x y : Fin 3} {p : ℕ}

/-- Three digits `p + 1, s, r`, with `s` of the colour of `p + 1` (case (B), ℓ = 3). -/
lemma rep_three (hxy : x ≠ y) (hrel : ∀ b, χ b = y → 1 ≤ b ∧ χ (b - 1) = x) (hp : χ p = x)
    (hw : χ (p + 1) = x ∨ (1 ≤ p ∧ χ (p + 1) ≠ y)) {s r : ℕ} (hsq : s ≠ p + 1)
    (hrq : r ≠ p + 1) (hrs : r ≠ s) (hc : χ s = χ (p + 1))
    (hn : 2 ^ (p + 3) < 2 ^ (p + 1) + 2 ^ s + 2 ^ r) :
    Rep χ (p + 1) (2 ^ (p + 1) + 2 ^ s + 2 ^ r) := by
  have e1 : 2 ^ (p + 1) = 2 * 2 ^ p := by ring
  have e2 : 2 ^ (p + 2) = 4 * 2 ^ p := by ring
  have e3 : 2 ^ (p + 3) = 8 * 2 ^ p := by ring
  have hpos : 0 < 2 ^ p := by positivity
  have hpq : p ≠ p + 1 := by omega
  by_cases h1 : 1 ≤ r ∧ r ≠ p + 2
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    exact ⟨2 ^ (p + 1) + 2 ^ s, 2 ^ k, 2 ^ k, good_pair (Ne.symm hsq) hc.symm,
      good_pow (by omega), good_pow (by omega), by ring⟩
  · have hr : r = 0 ∨ r = p + 2 := by omega
    by_cases hcr : χ r = χ (p + 1)
    · by_cases h2 : 1 ≤ s ∧ s ≠ p + 2
      · obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
        exact ⟨2 ^ (p + 1) + 2 ^ r, 2 ^ k, 2 ^ k, good_pair (Ne.symm hrq) hcr.symm,
          good_pow (by omega), good_pow (by omega), by ring⟩
      · exfalso
        have hs : s = 0 ∨ s = p + 2 := by omega
        rcases hr with hr | hr <;> rcases hs with hs | hs
        · exact hrs (hr.trans hs.symm)
        · rw [hr, hs, e1, e2, e3, pow_zero] at hn; omega
        · rw [hr, hs, e1, e2, e3, pow_zero] at hn; omega
        · exact hrs (hr.trans hs.symm)
    · by_cases hx : χ (p + 1) = x
      · have hsp : s ≠ p := by
          intro hsp
          rcases hr with hr | hr
          · rw [hr, hsp, e1, e3, pow_zero] at hn; omega
          · rw [hr, hsp, e1, e2, e3] at hn; omega
        exact ⟨2 ^ s + 2 ^ p, 2 ^ p, 2 ^ r, good_pair hsp (by rw [hc, hx, hp]), good_pow hpq,
          good_pow hrq, by ring⟩
      · obtain ⟨hp1, hy⟩ := hw.resolve_left hx
        have hry : χ r ≠ y := by
          intro h
          obtain ⟨h1', h2'⟩ := hrel r h
          rcases hr with hr | hr
          · omega
          · have h3 : r - 1 = p + 1 := by omega
            rw [h3] at h2'
            exact hx h2'
        have hrx : χ r = x := fin3_third x y _ _ hxy hx hy hcr hry
        have hrp : r ≠ p := by omega
        exact ⟨2 ^ r + 2 ^ p, 2 ^ p, 2 ^ s, good_pair hrp (by rw [hrx, hp]), good_pow hpq,
          good_pow hsq, by ring⟩

/-- Case (C): no digit of `n` other than `p + 1` has the colour of `p + 1`. -/
lemma rep_caseC (hxy : x ≠ y) (hrel : ∀ b, χ b = y → 1 ≤ b ∧ χ (b - 1) = x) (hp : χ p = x)
    (hw : χ (p + 1) = x ∨ (1 ≤ p ∧ χ (p + 1) ≠ y)) {T : Finset ℕ} (hqT : p + 1 ∉ T)
    (hne : ∀ b ∈ T, χ b ≠ χ (p + 1)) (hn : 2 ^ (p + 3) < 2 ^ (p + 1) + val T) :
    Rep χ (p + 1) (2 ^ (p + 1) + val T) := by
  have e1 : 2 ^ (p + 1) = 2 * 2 ^ p := by ring
  have e3 : 2 ^ (p + 3) = 8 * 2 ^ p := by ring
  have hpos : 0 < 2 ^ p := by positivity
  have hqy : χ (p + 1) ≠ y := by
    rcases hw with h | h
    · rw [h]; exact hxy
    · exact h.2
  obtain ⟨Ty, hTy⟩ : ∃ Ty : Finset ℕ, Ty = T.filter (fun b => χ b = y) := ⟨_, rfl⟩
  obtain ⟨To, hTo⟩ : ∃ To : Finset ℕ, To = T.filter (fun b => ¬ χ b = y) := ⟨_, rfl⟩
  have hmy : ∀ b, b ∈ Ty → b ∈ T ∧ χ b = y := fun b hb => by
    rw [hTy] at hb; exact Finset.mem_filter.mp hb
  have hmo : ∀ b, b ∈ To → b ∈ T ∧ ¬ χ b = y := fun b hb => by
    rw [hTo] at hb; exact Finset.mem_filter.mp hb
  have hsplit : val T = val Ty + val To := by
    rw [hTy, hTo]; exact (Finset.sum_filter_add_sum_filter_not T _ _).symm
  obtain ⟨M, hMdef⟩ : ∃ M : Finset ℕ, M = Ty.image (fun b => b - 1) := ⟨_, rfl⟩
  have hM : 2 * val M = val Ty := by
    rw [hMdef]
    unfold val
    rw [Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have h1 := (hrel b (hmy b hb).2).1
      obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    · intro b hb b' hb' h
      have h1 := (hrel b (hmy b hb).2).1
      have h2 := (hrel b' (hmy b' hb').2).1
      have h' : b - 1 = b' - 1 := h
      omega
  have hpM : p ∉ M := by
    intro h
    rw [hMdef] at h
    obtain ⟨b, hb, hbp⟩ := Finset.mem_image.mp h
    have h1 := (hrel b (hmy b hb).2).1
    have hb' : b = p + 1 := by omega
    exact hqT (hb' ▸ (hmy b hb).1)
  have hU : val (insert p M) = 2 ^ p + val M := Finset.sum_insert hpM
  have hUgood : Good χ (p + 1) (val (insert p M)) := by
    have hx : ∀ i ∈ insert p M, χ i = x := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hp
      · rw [hMdef] at hi
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi
        exact (hrel b (hmy b hb).2).2
    refine good_val (Finset.insert_nonempty _ _) (fun i hi j hj => by rw [hx i hi, hx j hj]) ?_
    intro h
    have hmem : p ∈ ({p + 1} : Finset ℕ) := h ▸ Finset.mem_insert_self p M
    rw [Finset.mem_singleton] at hmem
    omega
  by_cases hTon : To.Nonempty
  · refine ⟨val (insert p M), val (insert p M), val To, hUgood, hUgood, good_val hTon ?_ ?_, ?_⟩
    · intro i hi j hj
      exact fin3_two y (χ (p + 1)) _ _ hqy.symm (hmo i hi).2 (hne i (hmo i hi).1) (hmo j hj).2
        (hne j (hmo j hj).1)
    · intro h
      have hmem : p + 1 ∈ To := by rw [h]; exact Finset.mem_singleton_self _
      exact hqT (hmo _ hmem).1
    · rw [hsplit, hU, ← hM, e1]; ring
  · have hTo0 : val To = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty] at hTon
      rw [hTon]; rfl
    have hTyn : Ty.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : val Ty = 0 := by rw [h]; rfl
      rw [hsplit, h0, hTo0, e1, e3] at hn
      omega
    refine ⟨2 ^ p, 2 ^ p, val Ty, good_pow (by omega), good_pow (by omega), good_val hTyn ?_ ?_, ?_⟩
    · intro i hi j hj
      rw [(hmy i hi).2, (hmy j hj).2]
    · intro h
      have hmem : p + 1 ∈ Ty := by rw [h]; exact Finset.mem_singleton_self _
      exact hqT (hmy _ hmem).1
    · rw [hsplit, hTo0, e1]; ring

/-- **Theorem N.** With a witness `p`, every `n > 2 ^ (p + 3)` is a sum of three elements of
`A χ` other than `2 ^ (p + 1)`. -/
theorem rep_of_witness (hxy : x ≠ y) (hrel : ∀ b, χ b = y → 1 ≤ b ∧ χ (b - 1) = x)
    (hp : χ p = x) (hw : χ (p + 1) = x ∨ (1 ≤ p ∧ χ (p + 1) ≠ y)) {n : ℕ}
    (hn : 2 ^ (p + 3) < n) : Rep χ (p + 1) n := by
  obtain ⟨S, rfl⟩ := exists_val n
  by_cases hq : p + 1 ∈ S
  · have hS : val S = 2 ^ (p + 1) + val (S.erase (p + 1)) := (Finset.add_sum_erase S _ hq).symm
    by_cases hex : ∃ s ∈ S, s ≠ p + 1 ∧ χ s = χ (p + 1)
    · obtain ⟨s, hs, hsq, hc⟩ := hex
      have hsT : s ∈ S.erase (p + 1) := Finset.mem_erase.mpr ⟨hsq, hs⟩
      have hT : val (S.erase (p + 1)) = 2 ^ s + val ((S.erase (p + 1)).erase s) :=
        (Finset.add_sum_erase _ _ hsT).symm
      have hcard2 : ((S.erase (p + 1)).erase s).card + 1 = (S.erase (p + 1)).card :=
        Finset.card_erase_add_one hsT
      rcases Nat.lt_or_ge (S.erase (p + 1)).card 3 with hlt | hge
      · rcases Nat.eq_zero_or_pos ((S.erase (p + 1)).erase s).card with h0 | hpos'
        · rw [Finset.card_eq_zero] at h0
          have hval : val S = 2 ^ (p + 1) + 2 ^ s := by
            rw [hS, hT, h0]; show 2 ^ (p + 1) + (2 ^ s + 0) = _; ring
          rw [hval]
          exact ⟨2 ^ p, 2 ^ p, 2 ^ s, good_pow (by omega), good_pow (by omega), good_pow hsq,
            by ring⟩
        · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (by omega : ((S.erase (p + 1)).erase s).card = 1)
          have hrmem : r ∈ (S.erase (p + 1)).erase s := by rw [hr]; exact Finset.mem_singleton_self _
          have hrs : r ≠ s := (Finset.mem_erase.mp hrmem).1
          have hrq : r ≠ p + 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hrmem).2).1
          have hval : val S = 2 ^ (p + 1) + 2 ^ s + 2 ^ r := by
            rw [hS, hT, hr, val_singleton]; ring
          rw [hval] at hn ⊢
          exact rep_three hxy hrel hp hw hsq hrq hrs hc hn
      · obtain ⟨g, hsurj, hmono⟩ := three_parts χ (S.erase (p + 1)) hge
        obtain ⟨hsurj', hmono'⟩ :=
          parts_insert (Finset.notMem_erase (p + 1) S) hsurj hmono hsT hc
        rw [Finset.insert_erase hq] at hsurj' hmono'
        refine rep_of_parts _ hsurj' hmono' ?_
        intro k hk
        have hqk : p + 1 ∈ S.filter (fun i => Function.update g (p + 1) (g s) i = k) := by
          rw [hk]; exact Finset.mem_singleton_self _
        have hgk : g s = k := by
          have := (Finset.mem_filter.mp hqk).2
          rwa [Function.update_self] at this
        have hsk : s ∈ S.filter (fun i => Function.update g (p + 1) (g s) i = k) :=
          Finset.mem_filter.mpr ⟨hs, by rw [Function.update_of_ne hsq]; exact hgk⟩
        rw [hk] at hsk
        exact hsq (Finset.mem_singleton.mp hsk)
    · have hne : ∀ b ∈ S.erase (p + 1), χ b ≠ χ (p + 1) := fun b hb h =>
        hex ⟨b, (Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hb).1, h⟩
      rw [hS] at hn ⊢
      exact rep_caseC hxy hrel hp hw (Finset.notMem_erase _ _) hne hn
  · rcases Nat.lt_or_ge S.card 3 with hlt | hge
    · rcases Nat.lt_or_ge S.card 2 with hlt2 | hge2
      · rcases Nat.eq_zero_or_pos S.card with h0 | h1
        · rw [Finset.card_eq_zero] at h0
          rw [h0] at hn
          exact absurd hn (by simp [val])
        · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
          rw [val_singleton] at hn ⊢
          have hr : p + 3 < r := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hn
          obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
          exact ⟨2 ^ (k + 1), 2 ^ k, 2 ^ k, good_pow (by omega), good_pow (by omega),
            good_pow (by omega), by ring⟩
      · obtain ⟨r, s, hrs, rfl⟩ := Finset.card_eq_two.mp (by omega : S.card = 2)
        rw [val_pair hrs] at hn ⊢
        have hrq : r ≠ p + 1 := fun h => hq (by simp [h])
        have hsq : s ≠ p + 1 := fun h => hq (by simp [h])
        rcases Nat.lt_or_gt_of_ne hrs with h | h
        · rw [add_comm (2 ^ r) (2 ^ s)] at hn ⊢
          exact rep_two h hrq hn
        · exact rep_two h hsq hn
    · obtain ⟨g, hsurj, hmono⟩ := three_parts χ S hge
      refine rep_of_parts g hsurj hmono ?_
      intro k hk
      have hmem : p + 1 ∈ S.filter (fun i => g i = k) := by
        rw [hk]; exact Finset.mem_singleton_self _
      exact hq (Finset.mem_filter.mp hmem).1

end main

/-- `B` is an asymptotic basis of order 3 (sums of exactly three elements, repetition allowed). -/
def IsAsymptoticBasis3 (B : Set ℕ) : Prop :=
  ∃ N, ∀ n, N < n → ∃ e₁ ∈ B, ∃ e₂ ∈ B, ∃ e₃ ∈ B, e₁ + e₂ + e₃ = n

/-- **Non-minimal direction.** If every position of colour `y` is preceded by a position of colour
`x ≠ y`, and `p` is a witness, then `2 ^ (p + 1)` is an element of `A χ` whose removal leaves an
asymptotic basis of order 3. -/
theorem not_minimal_of_witness (χ : ℕ → Fin 3) (x y : Fin 3) (hxy : x ≠ y)
    (hrel : ∀ b, χ b = y → 1 ≤ b ∧ χ (b - 1) = x) (p : ℕ) (hp : χ p = x)
    (hw : χ (p + 1) = x ∨ (1 ≤ p ∧ χ (p + 1) ≠ y)) :
    2 ^ (p + 1) ∈ A χ ∧ IsAsymptoticBasis3 (A χ \ {2 ^ (p + 1)}) := by
  refine ⟨⟨{p + 1}, by simp, by simp, val_singleton _⟩, 2 ^ (p + 3), fun n hn => ?_⟩
  obtain ⟨e₁, e₂, e₃, h₁, h₂, h₃, hsum⟩ := rep_of_witness hxy hrel hp hw hn
  exact ⟨e₁, ⟨h₁.1, h₁.2⟩, e₂, ⟨h₂.1, h₂.2⟩, e₃, ⟨h₃.1, h₃.2⟩, hsum⟩

/-- The colouring `x z x y x z x y …` of period 4 (`x = 0`, `y = 1`, `z = 2`). No colour class
contains two consecutive integers. -/
def χ₀ (b : ℕ) : Fin 3 := if b % 2 = 0 then 0 else if b % 4 = 1 then 2 else 1

/-- A concrete instance (so the hypotheses of the theorem are satisfiable): for the period-4
colouring `x z x y`, the element `8` can be removed. Here `W_z − 1 ⊆ W_x` and `p = 2` is a witness. -/
theorem example_period_four : (8 : ℕ) ∈ A χ₀ ∧ IsAsymptoticBasis3 (A χ₀ \ {8}) := by
  have hrel : ∀ b, χ₀ b = 2 → 1 ≤ b ∧ χ₀ (b - 1) = 0 := by
    intro b hb
    have hb4 : b % 4 = 1 := by
      unfold χ₀ at hb
      split_ifs at hb with h1 h2
      · exact absurd hb (by decide)
      · exact h2
      · exact absurd hb (by decide)
    have h2 : (b - 1) % 2 = 0 := by omega
    exact ⟨by omega, by simp [χ₀, h2]⟩
  exact not_minimal_of_witness χ₀ 0 2 (by decide) hrel 2 (by decide)
    (Or.inr ⟨by norm_num, by decide⟩)

end NathansonOrder3

#print axioms NathansonOrder3.not_minimal_of_witness
#print axioms NathansonOrder3.example_period_four
