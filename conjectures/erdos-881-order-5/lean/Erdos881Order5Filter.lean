-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# Erdős #881 at order 5: the defect filter (Lemma 3.8 of `order5-proof.tex`)

Standalone copy of `Erdos881Low/Filter.lean` (project `conjectures/erdos-881-order-5`), with the
`B2` and `Bsh` definitions copied verbatim from `Erdos881Low/Tools.lean` of the Lean proof for
`k ≥ 6`, so it checks against Mathlib alone. It proves that adding to a `B2` set with the
shifted-relation property only elements lying in the support of no `B2` defect and no shifted
defect keeps both properties. This is the step that replaces the first-moment `B2` test of the
phase at `w = 4`. It is one lemma of the order-5 proof, not the whole proof.
-/

namespace Erdos881Order5Filter

/-- Definition `def:b2`: sums of at most two nonzero elements of `S` determine the multiset. -/
def B2 (S : Set ℕ) : Prop :=
  ∀ s t : Multiset ℕ, (∀ x ∈ s, x ∈ S ∧ x ≠ 0) → (∀ x ∈ t, x ∈ S ∧ x ≠ 0) →
    s.card ≤ 2 → t.card ≤ 2 → s.sum = t.sum → s = t

/-- Definition `def:bsh`: `(S, Pc)` has the shifted-relation property. -/
def Bsh (S : Set ℕ) (Pc : Set (ℕ × ℕ)) : Prop :=
  ∀ ⦃c c' : ℕ⦄, (c, c') ∈ Pc →
    ∀ c₁ ∈ S, ∀ c₂ ∈ S, ∀ c₃ ∈ S, ∀ c₄ ∈ S,
      c₁ + c₂ + c' = c₃ + c₄ + c →
        ({c₁, c₂, c'} : Multiset ℕ) = {c₃, c₄, c}

lemma sum_eq_count_add (w : ℕ) (s : Multiset ℕ) :
    s.sum = s.count w * w + (s.filter (· ≠ w)).sum := by
  conv_lhs => rw [← Multiset.filter_add_not (· = w) s]
  rw [Multiset.sum_add, Multiset.filter_eq', Multiset.sum_replicate, smul_eq_mul]

lemma filter_ne_zero_sum (s : Multiset ℕ) : (s.filter (· ≠ 0)).sum = s.sum := by
  have h := sum_eq_count_add 0 s
  simpa using h.symm



open Classical in
private lemma split_old (Old : Set ℕ) (s : Multiset ℕ) :
    s.filter (· ∈ Old) + s.filter (· ∉ Old) = s :=
  Multiset.filter_add_not _ s

open Classical in
private lemma out_eq {Old : Set ℕ} {s t : Multiset ℕ}
    (h : ∀ x, x ∉ Old → s.count x = t.count x) :
    s.filter (· ∉ Old) = t.filter (· ∉ Old) := by
  ext x
  by_cases hx : x ∈ Old
  · simp [hx]
  · simp [hx, h x hx]

open Classical in
private lemma in_sum_eq {Old : Set ℕ} {s t : Multiset ℕ} (hst : s.sum = t.sum)
    (h : ∀ x, x ∉ Old → s.count x = t.count x) :
    (s.filter (· ∈ Old)).sum = (t.filter (· ∈ Old)).sum := by
  have hs := congrArg Multiset.sum (split_old Old s)
  have ht := congrArg Multiset.sum (split_old Old t)
  rw [Multiset.sum_add] at hs ht
  rw [out_eq h] at hs
  omega

open Classical in
/-- If every element whose multiplicity differs in a relation of `≤ 2` nonzero elements of `S`
lies in the `B2` set `Old`, then `S` is a `B2` set. -/
theorem b2_of_support_old {Old S : Set ℕ} (hOld : B2 Old)
    (h : ∀ s t : Multiset ℕ, (∀ x ∈ s, x ∈ S ∧ x ≠ 0) → (∀ x ∈ t, x ∈ S ∧ x ≠ 0) →
      s.card ≤ 2 → t.card ≤ 2 → s.sum = t.sum → ∀ x, x ∉ Old → s.count x = t.count x) :
    B2 S := by
  intro s t hs ht hsc htc hst
  have hcount := h s t hs ht hsc htc hst
  have hin : s.filter (· ∈ Old) = t.filter (· ∈ Old) := by
    refine hOld _ _ ?_ ?_ ?_ ?_ (in_sum_eq hst hcount)
    · intro x hx
      rw [Multiset.mem_filter] at hx
      exact ⟨hx.2, (hs x hx.1).2⟩
    · intro x hx
      rw [Multiset.mem_filter] at hx
      exact ⟨hx.2, (ht x hx.1).2⟩
    · exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _)) hsc
    · exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _)) htc
  rw [← split_old Old s, ← split_old Old t, hin, out_eq hcount]

open Classical in
private lemma eq_of_filter_ne_zero_eq {a b : Multiset ℕ} (hcard : a.card = b.card)
    (h : a.filter (· ≠ 0) = b.filter (· ≠ 0)) : a = b := by
  have ha := Multiset.filter_add_not (· ≠ 0) a
  have hb := Multiset.filter_add_not (· ≠ 0) b
  have hza : a.filter (fun x => ¬x ≠ 0) = Multiset.replicate (a.count 0) 0 := by
    rw [Multiset.eq_replicate]
    refine ⟨?_, fun x hx => by simpa using (Multiset.mem_filter.mp hx).2⟩
    rw [Multiset.count_eq_card_filter_eq]
    congr 1
    exact Multiset.filter_congr fun x _ => by simp [eq_comm]
  have hzb : b.filter (fun x => ¬x ≠ 0) = Multiset.replicate (b.count 0) 0 := by
    rw [Multiset.eq_replicate]
    refine ⟨?_, fun x hx => by simpa using (Multiset.mem_filter.mp hx).2⟩
    rw [Multiset.count_eq_card_filter_eq]
    congr 1
    exact Multiset.filter_congr fun x _ => by simp [eq_comm]
  have hc : a.count 0 = b.count 0 := by
    have h1 := congrArg Multiset.card ha
    have h2 := congrArg Multiset.card hb
    rw [Multiset.card_add, hza, Multiset.card_replicate] at h1
    rw [Multiset.card_add, hzb, Multiset.card_replicate] at h2
    rw [h] at h1
    omega
  rw [← ha, ← hb, h, hza, hzb, hc]

open Classical in
/-- If every element whose multiplicity differs in a shifted relation of `S` lies in `Old`,
where `Old` is `B2` with the shifted-relation property,
then `S` has the shifted-relation property. -/
theorem bsh_of_support_old {Old S : Set ℕ} {Pc : Set (ℕ × ℕ)} (hOld : B2 Old)
    (hBsh : Bsh Old Pc)
    (h : ∀ ⦃c c' : ℕ⦄, (c, c') ∈ Pc → ∀ c₁ ∈ S, ∀ c₂ ∈ S, ∀ c₃ ∈ S, ∀ c₄ ∈ S,
      c₁ + c₂ + c' = c₃ + c₄ + c → ∀ x, x ∉ Old →
        ({c₁, c₂, c'} : Multiset ℕ).count x = ({c₃, c₄, c} : Multiset ℕ).count x) :
    Bsh S Pc := by
  intro c c' hcc' c₁ h1 c₂ h2 c₃ h3 c₄ h4 heq
  set A : Multiset ℕ := {c₁, c₂, c'} with hA
  set B : Multiset ℕ := {c₃, c₄, c} with hB
  have hcount := h hcc' c₁ h1 c₂ h2 c₃ h3 c₄ h4 heq
  have hsum : A.sum = B.sum := by simp [hA, hB]; omega
  have hout := out_eq hcount
  have hAc : A.card = 3 := by simp [hA]
  have hBc : B.card = 3 := by simp [hB]
  by_cases h0 : A.filter (· ∉ Old) = 0
  · have hB0 : B.filter (· ∉ Old) = 0 := hout ▸ h0
    have memA : ∀ x ∈ A, x ∈ Old := fun x hx => by
      by_contra hxO
      have : x ∈ A.filter (· ∉ Old) := Multiset.mem_filter.mpr ⟨hx, hxO⟩
      rw [h0] at this
      exact absurd this (Multiset.notMem_zero x)
    have memB : ∀ x ∈ B, x ∈ Old := fun x hx => by
      by_contra hxO
      have : x ∈ B.filter (· ∉ Old) := Multiset.mem_filter.mpr ⟨hx, hxO⟩
      rw [hB0] at this
      exact absurd this (Multiset.notMem_zero x)
    exact hBsh hcc' c₁ (memA c₁ (by simp [hA])) c₂ (memA c₂ (by simp [hA]))
      c₃ (memB c₃ (by simp [hB])) c₄ (memB c₄ (by simp [hB])) heq
  · have hpos : 1 ≤ (A.filter (· ∉ Old)).card := Multiset.card_pos.mpr h0
    have e1 : (A.filter (· ∈ Old)).card + (A.filter (· ∉ Old)).card = 3 := by
      rw [← Multiset.card_add, split_old, hAc]
    have e2 : (B.filter (· ∈ Old)).card + (B.filter (· ∉ Old)).card = 3 := by
      rw [← Multiset.card_add, split_old, hBc]
    have e3 : (A.filter (· ∉ Old)).card = (B.filter (· ∉ Old)).card := by rw [hout]
    have hinA : (A.filter (· ∈ Old)).card ≤ 2 := by omega
    have hinB : (B.filter (· ∈ Old)).card ≤ 2 := by omega
    have hincard : (A.filter (· ∈ Old)).card = (B.filter (· ∈ Old)).card := by omega
    have hnz : (A.filter (· ∈ Old)).filter (· ≠ 0) = (B.filter (· ∈ Old)).filter (· ≠ 0) := by
      refine hOld _ _ ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rw [Multiset.mem_filter, Multiset.mem_filter] at hx
        exact ⟨hx.1.2, hx.2⟩
      · intro x hx
        rw [Multiset.mem_filter, Multiset.mem_filter] at hx
        exact ⟨hx.1.2, hx.2⟩
      · exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _)) hinA
      · exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _)) hinB
      · rw [filter_ne_zero_sum, filter_ne_zero_sum]
        exact in_sum_eq hsum hcount
    have hin := eq_of_filter_ne_zero_eq hincard hnz
    rw [← split_old Old A, ← split_old Old B, hin, hout]

open Classical in
/-- Lemma `lem:filter`: keep from `Y` only the elements outside `Old` whose multiplicity agrees
on both sides of every `B2` relation and every shifted relation of `Old ∪ Y`. Then every set
between `Old` and `Old ∪ Y°` is `B2` and has the shifted-relation property. -/
theorem defect_filter {Old Y S : Set ℕ} {Pc : Set (ℕ × ℕ)} (hOld : B2 Old)
    (hBsh : Bsh Old Pc) (hPc : ∀ p ∈ Pc, p.1 ∈ Old ∧ p.2 ∈ Old)
    (hS : S ⊆ Old ∪ {y | y ∈ Y ∧ y ∉ Old ∧
      (∀ s t : Multiset ℕ, (∀ x ∈ s, x ∈ Old ∪ Y ∧ x ≠ 0) → (∀ x ∈ t, x ∈ Old ∪ Y ∧ x ≠ 0) →
        s.card ≤ 2 → t.card ≤ 2 → s.sum = t.sum → s.count y = t.count y) ∧
      (∀ ⦃c c' : ℕ⦄, (c, c') ∈ Pc → ∀ c₁ ∈ Old ∪ Y, ∀ c₂ ∈ Old ∪ Y, ∀ c₃ ∈ Old ∪ Y,
        ∀ c₄ ∈ Old ∪ Y, c₁ + c₂ + c' = c₃ + c₄ + c →
          ({c₁, c₂, c'} : Multiset ℕ).count y = ({c₃, c₄, c} : Multiset ℕ).count y)}) :
    B2 S ∧ Bsh S Pc := by
  have hSY : ∀ x ∈ S, x ∈ Old ∪ Y := fun x hx => by
    rcases hS hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr hx.1
  refine ⟨b2_of_support_old hOld ?_, bsh_of_support_old hOld hBsh ?_⟩
  · intro s t hs ht hsc htc hst x hxO
    by_cases hxs : x ∈ S
    · rcases hS hxs with hx | hx
      · exact absurd hx hxO
      · exact hx.2.2.1 s t (fun y hy => ⟨hSY y (hs y hy).1, (hs y hy).2⟩)
          (fun y hy => ⟨hSY y (ht y hy).1, (ht y hy).2⟩) hsc htc hst
    · rw [Multiset.count_eq_zero.mpr fun hx => hxs (hs x hx).1,
        Multiset.count_eq_zero.mpr fun hx => hxs (ht x hx).1]
  · intro c c' hcc' c₁ h1 c₂ h2 c₃ h3 c₄ h4 heq x hxO
    by_cases hxs : x ∈ S
    · rcases hS hxs with hx | hx
      · exact absurd hx hxO
      · exact hx.2.2.2 hcc' c₁ (hSY c₁ h1) c₂ (hSY c₂ h2) c₃ (hSY c₃ h3) c₄ (hSY c₄ h4) heq
    · have hc' : c' ≠ x := fun he => hxO (he ▸ (hPc _ hcc').2)
      have hc : c ≠ x := fun he => hxO (he ▸ (hPc _ hcc').1)
      have hA : ({c₁, c₂, c'} : Multiset ℕ).count x = 0 := by
        rw [Multiset.count_eq_zero]
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or]
        exact ⟨fun he => hxs (he ▸ h1), fun he => hxs (he ▸ h2), fun he => hc' he.symm⟩
      have hB : ({c₃, c₄, c} : Multiset ℕ).count x = 0 := by
        rw [Multiset.count_eq_zero]
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or]
        exact ⟨fun he => hxs (he ▸ h3), fun he => hxs (he ▸ h4), fun he => hc he.symm⟩
      rw [hA, hB]

end Erdos881Order5Filter

#print axioms Erdos881Order5Filter.defect_filter
