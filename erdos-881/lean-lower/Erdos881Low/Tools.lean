-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
module

public import Mathlib

/-!
# Combinatorial tools for Erdős Problem 881 at orders `k ≥ 6`

This module formalizes Section "Definitions and combinatorial tools" of `lower-orders-proof.tex`:
- `B2` sets (`def:b2`) and Lemma `lem:b2` (`b2_zero_del`, `b2_insert_large`, `b2_of_codes`);
- Lemma `lem:lac` (`lac_cancel`, `lac_cancel_finset`, factor-6 and factor-5 corollaries);
- The shifted-relation property `Bsh` (`def:bsh`) and Lemma `lem:shift_codes` (`bsh_of_codes`);
- Lemma `lem:tr` (`exists_translators`, all four conclusions);
- Allowed quotients (`Allowed`) and Lemma `lem:allowed` (`allowed_class_card_real`,
  `allowed_density_real`, `allowed_density_nat`, `allowed_density_int`).
-/

@[expose] public section

open Finset

namespace Erdos881Low

/-! ## `B2` sets and Lemma `lem:b2` -/

/-- Definition `def:b2`: sums of at most two nonzero elements of `S` determine the multiset. -/
def B2 (S : Set ℕ) : Prop :=
  ∀ s t : Multiset ℕ, (∀ x ∈ s, x ∈ S ∧ x ≠ 0) → (∀ x ∈ t, x ∈ S ∧ x ≠ 0) →
    s.card ≤ 2 → t.card ≤ 2 → s.sum = t.sum → s = t

lemma B2.mono {S S' : Set ℕ} (h : B2 S') (hSS : S ⊆ S') : B2 S := fun s t hs ht =>
  h s t (fun x hx => ⟨hSS (hs x hx).1, (hs x hx).2⟩) (fun x hx => ⟨hSS (ht x hx).1, (ht x hx).2⟩)

lemma sum_eq_count_add (w : ℕ) (s : Multiset ℕ) :
    s.sum = s.count w * w + (s.filter (· ≠ w)).sum := by
  conv_lhs => rw [← Multiset.filter_add_not (· = w) s]
  rw [Multiset.sum_add, Multiset.filter_eq', Multiset.sum_replicate, smul_eq_mul]

lemma filter_ne_zero_sum (s : Multiset ℕ) : (s.filter (· ≠ 0)).sum = s.sum := by
  have h := sum_eq_count_add 0 s
  simpa using h.symm

/-- Lemma `lem:b2` (a): removing copies of `0` from two `≤ 2`-element multisets in `S` with equal
sums yields the same multiset. -/
theorem b2_zero_del {S : Set ℕ} (hS : B2 S) {s t : Multiset ℕ}
    (hs : ∀ x ∈ s, x ∈ S) (ht : ∀ x ∈ t, x ∈ S)
    (hcs : s.card ≤ 2) (hct : t.card ≤ 2) (hst : s.sum = t.sum) :
    s.filter (· ≠ 0) = t.filter (· ≠ 0) := by
  refine hS _ _ (fun x hx => ?_) (fun x hx => ?_)
    ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hcs)
    ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hct) ?_
  · obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp hx
    exact ⟨hs x h1, h2⟩
  · obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp hx
    exact ⟨ht x h1, h2⟩
  · rw [filter_ne_zero_sum, filter_ne_zero_sum, hst]

/-- Lemma `lem:b2` (a), multiplicity corollary: every nonzero `x` occurs equally often in `s` and `t`. -/
lemma b2_count_eq_of_sum_eq {S : Set ℕ} (hS : B2 S) {s t : Multiset ℕ}
    (hs : ∀ x ∈ s, x ∈ S) (ht : ∀ x ∈ t, x ∈ S)
    (hcs : s.card ≤ 2) (hct : t.card ≤ 2) (hst : s.sum = t.sum) {x : ℕ} (hx : x ≠ 0) :
    s.count x = t.count x := by
  have h := congrArg (fun m : Multiset ℕ => m.count x) (b2_zero_del hS hs ht hcs hct hst)
  simpa [Multiset.count_filter, hx] using h

/-- Lemma `lem:b2` (a), membership corollary: every nonzero `x ∈ t` belongs to `s`. -/
lemma b2_mem_of_sum_eq {S : Set ℕ} (hS : B2 S) {s t : Multiset ℕ}
    (hs : ∀ x ∈ s, x ∈ S) (ht : ∀ x ∈ t, x ∈ S)
    (hcs : s.card ≤ 2) (hct : t.card ≤ 2) (hst : s.sum = t.sum) {x : ℕ} (hx : x ≠ 0)
    (hxt : x ∈ t) : x ∈ s := by
  rw [← Multiset.count_pos, b2_count_eq_of_sum_eq hS hs ht hcs hct hst hx, Multiset.count_pos]
  exact hxt

lemma sum_lt_of_small {r w : ℕ} (hr : 1 ≤ r) (hw : 0 < w) {s : Multiset ℕ}
    (hs : ∀ x ∈ s, r * x < w) (hc : s.card ≤ r) : s.sum < w := by
  have h1 : s.sum ≤ s.card • ((w - 1) / r) :=
    Multiset.sum_le_card_nsmul s _ fun x hx => by
      have hrx : r * x ≤ w - 1 := Nat.le_pred_of_lt (hs x hx)
      exact (Nat.le_div_iff_mul_le hr).mpr (by simpa [Nat.mul_comm] using hrx)
  have h2 : s.card • ((w - 1) / r) ≤ r * ((w - 1) / r) := by
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  have h3 : r * ((w - 1) / r) ≤ w - 1 := Nat.mul_div_le (w - 1) r
  omega

/-- Lemma `lem:b2` (b): lacunary insertion preserves `B2`. -/
theorem b2_insert_large {S : Set ℕ} {x : ℕ} (hS : B2 S) (hx0 : 0 < x)
    (hx : ∀ y ∈ S, 2 * y < x) : B2 (insert x S) := by
  have small : ∀ s : Multiset ℕ, (∀ y ∈ s, y ∈ insert x S ∧ y ≠ 0) → s.card ≤ 2 →
      (∀ y ∈ s.filter (· ≠ x), y ∈ S ∧ y ≠ 0) ∧ (s.filter (· ≠ x)).card ≤ 2 ∧
        (s.filter (· ≠ x)).sum < x := by
    intro s hs hc
    have h1 : ∀ y ∈ s.filter (· ≠ x), y ∈ S ∧ y ≠ 0 := fun y hy => by
      obtain ⟨hys, hyx⟩ := Multiset.mem_filter.mp hy
      exact ⟨(hs y hys).1.resolve_left hyx, (hs y hys).2⟩
    have h2 : (s.filter (· ≠ x)).card ≤ 2 :=
      (Multiset.card_le_card (Multiset.filter_le _ _)).trans hc
    exact ⟨h1, h2, sum_lt_of_small (by norm_num) hx0 (fun y hy => hx y (h1 y hy).1) h2⟩
  intro s t hs ht hcs hct hst
  obtain ⟨hs1, hs2, hs3⟩ := small s hs hcs
  obtain ⟨ht1, ht2, ht3⟩ := small t ht hct
  rw [sum_eq_count_add x s, sum_eq_count_add x t] at hst
  have hcount : s.count x = t.count x := by
    rcases lt_trichotomy (s.count x) (t.count x) with h | h | h
    · have : (s.count x + 1) * x ≤ t.count x * x := Nat.mul_le_mul_right x h
      have e : (s.count x + 1) * x = s.count x * x + x := by ring
      omega
    · exact h
    · have : (t.count x + 1) * x ≤ s.count x * x := Nat.mul_le_mul_right x h
      have e : (t.count x + 1) * x = t.count x * x + x := by ring
      omega
  have hrest : s.filter (· ≠ x) = t.filter (· ≠ x) :=
    hS _ _ hs1 ht1 hs2 ht2 (by rw [hcount] at hst; omega)
  rw [← Multiset.filter_add_not (· = x) s, ← Multiset.filter_add_not (· = x) t,
    Multiset.filter_eq', Multiset.filter_eq', hcount]
  exact congrArg _ hrest

/-- The value of an atom in `Option (Old ⊕ Λ)`: `0` for `none`, `x` for `some (inl x)`,
and `val l` for `some (inr l)`. -/
def atomVal {Λ : Type*} {Old : Finset ℕ} (val : Λ → ℕ) : Option (Old ⊕ Λ) → ℕ
  | none => 0
  | some (Sum.inl x) => x
  | some (Sum.inr l) => val l

private lemma exists_fin {α : Type*} (m : ℕ) (u : Multiset α) (h : u.card = m) :
    ∃ a : Fin m → α, (univ : Finset (Fin m)).val.map a = u := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep u
  have hl : l.length = m := h
  subst hl
  refine ⟨l.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get]
  rfl

private lemma exists_fin2 (s : Multiset ℕ) (hs : s.card ≤ 2) :
    ∃ a : Fin 2 → ℕ, (univ : Finset (Fin 2)).val.map a = s + Multiset.replicate (2 - s.card) 0 :=
  exists_fin 2 _ (by simp only [Multiset.card_add, Multiset.card_replicate]; omega)

/-- Lemma `lem:b2` (c): codes criterion for `B2`. -/
theorem b2_of_codes {Λ : Type*} [DecidableEq Λ] (S : Finset ℕ) (hS : B2 (S : Set ℕ))
    (val : Λ → ℕ)
    (h : ∀ p p' : Fin 2 → Option (S ⊕ Λ),
      (∃ l, #{i | p i = some (Sum.inr l)} ≠ #{i | p' i = some (Sum.inr l)}) →
        ∑ i, atomVal val (p i) ≠ ∑ i, atomVal val (p' i)) :
    B2 ((S : Set ℕ) ∪ Set.range val) := by
  classical
  let lift : ℕ → Option (S ⊕ Λ) := fun x =>
    if hx : x ∈ S then some (Sum.inl ⟨x, hx⟩)
    else if hr : ∃ l, val l = x then (if x = 0 then none else some (Sum.inr hr.choose)) else none
  have hlift0 : 0 ∉ S → lift 0 = none := fun h0 => by
    dsimp only [lift]
    rw [dite_eq_right h0]
    split_ifs with _ h2
    · rfl
    · exact absurd rfl h2
    · rfl
  have hval : ∀ x, (x ∈ (S : Set ℕ) ∪ Set.range val ∨ x = 0) → atomVal val (lift x) = x := by
    intro x hx
    by_cases hxS : x ∈ S
    · simp [lift, hxS, atomVal]
    · by_cases h0 : x = 0
      · subst h0; rw [hlift0 hxS]; rfl
      · have hr : ∃ l, val l = x := by
          rcases hx with (hx | hx) | hx
          · exact absurd (mem_coe.mp hx) hxS
          · exact hx
          · exact absurd hx h0
        dsimp only [lift, atomVal]
        rw [dite_eq_right hxS, dite_eq_left hr, ite_eq_right h0]
        exact hr.choose_spec
  have hnew : ∀ x, x ∉ S → x ≠ 0 → (∃ l, val l = x) →
      ∃ l, lift x = some (Sum.inr l) ∧ ∀ y, lift y = some (Sum.inr l) ↔ y = x := by
    intro x hxS h0 hr
    have hx : lift x = some (Sum.inr hr.choose) := by
      dsimp only [lift]
      rw [dite_eq_right hxS, dite_eq_left hr, ite_eq_right h0]
    refine ⟨hr.choose, hx, fun y => ⟨fun hy => ?_, fun hy => hy ▸ hx⟩⟩
    have hyS : y ∉ S := fun hyS => by simp [lift, hyS] at hy
    have hyr : ∃ l, val l = y := by
      by_contra hyr
      simp [lift, hyS, hyr] at hy
    have hy0 : y ≠ 0 := fun hy0 => by simp [lift, hy0] at hy
    have hy' : hyr.choose = hr.choose := by
      dsimp only [lift] at hy
      rw [dite_eq_right hyS, dite_eq_left hyr, ite_eq_right hy0] at hy
      simpa only [Option.some.injEq, Sum.inr.injEq] using hy
    rw [← hyr.choose_spec, hy', hr.choose_spec]
  intro s t hs ht hcs hct hst
  obtain ⟨a, ha⟩ := exists_fin2 s hcs
  obtain ⟨c, hc⟩ := exists_fin2 t hct
  have mem_of : ∀ (u : Multiset ℕ) (f : Fin 2 → ℕ),
      (∀ x ∈ u, x ∈ (S : Set ℕ) ∪ Set.range val ∧ x ≠ 0) →
      (univ : Finset (Fin 2)).val.map f = u + Multiset.replicate (2 - u.card) 0 →
      ∀ i, f i ∈ (S : Set ℕ) ∪ Set.range val ∨ f i = 0 := by
    intro u f hu hf i
    have : f i ∈ u + Multiset.replicate (2 - u.card) 0 := by
      rw [← hf]; exact Multiset.mem_map_of_mem f (mem_univ i)
    rcases Multiset.mem_add.mp this with h1 | h1
    · exact Or.inl (hu _ h1).1
    · exact Or.inr (Multiset.eq_of_mem_replicate h1)
  have sum_of : ∀ (u : Multiset ℕ) (f : Fin 2 → ℕ),
      (univ : Finset (Fin 2)).val.map f = u + Multiset.replicate (2 - u.card) 0 →
      ∑ i, f i = u.sum := by
    intro u f hf
    have : ∑ i, f i = ((univ : Finset (Fin 2)).val.map f).sum := rfl
    rw [this, hf]; simp
  have count_of : ∀ (u : Multiset ℕ) (f : Fin 2 → ℕ),
      (univ : Finset (Fin 2)).val.map f = u + Multiset.replicate (2 - u.card) 0 →
      ∀ x, x ≠ 0 → #{i | f i = x} = u.count x := by
    intro u f hf x hx
    have h1 : ((univ : Finset (Fin 2)).val.map f).count x = u.count x := by
      rw [hf, Multiset.count_add, Multiset.count_replicate, ite_eq_right (Ne.symm hx), add_zero]
    rw [← h1, Multiset.count_map, card_def, filter_val]
    congr 1
    exact Multiset.filter_congr fun i _ => eq_comm
  have hsum : ∑ i, atomVal val (lift (a i)) = ∑ i, atomVal val (lift (c i)) := by
    rw [sum_congr rfl fun i _ => hval _ (mem_of s a hs ha i),
      sum_congr rfl fun i _ => hval _ (mem_of t c ht hc i), sum_of s a ha, sum_of t c hc, hst]
  have hcounts : ∀ x, x ∉ S → x ≠ 0 → s.count x = t.count x := by
    intro x hxS h0
    by_cases hr : ∃ l, val l = x
    · obtain ⟨l, -, hl⟩ := hnew x hxS h0 hr
      by_contra hne
      refine h (fun i => lift (a i)) (fun i => lift (c i)) ⟨l, ?_⟩ hsum
      simp only [hl]
      rw [count_of s a ha x h0, count_of t c hc x h0]
      exact hne
    · have hxs : x ∉ s := fun hx => by
        rcases (hs x hx).1 with h1 | h1
        · exact hxS (mem_coe.mp h1)
        · exact hr h1
      have hxt : x ∉ t := fun hx => by
        rcases (ht x hx).1 with h1 | h1
        · exact hxS (mem_coe.mp h1)
        · exact hr h1
      rw [Multiset.count_eq_zero_of_notMem hxs, Multiset.count_eq_zero_of_notMem hxt]
  have hnewpart : s.filter (· ∉ S) = t.filter (· ∉ S) := by
    ext x
    simp only [Multiset.count_filter]
    by_cases hxS : x ∈ S
    · simp [hxS]
    · simp only [hxS, not_false_eq_true, ite_true]
      by_cases h0 : x = 0
      · subst h0
        rw [Multiset.count_eq_zero_of_notMem fun hx => (hs 0 hx).2 rfl,
          Multiset.count_eq_zero_of_notMem fun hx => (ht 0 hx).2 rfl]
      · exact hcounts x hxS h0
  have es := Multiset.filter_add_not (· ∈ S) s
  have et := Multiset.filter_add_not (· ∈ S) t
  have hold : s.filter (· ∈ S) = t.filter (· ∈ S) := by
    refine hS _ _ (fun x hx => ?_) (fun x hx => ?_)
      ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hcs)
      ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hct) ?_
    · obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp hx
      exact ⟨mem_coe.mpr h2, (hs x h1).2⟩
    · obtain ⟨h1, h2⟩ := Multiset.mem_filter.mp hx
      exact ⟨mem_coe.mpr h2, (ht x h1).2⟩
    · have e1 := congrArg Multiset.sum es
      have e2 := congrArg Multiset.sum et
      rw [Multiset.sum_add] at e1 e2
      rw [hnewpart] at e1
      omega
  rw [← es, ← et, hold, hnewpart]

/-! ## Lemma `lem:lac`: lacunarity cancellation -/

private lemma lac_cancel_aux {r : ℕ} (hr : 1 ≤ r) {B H₀ : Set ℕ}
    (hlac : ∀ h ∈ H₀, 0 < h ∧ (∀ b ∈ B, r * b < h) ∧ (∀ h' ∈ H₀, h' < h → r * h' < h))
    {s t' : Multiset ℕ} (hs : ∀ x ∈ s, x ∈ B ∪ H₀) (ht' : ∀ x ∈ t', x ∈ B ∪ H₀)
    (hct' : t'.card ≤ r) (hst : s.sum = t'.sum)
    {hmax : ℕ} (hhmax : hmax ∈ H₀) (hlt : t'.count hmax < s.count hmax)
    (habove : ∀ h ∈ H₀, hmax < h → s.count h = t'.count h) : False := by
  have hgt_eq : s.filter (hmax < ·) = t'.filter (hmax < ·) := by
    ext x
    simp only [Multiset.count_filter]
    split_ifs with hx
    · by_cases hmem : x ∈ s ∨ x ∈ t'
      · have hxBH : x ∈ B ∪ H₀ := hmem.elim (hs x) (ht' x)
        rcases hxBH with hxB | hxH
        · exfalso
          have h1 := (hlac hmax hhmax).2.1 x hxB
          have h2 : x ≤ r * x := Nat.le_mul_of_pos_left x hr
          omega
        · exact habove x hxH hx
      · push Not at hmem
        rw [Multiset.count_eq_zero_of_notMem hmem.1, Multiset.count_eq_zero_of_notMem hmem.2]
    · rfl
  have hsplit : ∀ u : Multiset ℕ,
      u.sum = u.count hmax * hmax + (u.filter (· < hmax)).sum + (u.filter (hmax < ·)).sum := by
    intro u
    have h1 : u = u.filter (· ≤ hmax) + u.filter (hmax < ·) := by
      have h := (Multiset.filter_add_not (· ≤ hmax) u).symm
      simpa [not_le] using h
    have h2 : (u.filter (· ≤ hmax)).count hmax = u.count hmax := by
      simp
    have h3 : (u.filter (· ≤ hmax)).filter (· ≠ hmax) = u.filter (· < hmax) := by
      ext x
      simp only [Multiset.count_filter]
      split_ifs <;> first | rfl | omega
    have hsum1 := congrArg Multiset.sum h1
    rw [Multiset.sum_add] at hsum1
    have hsum2 := sum_eq_count_add hmax (u.filter (· ≤ hmax))
    rw [h2, h3] at hsum2
    rw [hsum1, hsum2]
  have hs_sum := hsplit s
  have ht_sum := hsplit t'
  rw [hst, hgt_eq] at hs_sum
  have hge : t'.count hmax * hmax + hmax ≤ s.count hmax * hmax := by
    have : t'.count hmax + 1 ≤ s.count hmax := hlt
    calc t'.count hmax * hmax + hmax = (t'.count hmax + 1) * hmax := by ring
      _ ≤ s.count hmax * hmax := Nat.mul_le_mul_right hmax this
  have hlt_sum : hmax ≤ (t'.filter (· < hmax)).sum := by omega
  have hsmall : (t'.filter (· < hmax)).sum < hmax := by
    refine sum_lt_of_small hr (hlac hmax hhmax).1 ?_
      ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hct')
    intro y hy
    obtain ⟨hyt, hylt⟩ := Multiset.mem_filter.mp hy
    rcases ht' y hyt with hyB | hyH
    · exact (hlac hmax hhmax).2.1 y hyB
    · exact (hlac hmax hhmax).2.2 y hyH hylt
  omega

/-- Lemma `lem:lac` (count form): under lacunarity with factor `r`, every element of `H₀` occurs
with the same multiplicity in `s` and `t'`. -/
theorem lac_cancel_count {r : ℕ} (hr : 1 ≤ r) {B H₀ : Set ℕ}
    (hlac : ∀ h ∈ H₀, 0 < h ∧ (∀ b ∈ B, r * b < h) ∧ (∀ h' ∈ H₀, h' < h → r * h' < h))
    {s t' : Multiset ℕ} (hs : ∀ x ∈ s, x ∈ B ∪ H₀) (ht' : ∀ x ∈ t', x ∈ B ∪ H₀)
    (hcs : s.card ≤ r) (hct' : t'.card ≤ r) (hst : s.sum = t'.sum) :
    ∀ h ∈ H₀, s.count h = t'.count h := by
  classical
  by_contra hcon
  push Not at hcon
  let D : Finset ℕ := (s.toFinset ∪ t'.toFinset).filter fun h => h ∈ H₀ ∧ s.count h ≠ t'.count h
  have hDne : D.Nonempty := by
    obtain ⟨h, hhH, hne⟩ := hcon
    refine ⟨h, mem_filter.mpr ⟨mem_union.mpr ?_, hhH, hne⟩⟩
    by_cases hcs0 : 0 < s.count h
    · exact Or.inl (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hcs0))
    · have hct0 : 0 < t'.count h := by omega
      exact Or.inr (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hct0))
  let hmax := D.max' hDne
  have hhmax : hmax ∈ D := max'_mem D hDne
  have hhmax_H : hmax ∈ H₀ := (mem_filter.mp hhmax).2.1
  have hhmax_ne : s.count hmax ≠ t'.count hmax := (mem_filter.mp hhmax).2.2
  have habove : ∀ h ∈ H₀, hmax < h → s.count h = t'.count h := by
    intro h hhH hgt
    by_contra hne
    have hmem : h ∈ D := by
      refine mem_filter.mpr ⟨mem_union.mpr ?_, hhH, hne⟩
      by_cases hcs0 : 0 < s.count h
      · exact Or.inl (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hcs0))
      · have hct0 : 0 < t'.count h := by omega
        exact Or.inr (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hct0))
    have hle := le_max' D h hmem
    omega
  rcases lt_or_gt_of_ne hhmax_ne with hlt | hgt
  · exact lac_cancel_aux hr hlac ht' hs hcs hst.symm hhmax_H hlt
      (fun h hhH hlt' => (habove h hhH hlt').symm)
  · exact lac_cancel_aux hr hlac hs ht' hct' hst hhmax_H hgt habove

/-- Lemma `lem:lac` (Finset `H₀` form): removing `H₀` from `s` and `t'` leaves multisets in `B`
with equal sums and the same cardinality difference `(s₀.card : ℤ) - t'₀.card = s.card - t'.card`. -/
theorem lac_cancel {r : ℕ} (hr : 1 ≤ r) {B : Set ℕ} {H₀ : Finset ℕ}
    (hlac : ∀ h ∈ H₀, 0 < h ∧ (∀ b ∈ B, r * b < h) ∧ (∀ h' ∈ H₀, h' < h → r * h' < h))
    {s t' : Multiset ℕ} (hs : ∀ x ∈ s, x ∈ B ∪ (H₀ : Set ℕ))
    (ht' : ∀ x ∈ t', x ∈ B ∪ (H₀ : Set ℕ))
    (hcs : s.card ≤ r) (hct' : t'.card ≤ r) (hst : s.sum = t'.sum) :
    (∀ h ∈ H₀, s.count h = t'.count h) ∧
    (s.filter (· ∈ H₀) = t'.filter (· ∈ H₀)) ∧
    (∀ x ∈ s.filter (· ∉ H₀), x ∈ B) ∧
    (∀ x ∈ t'.filter (· ∉ H₀), x ∈ B) ∧
    (s.filter (· ∉ H₀)).sum = (t'.filter (· ∉ H₀)).sum ∧
    ((s.filter (· ∉ H₀)).card : ℤ) - (t'.filter (· ∉ H₀)).card = (s.card : ℤ) - t'.card := by
  have hcount : ∀ h ∈ H₀, s.count h = t'.count h :=
    lac_cancel_count hr hlac hs ht' hcs hct' hst
  have hH_eq : s.filter (· ∈ H₀) = t'.filter (· ∈ H₀) := by
    ext x
    simp only [Multiset.count_filter]
    split_ifs with hx
    · exact hcount x hx
    · rfl
  have hsB : ∀ x ∈ s.filter (· ∉ H₀), x ∈ B := fun x hx => by
    obtain ⟨hxs, hxH⟩ := Multiset.mem_filter.mp hx
    exact (hs x hxs).resolve_right (fun h => hxH (mem_coe.mp h))
  have htB : ∀ x ∈ t'.filter (· ∉ H₀), x ∈ B := fun x hx => by
    obtain ⟨hxt, hxH⟩ := Multiset.mem_filter.mp hx
    exact (ht' x hxt).resolve_right (fun h => hxH (mem_coe.mp h))
  have es := Multiset.filter_add_not (· ∈ H₀) s
  have et := Multiset.filter_add_not (· ∈ H₀) t'
  have hsum_eq : (s.filter (· ∉ H₀)).sum = (t'.filter (· ∉ H₀)).sum := by
    have e1 := congrArg Multiset.sum es
    have e2 := congrArg Multiset.sum et
    rw [Multiset.sum_add] at e1 e2
    rw [hH_eq] at e1
    omega
  have hcard_eq : ((s.filter (· ∉ H₀)).card : ℤ) - (t'.filter (· ∉ H₀)).card =
      (s.card : ℤ) - t'.card := by
    have c1 := congrArg Multiset.card es
    have c2 := congrArg Multiset.card et
    rw [Multiset.card_add] at c1 c2
    rw [hH_eq] at c1
    omega
  exact ⟨hcount, hH_eq, hsB, htB, hsum_eq, hcard_eq⟩

/-- Lemma `lem:lac` specialization: factor `6` suffices for `r ≤ 5` (with `0 < h`). -/
lemma lac_cancel_factor6 {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) {B : Set ℕ} {H₀ : Finset ℕ}
    (hlac6 : ∀ h ∈ H₀, 0 < h ∧ (∀ b ∈ B, 6 * b ≤ h) ∧ (∀ h' ∈ H₀, h' < h → 6 * h' ≤ h))
    {s t' : Multiset ℕ} (hs : ∀ x ∈ s, x ∈ B ∪ (H₀ : Set ℕ))
    (ht' : ∀ x ∈ t', x ∈ B ∪ (H₀ : Set ℕ))
    (hcs : s.card ≤ r) (hct' : t'.card ≤ r) (hst : s.sum = t'.sum) :
    (∀ h ∈ H₀, s.count h = t'.count h) ∧
    (s.filter (· ∈ H₀) = t'.filter (· ∈ H₀)) ∧
    (∀ x ∈ s.filter (· ∉ H₀), x ∈ B) ∧
    (∀ x ∈ t'.filter (· ∉ H₀), x ∈ B) ∧
    (s.filter (· ∉ H₀)).sum = (t'.filter (· ∉ H₀)).sum ∧
    ((s.filter (· ∉ H₀)).card : ℤ) - (t'.filter (· ∉ H₀)).card = (s.card : ℤ) - t'.card := by
  refine lac_cancel hr1 ?_ hs ht' hcs hct' hst
  intro h hh
  obtain ⟨h0, hb, hh'⟩ := hlac6 h hh
  refine ⟨h0, fun b hbm => ?_, fun h' h'm h'lt => ?_⟩
  · have := hb b hbm
    have hmul : r * b ≤ 5 * b := Nat.mul_le_mul_right b hr5
    omega
  · have := hh' h' h'm h'lt
    have hmul : r * h' ≤ 5 * h' := Nat.mul_le_mul_right h' hr5
    omega

/-- Lemma `lem:lac` specialization: factor `5` suffices for `r ≤ 4` (with `0 < h`). -/
lemma lac_cancel_factor5 {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) {B : Set ℕ} {H₀ : Finset ℕ}
    (hlac5 : ∀ h ∈ H₀, 0 < h ∧ (∀ b ∈ B, 5 * b ≤ h) ∧ (∀ h' ∈ H₀, h' < h → 5 * h' ≤ h))
    {s t' : Multiset ℕ} (hs : ∀ x ∈ s, x ∈ B ∪ (H₀ : Set ℕ))
    (ht' : ∀ x ∈ t', x ∈ B ∪ (H₀ : Set ℕ))
    (hcs : s.card ≤ r) (hct' : t'.card ≤ r) (hst : s.sum = t'.sum) :
    (∀ h ∈ H₀, s.count h = t'.count h) ∧
    (s.filter (· ∈ H₀) = t'.filter (· ∈ H₀)) ∧
    (∀ x ∈ s.filter (· ∉ H₀), x ∈ B) ∧
    (∀ x ∈ t'.filter (· ∉ H₀), x ∈ B) ∧
    (s.filter (· ∉ H₀)).sum = (t'.filter (· ∉ H₀)).sum ∧
    ((s.filter (· ∉ H₀)).card : ℤ) - (t'.filter (· ∉ H₀)).card = (s.card : ℤ) - t'.card := by
  refine lac_cancel hr1 ?_ hs ht' hcs hct' hst
  intro h hh
  obtain ⟨h0, hb, hh'⟩ := hlac5 h hh
  refine ⟨h0, fun b hbm => ?_, fun h' h'm h'lt => ?_⟩
  · have := hb b hbm
    have hmul : r * b ≤ 4 * b := Nat.mul_le_mul_right b hr4
    omega
  · have := hh' h' h'm h'lt
    have hmul : r * h' ≤ 4 * h' := Nat.mul_le_mul_right h' hr4
    omega

/-! ## Shifted-relation property (`def:bsh`) and Lemma `lem:shift_codes` -/

/-- Definition `def:bsh`: `(S, Pc)` has the shifted-relation property if for every `(c, c') ∈ Pc`
and all `c₁, c₂, c₃, c₄ ∈ S`, `c₁ + c₂ + c' = c₃ + c₄ + c` implies `{c₁, c₂, c'} = {c₃, c₄, c}`. -/
def Bsh (S : Set ℕ) (Pc : Set (ℕ × ℕ)) : Prop :=
  ∀ ⦃c c' : ℕ⦄, (c, c') ∈ Pc →
    ∀ c₁ ∈ S, ∀ c₂ ∈ S, ∀ c₃ ∈ S, ∀ c₄ ∈ S,
      c₁ + c₂ + c' = c₃ + c₄ + c →
        ({c₁, c₂, c'} : Multiset ℕ) = {c₃, c₄, c}

lemma Bsh.mono {S S' : Set ℕ} {Pc Pc' : Set (ℕ × ℕ)} (h : Bsh S' Pc')
    (hSS : S ⊆ S') (hPP : Pc ⊆ Pc') : Bsh S Pc :=
  fun _ _ hcc' c₁ h1 c₂ h2 c₃ h3 c₄ h4 heq =>
    h (hPP hcc') c₁ (hSS h1) c₂ (hSS h2) c₃ (hSS h3) c₄ (hSS h4) heq

/-- Value of an atom in `S ⊕ Λ` (for `lem:shift_codes`). -/
def shAtomVal {Λ : Type*} {S : Finset ℕ} (val : Λ → ℕ) : S ⊕ Λ → ℕ
  | Sum.inl x => x
  | Sum.inr l => val l

/-- Lemma `lem:shift_codes`: shifted-relation codes criterion. -/
theorem bsh_of_codes {Λ : Type*} [DecidableEq Λ] (S : Finset ℕ) (hS : B2 (S : Set ℕ))
    (Pc : Set (ℕ × ℕ)) (hPc : ∀ p ∈ Pc, 0 < p.1 ∧ p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S)
    (hBsh : Bsh (S : Set ℕ) Pc) (val : Λ → ℕ)
    (h : ∀ p p' : Fin 2 → S ⊕ Λ, ∀ ⦃c c' : ℕ⦄, (c, c') ∈ Pc →
      (∃ l, #{i | p i = Sum.inr l} ≠ #{i | p' i = Sum.inr l}) →
        (∑ i, (shAtomVal val (p i) : ℤ)) - (∑ i, (shAtomVal val (p' i) : ℤ)) ≠
          (c' : ℤ) - (c : ℤ)) :
    Bsh ((S : Set ℕ) ∪ Set.range val) Pc := by
  classical
  intro c c' hcc' c₁ hc₁ c₂ hc₂ c₃ hc₃ c₄ hc₄ hsum
  obtain ⟨hc0, hclt, hcS, _hc'S⟩ := hPc (c, c') hcc'
  let lift : ℕ → S ⊕ Λ := fun x =>
    if hx : x ∈ S then Sum.inl ⟨x, hx⟩
    else if hr : ∃ l, val l = x then Sum.inr hr.choose
    else Sum.inl ⟨c, hcS⟩
  have hval : ∀ x ∈ (S : Set ℕ) ∪ Set.range val, shAtomVal val (lift x) = x := by
    intro x hx
    by_cases hxS : x ∈ S
    · simp [lift, hxS, shAtomVal]
    · have hr : ∃ l, val l = x := hx.resolve_left (fun h1 => hxS (mem_coe.mp h1))
      dsimp only [lift, shAtomVal]
      rw [dite_eq_right hxS, dite_eq_left hr]
      exact hr.choose_spec
  let p : Fin 2 → S ⊕ Λ := ![lift c₃, lift c₄]
  let p' : Fin 2 → S ⊕ Λ := ![lift c₁, lift c₂]
  have hp_sum : ∑ i, shAtomVal val (p i) = c₃ + c₄ := by
    simp [p, Fin.sum_univ_two, hval c₃ hc₃, hval c₄ hc₄]
  have hp'_sum : ∑ i, shAtomVal val (p' i) = c₁ + c₂ := by
    simp [p', Fin.sum_univ_two, hval c₁ hc₁, hval c₂ hc₂]
  have hdiff : (∑ i, (shAtomVal val (p i) : ℤ)) - (∑ i, (shAtomVal val (p' i) : ℤ)) =
      (c' : ℤ) - (c : ℤ) := by
    have : (∑ i, (shAtomVal val (p i) : ℤ)) = ((c₃ + c₄ : ℕ) : ℤ) := by
      rw [← Nat.cast_sum, hp_sum]
    have : (∑ i, (shAtomVal val (p' i) : ℤ)) = ((c₁ + c₂ : ℕ) : ℤ) := by
      rw [← Nat.cast_sum, hp'_sum]
    omega
  have hcnt : ∀ l : Λ, #{i | p i = Sum.inr l} = #{i | p' i = Sum.inr l} := by
    intro l
    by_contra hne
    exact h p p' hcc' ⟨l, hne⟩ hdiff
  have hmult_inr : ∀ l : Λ,
      ({p 0, p 1} : Multiset (S ⊕ Λ)).count (Sum.inr l) =
        ({p' 0, p' 1} : Multiset (S ⊕ Λ)).count (Sum.inr l) := by
    intro l
    have hcount2 : ∀ q : Fin 2 → S ⊕ Λ,
        ({q 0, q 1} : Multiset (S ⊕ Λ)).count (Sum.inr l) = #{i | q i = Sum.inr l} := by
      intro q
      rw [Finset.card_filter, Fin.sum_univ_two]
      by_cases h0q : q 0 = Sum.inr l <;> by_cases h1q : q 1 = Sum.inr l <;>
        simp [Multiset.insert_eq_cons, h0q, h1q, eq_comm]
    rw [hcount2 p, hcount2 p', hcnt l]
  -- helper for the single-label case: `val l + s₁ + c = val l + s₂ + c'` with `s₁, s₂ ∈ S`
  have one_label : ∀ (l : Λ) (s₁ s₂ : ℕ), s₁ ∈ S → s₂ ∈ S →
      c₁ + c₂ = val l + s₂ → c₃ + c₄ = val l + s₁ →
      ({c₁, c₂} : Multiset ℕ) = {val l, s₂} → ({c₃, c₄} : Multiset ℕ) = {val l, s₁} →
      ({c₁, c₂, c'} : Multiset ℕ) = {c₃, c₄, c} := by
    intro l s₁ s₂ hs₁ hs₂ h12 h34 m12 m34
    have hs_eq : s₁ + c = s₂ + c' := by omega
    by_cases hs₁0 : s₁ = 0
    · exfalso; omega
    · by_cases hs₂0 : s₂ = 0
      · exfalso
        have heq : ({s₁, c} : Multiset ℕ) = {c'} := by
          refine hS {s₁, c} {c'} ?_ ?_ (by simp) (by simp) ?_
          · intro x hx
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact ⟨mem_coe.mpr hs₁, hs₁0⟩
            · exact ⟨mem_coe.mpr hcS, hc0.ne'⟩
          · intro x hx
            simp only [Multiset.mem_singleton] at hx
            subst hx
            exact ⟨mem_coe.mpr _hc'S, by omega⟩
          · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
            omega
        have hc2 := congrArg Multiset.card heq
        simp at hc2
      · have heq : ({s₁, c} : Multiset ℕ) = {s₂, c'} := by
          refine hS {s₁, c} {s₂, c'} ?_ ?_ (by simp) (by simp) ?_
          · intro x hx
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact ⟨mem_coe.mpr hs₁, hs₁0⟩
            · exact ⟨mem_coe.mpr hcS, hc0.ne'⟩
          · intro x hx
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact ⟨mem_coe.mpr hs₂, hs₂0⟩
            · exact ⟨mem_coe.mpr _hc'S, by omega⟩
          · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
            omega
        have hmem : c ∈ ({s₂, c'} : Multiset ℕ) := heq ▸ (by simp)
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · have hs₁c' : s₁ = c' := by omega
          have m34' : ({c₃, c₄} : Multiset ℕ) = {val l, c'} := hs₁c' ▸ m34
          have hL : ({c₁, c₂, c'} : Multiset ℕ) = ({c₁, c₂} : Multiset ℕ) + {c'} := by
            simp [Multiset.insert_eq_cons]
          have hR : ({c₃, c₄, c} : Multiset ℕ) = ({c₃, c₄} : Multiset ℕ) + {c} := by
            simp [Multiset.insert_eq_cons]
          have hV1 : ({val l, c} : Multiset ℕ) + {c'} = {val l} + {c} + {c'} := by
            simp [Multiset.insert_eq_cons, Multiset.singleton_add]
          have hV2 : ({val l, c'} : Multiset ℕ) + {c} = {val l} + {c'} + {c} := by
            simp [Multiset.insert_eq_cons, Multiset.singleton_add]
          rw [hL, hR, m12, m34', hV1, hV2, add_right_comm]
        · exact absurd rfl hclt.ne
  -- inspect `(p 0, p 1)`
  have hp0_val : shAtomVal val (p 0) = c₃ := hval c₃ hc₃
  have hp1_val : shAtomVal val (p 1) = c₄ := hval c₄ hc₄
  have hp'0_val : shAtomVal val (p' 0) = c₁ := hval c₁ hc₁
  have hp'1_val : shAtomVal val (p' 1) = c₂ := hval c₂ hc₂
  cases h0 : p 0 with
  | inl s₀ =>
    cases h1 : p 1 with
    | inl s₁ =>
      -- `u = 0`: neither `p 0` nor `p 1` is a label, so neither `p' 0` nor `p' 1` is
      have no_inr : ∀ i : Fin 2, ∀ l : Λ, p' i ≠ Sum.inr l := by
        intro i l hi
        have hpos : 0 < #{j | p' j = Sum.inr l} := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
        rw [← hcnt l] at hpos
        obtain ⟨j, hj⟩ := card_pos.mp hpos
        have hj' := (mem_filter.mp hj).2
        fin_cases j <;> simp [h0, h1] at hj'
      have hc1S : c₁ ∈ (S : Set ℕ) := by
        cases h'0 : p' 0 with
        | inl x =>
          have : c₁ = x := by rw [← hp'0_val, h'0, shAtomVal]
          rw [this]; exact x.2
        | inr l => exact absurd h'0 (no_inr 0 l)
      have hc2S : c₂ ∈ (S : Set ℕ) := by
        cases h'1 : p' 1 with
        | inl x =>
          have : c₂ = x := by rw [← hp'1_val, h'1, shAtomVal]
          rw [this]; exact x.2
        | inr l => exact absurd h'1 (no_inr 1 l)
      have hc3S : c₃ ∈ (S : Set ℕ) := by
        have : c₃ = s₀ := by rw [← hp0_val, h0, shAtomVal]
        rw [this]; exact s₀.2
      have hc4S : c₄ ∈ (S : Set ℕ) := by
        have : c₄ = s₁ := by rw [← hp1_val, h1, shAtomVal]
        rw [this]; exact s₁.2
      exact hBsh hcc' c₁ hc1S c₂ hc2S c₃ hc3S c₄ hc4S hsum
    | inr l =>
      -- `u = 1`: `p 0 = inl s₀`, `p 1 = inr l`
      have hc3_eq : c₃ = s₀ := by rw [← hp0_val, h0, shAtomVal]
      have hc4_eq : c₄ = val l := by rw [← hp1_val, h1, shAtomVal]
      have h34_mult : ({c₃, c₄} : Multiset ℕ) = {val l, (s₀ : ℕ)} := by
        rw [hc3_eq, hc4_eq]
        exact Multiset.cons_swap (s₀ : ℕ) (val l) 0
      have hcnt_l : ({p' 0, p' 1} : Multiset (S ⊕ Λ)).count (Sum.inr l) = 1 := by
        rw [← hmult_inr l, h0, h1]
        simp [Multiset.insert_eq_cons]
      have hmem_l : Sum.inr l ∈ ({p' 0, p' 1} : Multiset (S ⊕ Λ)) :=
        Multiset.count_pos.mp (by omega)
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem_l
      rcases hmem_l with h'0 | h'1
      · have h'1_not : ∀ l', p' 1 ≠ Sum.inr l' := by
          intro l' hl'
          by_cases hll' : l' = l
          · subst hll'
            have h2 : ({p' 0, p' 1} : Multiset (S ⊕ Λ)).count (Sum.inr l') = 2 := by
              rw [← h'0, hl']; simp [Multiset.insert_eq_cons]
            omega
          · have h1p : ({p' 0, p' 1} : Multiset (S ⊕ Λ)).count (Sum.inr l') =
                ({p 0, p 1} : Multiset (S ⊕ Λ)).count (Sum.inr l') := (hmult_inr l').symm
            rw [h0, h1, ← h'0, hl'] at h1p
            simp [Multiset.insert_eq_cons, hll'] at h1p
        cases h'1c : p' 1 with
        | inr l' => exact absurd h'1c (h'1_not l')
        | inl s₂ =>
          have hc1_eq : c₁ = val l := by rw [← hp'0_val, ← h'0, shAtomVal]
          have hc2_eq : c₂ = s₂ := by rw [← hp'1_val, h'1c, shAtomVal]
          exact one_label l s₀ s₂ s₀.2 s₂.2 (by omega) (by omega)
            (by rw [hc1_eq, hc2_eq]) h34_mult
      · have h'0_not : ∀ l', p' 0 ≠ Sum.inr l' := by
          intro l' hl'
          by_cases hll' : l' = l
          · subst hll'
            have h2 : ({p' 0, p' 1} : Multiset (S ⊕ Λ)).count (Sum.inr l') = 2 := by
              rw [hl', ← h'1]; simp [Multiset.insert_eq_cons]
            omega
          · have h1p : ({p' 0, p' 1} : Multiset (S ⊕ Λ)).count (Sum.inr l') =
                ({p 0, p 1} : Multiset (S ⊕ Λ)).count (Sum.inr l') := (hmult_inr l').symm
            rw [h0, h1, hl', ← h'1] at h1p
            simp [Multiset.insert_eq_cons, hll'] at h1p
        cases h'0c : p' 0 with
        | inr l' => exact absurd h'0c (h'0_not l')
        | inl s₂ =>
          have hc1_eq : c₁ = s₂ := by rw [← hp'0_val, h'0c, shAtomVal]
          have hc2_eq : c₂ = val l := by rw [← hp'1_val, ← h'1, shAtomVal]
          exact one_label l s₀ s₂ s₀.2 s₂.2 (by omega) (by omega)
            (by rw [hc1_eq, hc2_eq]; exact Multiset.cons_swap (s₂ : ℕ) (val l) 0) h34_mult
  | inr l =>
    cases h1 : p 1 with
    | inl s₁ =>
      -- `u = 1`: `p 0 = inr l`, `p 1 = inl s₁`
      have hc3_eq : c₃ = val l := by rw [← hp0_val, h0, shAtomVal]
      have hc4_eq : c₄ = s₁ := by rw [← hp1_val, h1, shAtomVal]
      have h34_mult : ({c₃, c₄} : Multiset ℕ) = {val l, (s₁ : ℕ)} := by rw [hc3_eq, hc4_eq]
      have hcnt_l : ({p' 0, p' 1} : Multiset (S ⊕ Λ)).count (Sum.inr l) = 1 := by
        rw [← hmult_inr l, h0, h1]
        simp [Multiset.insert_eq_cons]
      have hmem_l : Sum.inr l ∈ ({p' 0, p' 1} : Multiset (S ⊕ Λ)) :=
        Multiset.count_pos.mp (by omega)
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem_l
      rcases hmem_l with h'0 | h'1
      · have h'1_not : ∀ l', p' 1 ≠ Sum.inr l' := by
          intro l' hl'
          by_cases hll' : l' = l
          · subst hll'
            have h2 : ({p' 0, p' 1} : Multiset (S ⊕ Λ)).count (Sum.inr l') = 2 := by
              rw [← h'0, hl']; simp [Multiset.insert_eq_cons]
            omega
          · have h1p : ({p' 0, p' 1} : Multiset (S ⊕ Λ)).count (Sum.inr l') =
                ({p 0, p 1} : Multiset (S ⊕ Λ)).count (Sum.inr l') := (hmult_inr l').symm
            rw [h0, h1, ← h'0, hl'] at h1p
            simp [Multiset.insert_eq_cons, hll'] at h1p
        cases h'1c : p' 1 with
        | inr l' => exact absurd h'1c (h'1_not l')
        | inl s₂ =>
          have hc1_eq : c₁ = val l := by rw [← hp'0_val, ← h'0, shAtomVal]
          have hc2_eq : c₂ = s₂ := by rw [← hp'1_val, h'1c, shAtomVal]
          exact one_label l s₁ s₂ s₁.2 s₂.2 (by omega) (by omega)
            (by rw [hc1_eq, hc2_eq]) h34_mult
      · have h'0_not : ∀ l', p' 0 ≠ Sum.inr l' := by
          intro l' hl'
          by_cases hll' : l' = l
          · subst hll'
            have h2 : ({p' 0, p' 1} : Multiset (S ⊕ Λ)).count (Sum.inr l') = 2 := by
              rw [hl', ← h'1]; simp [Multiset.insert_eq_cons]
            omega
          · have h1p : ({p' 0, p' 1} : Multiset (S ⊕ Λ)).count (Sum.inr l') =
                ({p 0, p 1} : Multiset (S ⊕ Λ)).count (Sum.inr l') := (hmult_inr l').symm
            rw [h0, h1, hl', ← h'1] at h1p
            simp [Multiset.insert_eq_cons, hll'] at h1p
        cases h'0c : p' 0 with
        | inr l' => exact absurd h'0c (h'0_not l')
        | inl s₂ =>
          have hc1_eq : c₁ = s₂ := by rw [← hp'0_val, h'0c, shAtomVal]
          have hc2_eq : c₂ = val l := by rw [← hp'1_val, ← h'1, shAtomVal]
          exact one_label l s₁ s₂ s₁.2 s₂.2 (by omega) (by omega)
            (by rw [hc1_eq, hc2_eq]; exact Multiset.cons_swap (s₂ : ℕ) (val l) 0) h34_mult
    | inr l' =>
      -- `u = 2`: both `p 0` and `p 1` are labels, so `c₁ + c₂ = c₃ + c₄`, contradicting `c < c'`
      exfalso
      have hcard_inr : ∀ m : Multiset (S ⊕ Λ),
          (∀ x ∈ m, ∃ lx, x = Sum.inr lx) → m.card = 2 →
          ∀ m' : Multiset (S ⊕ Λ), m'.card = 2 →
          (∀ lx, m.count (Sum.inr lx) = m'.count (Sum.inr lx)) → m = m' := by
        intro m hm hmc m' hm'c heqc
        have hsub : m ≤ m' := by
          rw [Multiset.le_iff_count]
          intro x
          by_cases hx : x ∈ m
          · obtain ⟨lx, rfl⟩ := hm x hx
            rw [heqc lx]
          · rw [Multiset.count_eq_zero_of_notMem hx]
            exact Nat.zero_le _
        exact Multiset.eq_of_le_of_card_le hsub (by omega)
      have heq_m : ({p 0, p 1} : Multiset (S ⊕ Λ)) = {p' 0, p' 1} := by
        refine hcard_inr {p 0, p 1} ?_ (by simp) {p' 0, p' 1} (by simp) hmult_inr
        intro x hx
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨l, h0⟩
        · exact ⟨l', h1⟩
      have hsum_m := congrArg (fun m : Multiset (S ⊕ Λ) => (m.map (shAtomVal val)).sum) heq_m
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.sum_cons, Multiset.sum_singleton, hp0_val, hp1_val, hp'0_val, hp'1_val] at hsum_m
      omega

/-! ## Lemma `lem:tr`: translators with `B2` and `Bsh` -/

/-- Lacunary elements added above `S` with factor `> 5` preserve `B2` and satisfy `Bsh` on any
set of pairs `(c, c')` from `Tr` with `0 < c < c'`. -/
theorem bsh_of_lac_translators {S Tr : Finset ℕ} (hS : B2 (S : Set ℕ))
    (hlac : ∀ x ∈ Tr, 0 < x ∧ (∀ y ∈ S, 5 * y < x) ∧ (∀ y ∈ Tr, y < x → 5 * y < x))
    {Pc : Set (ℕ × ℕ)} (hPc : ∀ p ∈ Pc, p.1 ∈ Tr ∧ p.2 ∈ Tr ∧ 0 < p.1 ∧ p.1 < p.2) :
    B2 ((S ∪ Tr : Finset ℕ) : Set ℕ) ∧ Bsh ((S ∪ Tr : Finset ℕ) : Set ℕ) Pc := by
  have hB2 : B2 ((S ∪ Tr : Finset ℕ) : Set ℕ) := by
    intro s t hs ht hcs hct hst
    have hhs : ∀ x ∈ s, x ∈ (S : Set ℕ) ∪ (Tr : Set ℕ) := fun x hx => by
      simpa [coe_union] using (hs x hx).1
    have hht : ∀ x ∈ t, x ∈ (S : Set ℕ) ∪ (Tr : Set ℕ) := fun x hx => by
      simpa [coe_union] using (ht x hx).1
    have hlac2 : ∀ h ∈ Tr, 0 < h ∧ (∀ b ∈ (S : Set ℕ), 2 * b < h) ∧
        (∀ h' ∈ Tr, h' < h → 2 * h' < h) := fun h hh => by
      obtain ⟨h0, hb, hh'⟩ := hlac h hh
      exact ⟨h0, fun b hbm => by have := hb b (mem_coe.mp hbm); omega,
        fun h' h'm h'lt => by have := hh' h' h'm h'lt; omega⟩
    obtain ⟨_, hT_eq, hsS, htS, hsum_eq, hcard_eq⟩ :=
      lac_cancel (by norm_num : 1 ≤ 2) hlac2 hhs hht hcs hct hst
    have hS_eq : s.filter (· ∉ Tr) = t.filter (· ∉ Tr) := by
      refine hS _ _ (fun x hx => ⟨hsS x hx, (hs x (Multiset.mem_filter.mp hx).1).2⟩)
        (fun x hx => ⟨htS x hx, (ht x (Multiset.mem_filter.mp hx).1).2⟩)
        ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hcs)
        ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hct) hsum_eq
    rw [← Multiset.filter_add_not (· ∈ Tr) s, ← Multiset.filter_add_not (· ∈ Tr) t, hT_eq, hS_eq]
  refine ⟨hB2, ?_⟩
  intro c c' hcc' c₁ hc₁ c₂ hc₂ c₃ hc₃ c₄ hc₄ hsum
  obtain ⟨hcT, hc'T, hc0, hclt⟩ := hPc (c, c') hcc'
  let Hgt : Finset ℕ := Tr.filter (c' < ·)
  let Ble : Set ℕ := (S : Set ℕ) ∪ {x ∈ (Tr : Set ℕ) | x ≤ c'}
  have hlac_gt : ∀ h ∈ Hgt, 0 < h ∧ (∀ b ∈ Ble, 3 * b < h) ∧
      (∀ h' ∈ Hgt, h' < h → 3 * h' < h) := by
    intro h hh
    have hhT : h ∈ Tr := (mem_filter.mp hh).1
    have hhc' : c' < h := (mem_filter.mp hh).2
    obtain ⟨h0, hbS, hhT'⟩ := hlac h hhT
    refine ⟨h0, fun b hb => ?_, fun h' hh' hlt => ?_⟩
    · rcases hb with hb | ⟨hbT, hbc'⟩
      · have := hbS b (mem_coe.mp hb)
        omega
      · have := hhT' b (mem_coe.mp hbT) (lt_of_le_of_lt hbc' hhc')
        omega
    · have := hhT' h' (mem_filter.mp hh').1 hlt
      omega
  let s : Multiset ℕ := {c₁, c₂, c'}
  let t' : Multiset ℕ := {c₃, c₄, c}
  have mem_BH : ∀ x, x ∈ (S ∪ Tr : Finset ℕ) → x ∈ Ble ∪ (Hgt : Set ℕ) := by
    intro x hx
    rcases mem_union.mp hx with hxS | hxT
    · exact Or.inl (Or.inl (mem_coe.mpr hxS))
    · by_cases hxc' : x ≤ c'
      · exact Or.inl (Or.inr ⟨mem_coe.mpr hxT, hxc'⟩)
      · exact Or.inr (mem_coe.mpr (mem_filter.mpr ⟨hxT, not_le.mp hxc'⟩))
  have hs_mem : ∀ x ∈ s, x ∈ Ble ∪ (Hgt : Set ℕ) := fun x hx => by
    simp only [s, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_BH _ (mem_coe.mp hc₁)
    · exact mem_BH _ (mem_coe.mp hc₂)
    · exact mem_BH _ (mem_union_right _ hc'T)
  have ht'_mem : ∀ x ∈ t', x ∈ Ble ∪ (Hgt : Set ℕ) := fun x hx => by
    simp only [t', Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_BH _ (mem_coe.mp hc₃)
    · exact mem_BH _ (mem_coe.mp hc₄)
    · exact mem_BH _ (mem_union_right _ hcT)
  have hst_sum : s.sum = t'.sum := by
    simp only [s, t', Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    omega
  obtain ⟨_, hHgt_eq, hs0B, ht0B, hs0_sum, hcard_diff⟩ :=
    lac_cancel (by norm_num : 1 ≤ 3) hlac_gt hs_mem ht'_mem (by simp [s]) (by simp [t']) hst_sum
  set s₀ := s.filter (· ∉ Hgt)
  set t'₀ := t'.filter (· ∉ Hgt)
  have hcard_eq : s₀.card = t'₀.card := by
    have hs3 : s.card = 3 := by simp [s]
    have ht3 : t'.card = 3 := by simp [t']
    omega
  have hc's₀ : c' ∈ s₀ := by
    refine Multiset.mem_filter.mpr ⟨by simp [s], ?_⟩
    simp [Hgt]
  have hct'₀ : c ∈ t'₀ := by
    refine Multiset.mem_filter.mpr ⟨by simp [t'], ?_⟩
    simp [Hgt, not_lt.mpr hclt.le]
  have hs₀_le : s₀.card ≤ 3 := (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp [s])
  have hs₀_pos : 1 ≤ s₀.card :=
    Nat.succ_le_of_lt (Multiset.card_pos.mpr fun h => by simp [h] at hc's₀)
  have Ble_sub : Ble ⊆ ((S ∪ Tr : Finset ℕ) : Set ℕ) := by
    intro x hx
    rcases hx with hxS | ⟨hxT, _⟩
    · exact mem_coe.mpr (mem_union_left _ (mem_coe.mp hxS))
    · exact mem_coe.mpr (mem_union_right _ (mem_coe.mp hxT))
  have hs₀_eq : s₀ = t'₀ := by
    interval_cases hm : s₀.card
    · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hm
      have ht'₀_card1 : t'₀.card = 1 := by omega
      obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp ht'₀_card1
      have hac' : a = c' := by
        rw [ha] at hc's₀
        exact (Multiset.mem_singleton.mp hc's₀).symm
      have hbc : b = c := by
        rw [hb] at hct'₀
        exact (Multiset.mem_singleton.mp hct'₀).symm
      subst hac'; subst hbc
      rw [ha, hb] at hs0_sum
      simp only [Multiset.sum_singleton] at hs0_sum
      exact absurd hs0_sum hclt.ne'
    · -- `m = 2`: lacunarity with `H₀ = {c'}` and `r = 2`
      let Blt : Set ℕ := (S : Set ℕ) ∪ {x ∈ (Tr : Set ℕ) | x < c'}
      have hlac_c' : ∀ h ∈ ({c'} : Finset ℕ), 0 < h ∧ (∀ b ∈ Blt, 2 * b < h) ∧
          (∀ h' ∈ ({c'} : Finset ℕ), h' < h → 2 * h' < h) := by
        intro h hh
        rw [mem_singleton.mp hh]
        obtain ⟨hc'0, hbS, hhT'⟩ := hlac c' hc'T
        refine ⟨hc'0, fun b hb => ?_, fun h' hh' hlt => ?_⟩
        · rcases hb with hb | ⟨hbT, hbc'⟩
          · have := hbS b (mem_coe.mp hb); omega
          · have := hhT' b (mem_coe.mp hbT) hbc'; omega
        · rw [mem_singleton.mp hh'] at hlt
          exact absurd hlt (lt_irrefl c')
      have hs₀_Blt : ∀ x ∈ s₀, x ∈ Blt ∪ (({c'} : Finset ℕ) : Set ℕ) := fun x hx => by
        rcases hs0B x hx with hxS | ⟨hxT, hxc'⟩
        · exact Or.inl (Or.inl hxS)
        · rcases eq_or_lt_of_le hxc' with rfl | hlt
          · exact Or.inr (mem_coe.mpr (mem_singleton_self _))
          · exact Or.inl (Or.inr ⟨hxT, hlt⟩)
      have ht'₀_Blt : ∀ x ∈ t'₀, x ∈ Blt ∪ (({c'} : Finset ℕ) : Set ℕ) := fun x hx => by
        rcases ht0B x hx with hxS | ⟨hxT, hxc'⟩
        · exact Or.inl (Or.inl hxS)
        · rcases eq_or_lt_of_le hxc' with rfl | hlt
          · exact Or.inr (mem_coe.mpr (mem_singleton_self _))
          · exact Or.inl (Or.inr ⟨hxT, hlt⟩)
      obtain ⟨hcnt, -, -, -, -, -⟩ :=
        lac_cancel (by norm_num : 1 ≤ 2) hlac_c' hs₀_Blt ht'₀_Blt hm.le
          (by omega) hs0_sum
      have hc't'₀ : c' ∈ t'₀ := by
        rw [← Multiset.count_pos, ← hcnt c' (mem_singleton_self _), Multiset.count_pos]
        exact hc's₀
      have ht'₀_card2 : t'₀.card = 2 := by omega
      obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp ht'₀_card2
      have ht'₀_pair : t'₀ = {c, c'} := by
        have hc_in : c ∈ ({a, b} : Multiset ℕ) := hab ▸ hct'₀
        have hc'_in : c' ∈ ({a, b} : Multiset ℕ) := hab ▸ hc't'₀
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc_in hc'_in
        rw [hab]
        rcases hc_in with rfl | rfl <;> rcases hc'_in with rfl | rfl
        · exact absurd rfl hclt.ne
        · rfl
        · exact (Multiset.cons_swap c c' 0).symm
        · exact absurd rfl hclt.ne
      have hc'_cnt : t'₀.count c' = 1 := by
        rw [ht'₀_pair, Multiset.insert_eq_cons, Multiset.count_cons_of_ne hclt.ne']
        simp
      have hs₀_cnt : s₀.count c' = 1 := (hcnt c' (mem_singleton_self _)).trans hc'_cnt
      obtain ⟨d, e, hde⟩ := Multiset.card_eq_two.mp hm
      have hsum_de : d + e = c + c' := by
        have := hs0_sum
        rw [hde, ht'₀_pair] at this
        simpa [Multiset.insert_eq_cons] using this
      have hc'_in_s : c' ∈ ({d, e} : Multiset ℕ) := hde ▸ hc's₀
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc'_in_s
      rcases hc'_in_s with rfl | rfl
      · have hec : e = c := by omega
        rw [hde, ht'₀_pair, hec]
        exact (Multiset.cons_swap _ _ 0).symm
      · have hdc : d = c := by omega
        rw [hde, ht'₀_pair, hdc]
    · -- `m = 3`: lacunarity with `H₀ = {c'}` and `r = 3`, then `B2` zero deletion
      let Blt : Set ℕ := (S : Set ℕ) ∪ {x ∈ (Tr : Set ℕ) | x < c'}
      have hlac_c' : ∀ h ∈ ({c'} : Finset ℕ), 0 < h ∧ (∀ b ∈ Blt, 3 * b < h) ∧
          (∀ h' ∈ ({c'} : Finset ℕ), h' < h → 3 * h' < h) := by
        intro h hh
        rw [mem_singleton.mp hh]
        obtain ⟨hc'0, hbS, hhT'⟩ := hlac c' hc'T
        refine ⟨hc'0, fun b hb => ?_, fun h' hh' hlt => ?_⟩
        · rcases hb with hb | ⟨hbT, hbc'⟩
          · have := hbS b (mem_coe.mp hb); omega
          · have := hhT' b (mem_coe.mp hbT) hbc'; omega
        · rw [mem_singleton.mp hh'] at hlt
          exact absurd hlt (lt_irrefl c')
      have hs₀_Blt : ∀ x ∈ s₀, x ∈ Blt ∪ (({c'} : Finset ℕ) : Set ℕ) := fun x hx => by
        rcases hs0B x hx with hxS | ⟨hxT, hxc'⟩
        · exact Or.inl (Or.inl hxS)
        · rcases eq_or_lt_of_le hxc' with rfl | hlt
          · exact Or.inr (mem_coe.mpr (mem_singleton_self _))
          · exact Or.inl (Or.inr ⟨hxT, hlt⟩)
      have ht'₀_Blt : ∀ x ∈ t'₀, x ∈ Blt ∪ (({c'} : Finset ℕ) : Set ℕ) := fun x hx => by
        rcases ht0B x hx with hxS | ⟨hxT, hxc'⟩
        · exact Or.inl (Or.inl hxS)
        · rcases eq_or_lt_of_le hxc' with rfl | hlt
          · exact Or.inr (mem_coe.mpr (mem_singleton_self _))
          · exact Or.inl (Or.inr ⟨hxT, hlt⟩)
      obtain ⟨hcnt, -, -, -, -, -⟩ :=
        lac_cancel (by norm_num : 1 ≤ 3) hlac_c' hs₀_Blt ht'₀_Blt hm.le
          (by omega) hs0_sum
      have hc't'₀ : c' ∈ t'₀ := by
        rw [← Multiset.count_pos, ← hcnt c' (mem_singleton_self _), Multiset.count_pos]
        exact hc's₀
      let s₁ := s₀.erase c'
      let t'₁ := t'₀.erase c'
      have ht'₀_3 : t'₀.card = 3 := by omega
      have hs₁_card : s₁.card = 2 := by
        change (s₀.erase c').card = 2
        rw [Multiset.card_erase_of_mem hc's₀, hm]; rfl
      have ht'₁_card : t'₁.card = 2 := by
        change (t'₀.erase c').card = 2
        rw [Multiset.card_erase_of_mem hc't'₀, ht'₀_3]; rfl
      have hs₁_sum : s₁.sum = t'₁.sum := by
        have e1 : c' + s₁.sum = s₀.sum := by
          simpa using congrArg Multiset.sum (Multiset.cons_erase hc's₀)
        have e2 : c' + t'₁.sum = t'₀.sum := by
          simpa using congrArg Multiset.sum (Multiset.cons_erase hc't'₀)
        omega
      have hnz : s₁.filter (· ≠ 0) = t'₁.filter (· ≠ 0) :=
        b2_zero_del hB2
          (fun x hx => Ble_sub (hs0B x (Multiset.erase_subset _ _ hx)))
          (fun x hx => Ble_sub (ht0B x (Multiset.erase_subset _ _ hx)))
          hs₁_card.le ht'₁_card.le hs₁_sum
      have h0_eq : s₁.count 0 = t'₁.count 0 := by
        have e1 := congrArg Multiset.card (Multiset.filter_add_not (· = 0) s₁)
        have e2 := congrArg Multiset.card (Multiset.filter_add_not (· = 0) t'₁)
        rw [Multiset.card_add, Multiset.filter_eq', Multiset.card_replicate] at e1 e2
        have hne : s₁.filter (fun x => ¬ x = 0) = t'₁.filter (fun x => ¬ x = 0) := by
          simpa only [ne_eq] using hnz
        rw [hne] at e1
        omega
      have hs₁_eq : s₁ = t'₁ := by
        ext x
        by_cases hx0 : x = 0
        · subst hx0; exact h0_eq
        · have h := congrArg (fun m : Multiset ℕ => m.count x) hnz
          simpa [Multiset.count_filter, hx0] using h
      rw [← Multiset.cons_erase hc's₀, ← Multiset.cons_erase hc't'₀]
      exact congrArg (Multiset.cons c') hs₁_eq
  show s = t'
  rw [← Multiset.filter_add_not (· ∈ Hgt) s, ← Multiset.filter_add_not (· ∈ Hgt) t', hHgt_eq]
  exact congrArg (fun m => t'.filter (· ∈ Hgt) + m) hs₀_eq

/-- Lemma `lem:tr`: existence of translators with `B2` and `Bsh`. -/
theorem exists_translators (S : Finset ℕ) (hS : B2 (S : Set ℕ))
    {q : ℕ} (hq : 1 ≤ q) (M : ℕ) (R : Finset ℕ) (hR : ∀ r ∈ R, r < q) :
    ∃ (Tr : Finset ℕ) (Pc : Finset (ℕ × ℕ)),
      Tr.card ≤ 2 * R.card ∧ Pc.card ≤ R.card ∧
      (∀ x ∈ Tr, M < x ∧ x % q ∈ R) ∧
      (∀ r ∈ R, ∃ c ∈ Tr, ∃ c' ∈ Tr, 0 < c ∧ c < c' ∧ c % q = r ∧ c' % q = r ∧ (c, c') ∈ Pc) ∧
      (∀ p ∈ Pc, p.1 ∈ Tr ∧ p.2 ∈ Tr ∧ 0 < p.1 ∧ p.1 < p.2) ∧
      B2 ((S ∪ Tr : Finset ℕ) : Set ℕ) ∧
      Bsh ((S ∪ Tr : Finset ℕ) : Set ℕ) (Pc : Set (ℕ × ℕ)) := by
  classical
  have build : ∃ (Tr : Finset ℕ) (Pc : Finset (ℕ × ℕ)),
      Tr.card ≤ 2 * R.card ∧ Pc.card ≤ R.card ∧
      (∀ x ∈ Tr, M < x ∧ x % q ∈ R) ∧
      (∀ r ∈ R, ∃ c ∈ Tr, ∃ c' ∈ Tr, 0 < c ∧ c < c' ∧ c % q = r ∧ c' % q = r ∧ (c, c') ∈ Pc) ∧
      (∀ p ∈ Pc, p.1 ∈ Tr ∧ p.2 ∈ Tr ∧ 0 < p.1 ∧ p.1 < p.2) ∧
      (∀ x ∈ Tr, 0 < x ∧ (∀ y ∈ S, 5 * y < x) ∧ (∀ y ∈ Tr, y < x → 5 * y < x)) := by
    induction R using Finset.induction_on with
    | empty =>
      exact ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp⟩
    | insert r R' hr ih =>
      have hR' : ∀ r' ∈ R', r' < q := fun r' hr' => hR r' (mem_insert_of_mem hr')
      obtain ⟨Tr, Pc, hTcard, hPcard, hTM, hTrR, hPcT, hlac⟩ := ih hR'
      have hrq : r < q := hR r (mem_insert_self r R')
      have add_one : ∀ T : Finset ℕ,
          ∃ x, M < x ∧ x % q = r ∧ 0 < x ∧ ∀ y ∈ S ∪ T, 5 * y < x := by
        intro T
        let mx := (S ∪ T).sup id
        refine ⟨r + q * (M + 5 * mx + 1), ?_, ?_, ?_, ?_⟩
        · have hqL : M + 5 * mx + 1 ≤ q * (M + 5 * mx + 1) := Nat.le_mul_of_pos_left _ hq
          omega
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrq]
        · have hqL : M + 5 * mx + 1 ≤ q * (M + 5 * mx + 1) := Nat.le_mul_of_pos_left _ hq
          omega
        · intro y hy
          have hle : y ≤ mx := le_sup (f := id) hy
          have hqL : M + 5 * mx + 1 ≤ q * (M + 5 * mx + 1) := Nat.le_mul_of_pos_left _ hq
          omega
      obtain ⟨c, hcM, hcr, hc0, hcS⟩ := add_one Tr
      obtain ⟨c', hc'M, hc'r, hc'0, hc'S⟩ := add_one (insert c Tr)
      have hcc' : c < c' := by
        have h5 : 5 * c < c' := hc'S c (mem_union_right _ (mem_insert_self _ _))
        omega
      refine ⟨insert c' (insert c Tr), insert (c, c') Pc, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h1 := card_insert_le c' (insert c Tr)
        have h2 := card_insert_le c Tr
        rw [card_insert_of_notMem hr]
        omega
      · have h1 := card_insert_le (c, c') Pc
        rw [card_insert_of_notMem hr]
        omega
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact ⟨hc'M, hc'r ▸ mem_insert_self _ _⟩
        · rcases mem_insert.mp hx with rfl | hx
          · exact ⟨hcM, hcr ▸ mem_insert_self _ _⟩
          · exact ⟨(hTM x hx).1, mem_insert_of_mem (hTM x hx).2⟩
      · intro r' hr'
        rcases mem_insert.mp hr' with rfl | hr'
        · exact ⟨c, mem_insert_of_mem (mem_insert_self _ _), c', mem_insert_self _ _,
            hc0, hcc', hcr, hc'r, mem_insert_self _ _⟩
        · obtain ⟨d, hd, d', hd', hd0, hdd', hdr, hd'r, hdPc⟩ := hTrR r' hr'
          exact ⟨d, mem_insert_of_mem (mem_insert_of_mem hd),
            d', mem_insert_of_mem (mem_insert_of_mem hd'),
            hd0, hdd', hdr, hd'r, mem_insert_of_mem hdPc⟩
      · intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · exact ⟨mem_insert_of_mem (mem_insert_self _ _), mem_insert_self _ _, hc0, hcc'⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hPcT p hp
          exact ⟨mem_insert_of_mem (mem_insert_of_mem h1),
            mem_insert_of_mem (mem_insert_of_mem h2), h3, h4⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · refine ⟨hc'0, fun y hy => hc'S y (mem_union_left _ hy), fun y hy hlt => ?_⟩
          rcases mem_insert.mp hy with rfl | hy
          · exact absurd rfl hlt.ne
          · rcases mem_insert.mp hy with rfl | hy
            · exact hc'S y (mem_union_right _ (mem_insert_self _ _))
            · exact hc'S y (mem_union_right _ (mem_insert_of_mem hy))
        · rcases mem_insert.mp hx with rfl | hx
          · refine ⟨hc0, fun y hy => hcS y (mem_union_left _ hy), fun y hy hlt => ?_⟩
            rcases mem_insert.mp hy with rfl | hy
            · exfalso; omega
            · rcases mem_insert.mp hy with rfl | hy
              · exact absurd rfl hlt.ne
              · exact hcS y (mem_union_right _ hy)
          · obtain ⟨hx0, hxS, hxT⟩ := hlac x hx
            have hxc : x < c := by
              have h5 : 5 * x < c := hcS x (mem_union_right _ hx)
              omega
            refine ⟨hx0, hxS, fun y hy hlt => ?_⟩
            rcases mem_insert.mp hy with rfl | hy
            · exfalso; omega
            · rcases mem_insert.mp hy with rfl | hy
              · exfalso; omega
              · exact hxT y hy hlt
  obtain ⟨Tr, Pc, h1, h2, h3, h4, h5, h6⟩ := build
  obtain ⟨hB2, hBsh⟩ := bsh_of_lac_translators hS h6 h5
  exact ⟨Tr, Pc, h1, h2, h3, h4, h5, hB2, hBsh⟩

/-! ## Allowed quotients and Lemma `lem:allowed` -/

/-- `z` is allowed when `Q * z ≢ b' [MOD Q']`. -/
abbrev Allowed (Q Q' b' z : ℕ) : Prop := ¬ Q * z ≡ b' [MOD Q']

private lemma modEq_dvd_sub {Q Q' x y : ℕ} (hcop : Nat.Coprime Q Q') (h : Q * x ≡ Q * y [MOD Q']) :
    (Q' : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
  have h1 : x ≡ y [MOD Q'] := Nat.ModEq.cancel_left_of_coprime hcop.symm h
  exact Nat.modEq_iff_dvd.mp h1.symm

/-- Lemma `lem:allowed` (a) for real intervals `(x, y]` with `0 ≤ x < y`. -/
theorem allowed_class_card_real {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    {Q' : ℕ} (hQ' : 1 ≤ Q') (t₀ : ℕ) :
    (#((Ioc ⌊x⌋₊ ⌊y⌋₊).filter fun t : ℕ => t ≡ t₀ [MOD Q']) : ℝ) ≤
      (y - x) / (Q' : ℝ) + 1 := by
  let S : Finset ℕ := (Ioc ⌊x⌋₊ ⌊y⌋₊).filter fun t : ℕ => t ≡ t₀ [MOD Q']
  rcases S.eq_empty_or_nonempty with h0 | hSne
  · show (#S : ℝ) ≤ (y - x) / (Q' : ℝ) + 1
    rw [h0, card_empty, Nat.cast_zero]
    positivity
  · let a₁ := S.min' hSne
    let aₘ := S.max' hSne
    have ha₁_mem : a₁ ∈ S := min'_mem S hSne
    have haₘ_mem : aₘ ∈ S := max'_mem S hSne
    have ha₁_Ioc : a₁ ∈ Ioc ⌊x⌋₊ ⌊y⌋₊ := (mem_filter.mp ha₁_mem).1
    have haₘ_Ioc : aₘ ∈ Ioc ⌊x⌋₊ ⌊y⌋₊ := (mem_filter.mp haₘ_mem).1
    have ha₁_mod : a₁ ≡ t₀ [MOD Q'] := (mem_filter.mp ha₁_mem).2
    have hcard_le : #S ≤ (aₘ - a₁) / Q' + 1 := by
      refine (card_le_card_of_injOn (t := range ((aₘ - a₁) / Q' + 1))
        (fun t => (t - a₁) / Q') ?_ ?_).trans_eq (card_range _)
      · intro t ht
        have htS : t ∈ S := mem_coe.mp ht
        have hle_m : t ≤ aₘ := le_max' S t htS
        refine mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ?_)))
        omega
      · intro t ht t' ht' heq
        have htS : t ∈ S := mem_coe.mp ht
        have ht'S : t' ∈ S := mem_coe.mp ht'
        have ha₁t : a₁ ≤ t := min'_le S t htS
        have ha₁t' : a₁ ≤ t' := min'_le S t' ht'S
        have hd : Q' ∣ t - a₁ :=
          (Nat.modEq_iff_dvd' ha₁t).mp (ha₁_mod.trans (mem_filter.mp htS).2.symm)
        have hd' : Q' ∣ t' - a₁ :=
          (Nat.modEq_iff_dvd' ha₁t').mp (ha₁_mod.trans (mem_filter.mp ht'S).2.symm)
        have e : t - a₁ = Q' * ((t - a₁) / Q') := (Nat.mul_div_cancel' hd).symm
        have e' : t' - a₁ = Q' * ((t' - a₁) / Q') := (Nat.mul_div_cancel' hd').symm
        have heq' : (t - a₁) / Q' = (t' - a₁) / Q' := heq
        have hsub : t - a₁ = t' - a₁ := by rw [e, heq', ← e']
        omega
    have ha₁_le_aₘ : a₁ ≤ aₘ := min'_le S aₘ haₘ_mem
    have hx_lt_a₁ : x < (a₁ : ℝ) := (Nat.floor_lt hx).mp (mem_Ioc.mp ha₁_Ioc).1
    have haₘ_le_y : (aₘ : ℝ) ≤ y :=
      (Nat.le_floor_iff (hx.trans hxy.le)).mp (mem_Ioc.mp haₘ_Ioc).2
    have hdiff_lt : ((aₘ - a₁ : ℕ) : ℝ) < y - x := by
      rw [Nat.cast_sub ha₁_le_aₘ]
      linarith
    have hQ'_pos : (0 : ℝ) < (Q' : ℝ) := by exact_mod_cast hQ'
    have hdiv_le : (((aₘ - a₁) / Q' : ℕ) : ℝ) ≤ ((aₘ - a₁ : ℕ) : ℝ) / (Q' : ℝ) :=
      Nat.cast_div_le
    have hdiv_lt : ((aₘ - a₁ : ℕ) : ℝ) / (Q' : ℝ) < (y - x) / (Q' : ℝ) :=
      div_lt_div_of_pos_right hdiff_lt hQ'_pos
    have hS_real : (#S : ℝ) ≤ (((aₘ - a₁) / Q' : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith

/-- Lemma `lem:allowed` (a) for natural-number intervals `(a, b]`. -/
lemma allowed_class_card_nat (a b q' : ℕ) (hq : 0 < q') (t₀ : ℕ) :
    #((Ioc a b).filter fun t : ℕ => t ≡ t₀ [MOD q']) ≤ (b - a) / q' + 1 := by
  refine (card_le_card_of_injOn (t := range ((b - a) / q' + 1))
    (fun t => (t - (a + 1)) / q') ?_ ?_).trans_eq (card_range _)
  · intro t ht
    obtain ⟨h1, -⟩ := mem_filter.mp (mem_coe.mp ht)
    obtain ⟨h2, h3⟩ := mem_Ioc.mp h1
    refine mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ?_)))
    omega
  · intro t ht t' ht' heq
    obtain ⟨h1, h4⟩ := mem_filter.mp (mem_coe.mp ht)
    obtain ⟨h1', h4'⟩ := mem_filter.mp (mem_coe.mp ht')
    obtain ⟨h2, h3⟩ := mem_Ioc.mp h1
    obtain ⟨h2', h3'⟩ := mem_Ioc.mp h1'
    have hmod : t ≡ t' [MOD q'] := h4.trans h4'.symm
    obtain ⟨k, hk⟩ : (q' : ℤ) ∣ (t : ℤ) - (t' : ℤ) := Nat.modEq_iff_dvd.mp hmod.symm
    have heq' : (t - (a + 1)) / q' = (t' - (a + 1)) / q' := heq
    have e1 := Nat.div_add_mod (t - (a + 1)) q'
    have e2 := Nat.div_add_mod (t' - (a + 1)) q'
    have m1 := Nat.mod_lt (t - (a + 1)) hq
    have m2 := Nat.mod_lt (t' - (a + 1)) hq
    rw [heq'] at e1
    have hlt1 : (t : ℤ) - (t' : ℤ) < (q' : ℤ) := by omega
    have hlt2 : -(q' : ℤ) < (t : ℤ) - (t' : ℤ) := by omega
    have hq0 : (0 : ℤ) < (q' : ℤ) := by exact_mod_cast hq
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with h | h | h
      · exfalso
        have : (q' : ℤ) * k ≤ (q' : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) hq0.le
        linarith
      · exact h
      · exfalso
        have : (q' : ℤ) * 1 ≤ (q' : ℤ) * k := mul_le_mul_of_nonneg_left (by omega) hq0.le
        linarith
    rw [hk0, mul_zero] at hk
    have : (t : ℤ) = (t' : ℤ) := by linarith
    exact_mod_cast this

/-- Lemma `lem:allowed` (b), real intervals: when `0 ≤ x` and `8 ≤ y - x`, `(x, y]` contains
at least `(y - x) / 2` allowed integers. -/
theorem allowed_density_real {x y : ℝ} (hx : 0 ≤ x) (hxy : 8 ≤ y - x)
    {Q Q' b' : ℕ} (hcop : Nat.Coprime Q Q') (hQ' : 1024 ≤ Q') :
    (y - x) / 2 ≤ (#((Ioc ⌊x⌋₊ ⌊y⌋₊).filter (Allowed Q Q' b')) : ℝ) := by
  let I := Ioc ⌊x⌋₊ ⌊y⌋₊
  let S := I.filter (Allowed Q Q' b')
  let F := I \ S
  have hF_bound : (#F : ℝ) ≤ (y - x) / (Q' : ℝ) + 1 := by
    rcases F.eq_empty_or_nonempty with h0 | ⟨t₀, ht₀⟩
    · show (#F : ℝ) ≤ (y - x) / (Q' : ℝ) + 1
      rw [h0, card_empty, Nat.cast_zero]
      have hQ'pos : (0 : ℝ) < (Q' : ℝ) := by positivity
      have : 0 < y - x := by linarith
      positivity
    · have ht₀F : ∀ t ∈ F, t ≡ t₀ [MOD Q'] := fun t ht => by
        have hforb : ∀ z ∈ F, Q * z ≡ b' [MOD Q'] := fun z hz => by
          obtain ⟨hzI, hzS⟩ := mem_sdiff.mp hz
          by_contra hne
          exact hzS (mem_filter.mpr ⟨hzI, hne⟩)
        exact Nat.ModEq.cancel_left_of_coprime hcop.symm ((hforb t ht).trans (hforb t₀ ht₀).symm)
      have hsub : F ⊆ I.filter fun t : ℕ => t ≡ t₀ [MOD Q'] := fun t ht =>
        mem_filter.mpr ⟨(mem_sdiff.mp ht).1, ht₀F t ht⟩
      have hle : (#F : ℝ) ≤ (#(I.filter fun t : ℕ => t ≡ t₀ [MOD Q']) : ℝ) := by
        exact_mod_cast card_le_card hsub
      exact hle.trans (allowed_class_card_real hx (by linarith) (by omega) t₀)
  have hF_1024 : (#F : ℝ) ≤ (y - x) / 1024 + 1 := by
    have hQ'r : (1024 : ℝ) ≤ (Q' : ℝ) := by exact_mod_cast hQ'
    have h1 : (y - x) / (Q' : ℝ) ≤ (y - x) / 1024 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hQ'r
    linarith
  have hS_sub : S ⊆ I := filter_subset _ _
  have hc : #F + #S = #I := by
    rw [show F = I \ S from rfl, card_sdiff_add_card_eq_card hS_sub]
  have hI_card : #I = ⌊y⌋₊ - ⌊x⌋₊ := Nat.card_Ioc _ _
  have hfx_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hy_lt_fy : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have hfl_le : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono (by linarith)
  have hI_real : (y - x) - 1 < (#I : ℝ) := by
    rw [hI_card, Nat.cast_sub hfl_le]
    linarith
  have hSF_real : (#F : ℝ) + (#S : ℝ) = (#I : ℝ) := by exact_mod_cast hc
  linarith

/-- Lemma `lem:allowed` (b), natural-number intervals: when `4 ≤ b - a`, `(a, b]` contains at least
`(b - a) / 2` allowed integers (expressed as `b - a ≤ 2 * #S`). -/
theorem allowed_density_nat {a b Q Q' b' : ℕ} (hab : 4 ≤ b - a)
    (hcop : Nat.Coprime Q Q') (hQ' : 1024 ≤ Q') :
    b - a ≤ 2 * #((Ioc a b).filter (Allowed Q Q' b')) := by
  let I := Ioc a b
  let S := I.filter (Allowed Q Q' b')
  have hcompl : #(I \ S) ≤ (b - a) / Q' + 1 := by
    rcases (I \ S).eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
    · rw [h0]; simp
    · refine (card_le_card fun z hz => ?_).trans (allowed_class_card_nat a b Q' (by omega) z₀)
      have key : ∀ x ∈ I \ S, Q * x ≡ b' [MOD Q'] := fun x hx => by
        obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
        by_contra hne
        exact h2 (mem_filter.mpr ⟨h1, hne⟩)
      exact mem_filter.mpr ⟨(mem_sdiff.mp hz).1,
        Nat.ModEq.cancel_left_of_coprime hcop.symm ((key z hz).trans (key z₀ hz₀).symm)⟩
  have hsub : S ⊆ I := filter_subset _ _
  have hc : #(I \ S) + #S = b - a := by
    rw [card_sdiff_add_card_eq_card hsub, Nat.card_Ioc]
  have hdiv : (b - a) / Q' ≤ (b - a) / 1024 := Nat.div_le_div_left hQ' (by norm_num)
  change b - a ≤ 2 * #S
  omega

/-- Lemma `lem:allowed` (b), integer intervals: when `0 ≤ x` and `4 ≤ y - x`, `(x, y]` contains
at least `(y - x) / 2` allowed integers. -/
theorem allowed_density_int {x y : ℤ} (hx : 0 ≤ x) (hxy : 4 ≤ y - x)
    {Q Q' b' : ℕ} (hcop : Nat.Coprime Q Q') (hQ' : 1024 ≤ Q') :
    y - x ≤ 2 * (#((Ioc x.toNat y.toNat).filter (Allowed Q Q' b')) : ℤ) := by
  have hy : 0 ≤ y := by omega
  have hnat : 4 ≤ y.toNat - x.toNat := by omega
  have h := allowed_density_nat hnat hcop hQ' (Q := Q) (b' := b')
  omega

end Erdos881Low

end
