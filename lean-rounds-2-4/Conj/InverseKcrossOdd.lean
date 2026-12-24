-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# Inverse `k`-cross on an empty strip, `k` odd

Conjecture `conj:k_odd` of Liang and Li, *A Weak Solution of Inverse Treblecross*
(arXiv:2604.16759v2, Section 5.3), for every `k = 2m+1` with `m ≥ 1`.

A position on a strip of `a` cells is the finite set `S` of occupied cells. A move occupies an
empty cell without creating `k` consecutive occupied cells; a player with no move loses.
`sg k a S` is the Sprague–Grundy value.
-/

open Finset

namespace InverseKcrossOdd

/-- No `k` consecutive cells are all occupied. -/
def NoRun (k : ℕ) (S : Finset ℕ) : Prop := ∀ t, ∃ i < k, t + i ∉ S

open Classical in
/-- Cells that may legally be played from `S` on a strip of `a` cells. -/
noncomputable def moves (k a : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range a).filter fun c => c ∉ S ∧ NoRun k (insert c S)

/-- Minimum excluded natural number. -/
noncomputable def mex (A : Finset ℕ) : ℕ := sInf {n | n ∉ A}

/-- Sprague–Grundy value of the position `S` of Inverse `k`-cross on `a` cells. -/
noncomputable def sg (k a : ℕ) (S : Finset ℕ) : ℕ :=
  mex ((moves k a S).attach.image fun c => sg k a (insert c.1 S))
termination_by (range a \ S).card
decreasing_by
  have hc := c.2
  simp only [moves, mem_filter, mem_range] at hc
  apply card_lt_card
  refine ⟨fun x hx => ?_, fun h => ?_⟩
  · simp only [mem_sdiff, mem_insert, not_or] at hx ⊢
    exact ⟨hx.1, hx.2.2⟩
  · have := h (mem_sdiff.2 ⟨mem_range.2 hc.1, hc.2.1⟩)
    simp at this

/-- Number of cells left empty at the end of the game from the empty strip. -/
def dead (m a : ℕ) : ℕ := 2 * (a / (3 * m + 2)) + if a % (3 * m + 2) ≤ 2 * m then 0 else 1

theorem mex_notMem (A : Finset ℕ) : mex A ∉ A := by
  have : ({n | n ∉ A} : Set ℕ).Nonempty := Infinite.exists_notMem_finset A
  exact Nat.sInf_mem this

theorem mex_le {A : Finset ℕ} {n : ℕ} (h : n ∉ A) : mex A ≤ n := Nat.sInf_le h

theorem sg_eq (k a : ℕ) (S : Finset ℕ) :
    sg k a S = mex ((moves k a S).image fun c => sg k a (insert c S)) := by
  rw [sg]
  congr 1
  ext x
  simp

theorem mem_moves {k a c : ℕ} {S : Finset ℕ} :
    c ∈ moves k a S ↔ c < a ∧ c ∉ S ∧ NoRun k (insert c S) := by
  simp [moves]

theorem sg_ne {k a c : ℕ} {S : Finset ℕ} (h : c ∈ moves k a S) :
    sg k a S ≠ sg k a (insert c S) := by
  intro e
  have := mex_notMem ((moves k a S).image fun c => sg k a (insert c S))
  rw [← sg_eq, e] at this
  exact this (mem_image_of_mem _ h)

theorem sg_terminal {k a : ℕ} {S : Finset ℕ} (h : moves k a S = ∅) : sg k a S = 0 := by
  rw [sg_eq, h]
  exact Nat.le_zero.1 (mex_le (by simp))

/-- The zone of `m` cells starting at `u`. -/
def Z (m u : ℕ) : Finset ℕ := Ico u (u + m)

/-- The `m+1` cells on each side of the zone at `u`. -/
def O (m u : ℕ) : Finset ℕ := Ico (u - (m + 1)) u ∪ Ico (u + m) (u + 2 * m + 1)

/-- The zone is full, or at least as many cells are occupied inside it as beside it (up to `e`). -/
def Ok (m u e : ℕ) (Q : Finset ℕ) : Prop :=
  Z m u ⊆ Q ∨ (Q ∩ O m u).card ≤ (Q ∩ Z m u).card + e

theorem zone_legal {m u x : ℕ} {Q : Finset ℕ} (hQ : NoRun (2 * m + 1) Q)
    (hw : Ok m u 1 Q) (hx : x ∈ Z m u) (hxQ : x ∉ Q) : NoRun (2 * m + 1) (insert x Q) := by
  have hw : (Q ∩ O m u).card ≤ (Q ∩ Z m u).card + 1 := hw.resolve_left fun h => hxQ (h hx)
  have hxu : u ≤ x ∧ x < u + m := by simpa [Z] using hx
  have hz : (Q ∩ Z m u).card ≤ m - 1 := by
    have : Q ∩ Z m u ⊆ (Z m u).erase x := fun y hy => by
      rw [mem_inter] at hy
      exact mem_erase.2 ⟨fun e => hxQ (e ▸ hy.1), hy.2⟩
    have := card_le_card this
    rw [card_erase_of_mem hx] at this
    simpa [Z] using this
  intro t
  by_contra hcon
  push Not at hcon
  have hrun : ∀ y, t ≤ y → y ≤ t + 2 * m → y ≠ x → y ∈ Q := fun y h1 h2 h3 => by
    have := hcon (y - t) (by omega)
    rw [show t + (y - t) = y by omega] at this
    exact (mem_insert.1 this).resolve_left h3
  have hxt : t ≤ x ∧ x ≤ t + 2 * m := by
    by_contra h
    obtain ⟨i, hi, hiQ⟩ := hQ t
    exact hiQ (hrun _ (by omega) (by omega) (by omega))
  by_cases hl : t + (m + 1) < u
  · have : Ico (u - (m + 1)) u ⊆ Q ∩ O m u := fun y hy => by
      have hy' := mem_Ico.1 hy
      exact mem_inter.2 ⟨hrun y (by omega) (by omega) (by omega), mem_union_left _ hy⟩
    have := card_le_card this
    rw [Nat.card_Ico] at this
    omega
  by_cases hr : u + 2 * m + 1 ≤ t + 2 * m
  · have : Ico (u + m) (u + 2 * m + 1) ⊆ Q ∩ O m u := fun y hy => by
      have hy' := mem_Ico.1 hy
      exact mem_inter.2 ⟨hrun y (by omega) (by omega) (by omega), mem_union_right _ hy⟩
    have := card_le_card this
    rw [Nat.card_Ico] at this
    omega
  · have : (Ico t (t + 2 * m + 1)).erase x ⊆ (Q ∩ O m u) ∪ (Q ∩ Z m u) := fun y hy => by
      have hy' := mem_erase.1 hy
      have hy2 := mem_Ico.1 hy'.2
      have hyQ := hrun y (by omega) (by omega) hy'.1
      simp only [mem_union, mem_inter, O, Z, mem_Ico]
      by_cases y < u
      · left; exact ⟨hyQ, by omega⟩
      by_cases y < u + m
      · right; exact ⟨hyQ, by omega⟩
      · left; exact ⟨hyQ, by omega⟩
    have h1 := (card_le_card this).trans (card_union_le _ _)
    rw [card_erase_of_mem (mem_Ico.2 (by omega)), Nat.card_Ico] at h1
    omega

theorem Ok.insert_notMem {m u e x : ℕ} {Q : Finset ℕ} (h : Ok m u e Q) (hx : x ∉ O m u) :
    Ok m u e (insert x Q) := by
  rcases h with h | h
  · exact Or.inl (h.trans (subset_insert _ _))
  · right
    rw [insert_inter_of_notMem hx]
    exact h.trans (Nat.add_le_add_right
      (card_le_card (inter_subset_inter_right (subset_insert _ _))) _)

theorem Ok.insert_zone {m u x : ℕ} {Q : Finset ℕ} (h : Ok m u 1 Q) (hx : x ∈ Z m u)
    (hxQ : x ∉ Q) : Ok m u 0 (insert x Q) := by
  have h := h.resolve_left fun h => hxQ (h hx)
  right
  have hxO : x ∉ O m u := by
    simp only [Z, O, mem_Ico, mem_union] at hx ⊢
    omega
  rw [insert_inter_of_notMem hxO, insert_inter_of_mem hx, card_insert_of_notMem (by simp [hxQ])]
  omega

theorem Ok.insert_any {m u x : ℕ} {Q : Finset ℕ} (h : Ok m u 0 Q) : Ok m u 1 (insert x Q) := by
  by_cases hx : x ∈ O m u
  · rcases h with h | h
    · exact Or.inl (h.trans (subset_insert _ _))
    · right
      rw [insert_inter_of_mem hx]
      have h1 := card_insert_le x (Q ∩ O m u)
      have h2 : (Q ∩ Z m u).card ≤ (insert x Q ∩ Z m u).card :=
        card_le_card (inter_subset_inter_right (subset_insert _ _))
      omega
  · rcases h.insert_notMem hx with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)

section Strategy

variable {m a z D : ℕ} {st : ℕ → ℕ}

/-- The reply (or free move): some legal move restores the balance in every zone. -/
theorem reply (hsep : ∀ i j, i < j → st i + (3 * m + 2) ≤ st j) (hin : ∀ j < z, st j + m ≤ a)
    {Q : Finset ℕ} (hQ : NoRun (2 * m + 1) Q) (hw : ∀ j < z, Ok m (st j) 1 Q) (j₀ : ℕ)
    (hs : ∀ j < z, j ≠ j₀ → Ok m (st j) 0 Q) (hne : (moves (2 * m + 1) a Q).Nonempty) :
    ∃ d ∈ moves (2 * m + 1) a Q, ∀ j < z, Ok m (st j) 0 (insert d Q) := by
  have key : ∀ j₁ < z, ¬ Z m (st j₁) ⊆ Q → (∀ j < z, j ≠ j₁ → Ok m (st j) 0 Q) →
      ∃ d ∈ moves (2 * m + 1) a Q, ∀ j < z, Ok m (st j) 0 (insert d Q) := by
    intro j₁ hj₁ hnf hs
    obtain ⟨x, hx, hxQ⟩ := not_subset.1 hnf
    have hx' : st j₁ ≤ x ∧ x < st j₁ + m := by simpa [Z] using hx
    have := hin j₁ hj₁
    refine ⟨x, mem_moves.2 ⟨by omega, hxQ, zone_legal hQ (hw _ hj₁) hx hxQ⟩, fun j hj => ?_⟩
    by_cases e : j = j₁
    · subst e
      exact (hw _ hj).insert_zone hx hxQ
    · refine (hs j hj e).insert_notMem ?_
      simp only [O, mem_union, mem_Ico]
      rcases Nat.lt_or_gt_of_ne e with h | h
      · have := hsep _ _ h
        omega
      · have := hsep _ _ h
        omega
  by_cases h0 : j₀ < z ∧ ¬ Z m (st j₀) ⊆ Q
  · exact key j₀ h0.1 h0.2 hs
  by_cases h1 : ∃ j < z, ¬ Z m (st j) ⊆ Q
  · obtain ⟨j₁, hj₁, hnf⟩ := h1
    refine key j₁ hj₁ hnf fun j hj _ => ?_
    by_cases e : j = j₀
    · subst e
      exact Or.inl (by_contra fun h => h0 ⟨hj, h⟩)
    · exact hs j hj e
  · push Not at h1
    obtain ⟨d, hd⟩ := hne
    exact ⟨d, hd, fun j hj => Or.inl ((h1 j hj).trans (subset_insert _ _))⟩

theorem full_of_terminal (hin : ∀ j < z, st j + m ≤ a)
    {Q : Finset ℕ} (hQ : NoRun (2 * m + 1) Q) (hw : ∀ j < z, Ok m (st j) 1 Q)
    (ht : moves (2 * m + 1) a Q = ∅) : ∀ j < z, Z m (st j) ⊆ Q := by
  intro j hj x hx
  by_contra hxQ
  have hx' : st j ≤ x ∧ x < st j + m := by simpa [Z] using hx
  have := hin j hj
  have : x ∈ moves (2 * m + 1) a Q :=
    mem_moves.2 ⟨by omega, hxQ, zone_legal hQ (hw j hj) hx hxQ⟩
  simp [ht] at this

/-- If full zones force exactly `D` empty cells at the end, a balanced position has the Grundy
value given by the parity of the number of moves left. -/
theorem sg_balanced (hsep : ∀ i j, i < j → st i + (3 * m + 2) ≤ st j)
    (hin : ∀ j < z, st j + m ≤ a)
    (hcount : ∀ Q ⊆ range a, NoRun (2 * m + 1) Q → (∀ j < z, Z m (st j) ⊆ Q) →
      moves (2 * m + 1) a Q = ∅ → Q.card + D = a) :
    ∀ n, ∀ S ⊆ range a, NoRun (2 * m + 1) S → (∀ j < z, Ok m (st j) 0 S) →
      (range a \ S).card = n → sg (2 * m + 1) a S = (a + D + S.card) % 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS hR hs hn
  have hw : ∀ j < z, Ok m (st j) 1 S := fun j hj => (hs j hj).imp id fun h => by omega
  have step : ∀ {T : Finset ℕ} {c}, T ⊆ range a → c ∈ moves (2 * m + 1) a T →
      insert c T ⊆ range a ∧ (range a \ insert c T).card < (range a \ T).card ∧
        (insert c T).card = T.card + 1 := by
    intro T c hT hc
    obtain ⟨h1, h2, -⟩ := mem_moves.1 hc
    have hsub : insert c T ⊆ range a := insert_subset (mem_range.2 h1) hT
    have hcard := card_insert_of_notMem h2
    refine ⟨hsub, ?_, hcard⟩
    rw [card_sdiff_of_subset hsub, card_sdiff_of_subset hT]
    have := card_le_card hsub
    omega
  have hopt : ∀ c ∈ moves (2 * m + 1) a S,
      sg (2 * m + 1) a (insert c S) ≠ (a + D + S.card) % 2 := by
    intro c hc
    obtain ⟨hQa, hlt, hcard⟩ := step hS hc
    have hQR := (mem_moves.1 hc).2.2
    have hQw : ∀ j < z, Ok m (st j) 1 (insert c S) := fun j hj => (hs j hj).insert_any
    rcases (moves (2 * m + 1) a (insert c S)).eq_empty_or_nonempty with ht | hne
    · rw [sg_terminal ht]
      have := hcount _ hQa hQR (full_of_terminal hin hQR hQw ht) ht
      omega
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∀ j < z, j ≠ j₀ → c ∉ O m (st j) := by
        by_cases h : ∃ j < z, c ∈ O m (st j)
        · obtain ⟨j₀, -, h0⟩ := h
          refine ⟨j₀, fun j _ e h1 => ?_⟩
          simp only [O, mem_union, mem_Ico] at h0 h1
          rcases Nat.lt_or_gt_of_ne e with h | h
          · have := hsep _ _ h
            omega
          · have := hsep _ _ h
            omega
        · push Not at h
          exact ⟨0, fun j hj _ => h j hj⟩
      obtain ⟨d, hd, hds⟩ := reply hsep hin hQR hQw j₀
        (fun j hj e => (hs j hj).insert_notMem (hj₀ j hj e)) hne
      obtain ⟨hRa, hlt', hcard'⟩ := step hQa hd
      have := ih _ (by omega) _ hRa (mem_moves.1 hd).2.2 hds rfl
      have hne' := sg_ne hd
      rw [this, hcard', hcard] at hne'
      omega
  have hle : sg (2 * m + 1) a S ≤ (a + D + S.card) % 2 := by
    rw [sg_eq]
    apply mex_le
    simp only [mem_image, not_exists, not_and]
    exact hopt
  by_cases hg : (a + D + S.card) % 2 = 0
  · omega
  · rcases (moves (2 * m + 1) a S).eq_empty_or_nonempty with ht | hne
    · have := hcount _ hS hR (full_of_terminal hin hR hw ht) ht
      omega
    · obtain ⟨d, hd, hds⟩ := reply hsep hin hR hw 0 (fun j hj _ => hs j hj) hne
      obtain ⟨hRa, hlt, hcard⟩ := step hS hd
      have h1 := ih _ (by omega) _ hRa (mem_moves.1 hd).2.2 hds rfl
      have h2 := sg_ne hd
      omega

end Strategy

section Count

variable {m a : ℕ} {Q : Finset ℕ}

open Classical in
/-- Number of empty cells in `[l, h)`. -/
noncomputable def cnt (Q : Finset ℕ) (l h : ℕ) : ℕ := ((Ico l h).filter (· ∉ Q)).card

theorem cnt_add {l h r : ℕ} (h1 : l ≤ h) (h2 : h ≤ r) : cnt Q l h + cnt Q h r = cnt Q l r := by
  classical
  simp only [cnt, card_filter]
  exact sum_Ico_consecutive _ h1 h2

theorem cnt_one {l h e : ℕ} (he : l ≤ e ∧ e < h) (heQ : e ∉ Q)
    (hu : ∀ x, l ≤ x → x < h → x ∉ Q → x = e) : cnt Q l h = 1 := by
  classical
  refine card_eq_one.2 ⟨e, ?_⟩
  ext x
  simp only [mem_filter, mem_Ico, mem_singleton]
  exact ⟨fun h => hu x h.1.1 h.1.2 h.2, fun h => h ▸ ⟨he, heQ⟩⟩

theorem dead_window (hQa : Q ⊆ range a) (hQ : NoRun (2 * m + 1) Q)
    (ht : moves (2 * m + 1) a Q = ∅) {e : ℕ} (he : e < a)
    (heQ : e ∉ Q) :
    ∃ t, t ≤ e ∧ e ≤ t + 2 * m ∧ t + 2 * m < a ∧ ∀ x ∉ Q, t ≤ x → x ≤ t + 2 * m → x = e := by
  have h : ¬ NoRun (2 * m + 1) (insert e Q) := fun h => by
    have : e ∈ moves (2 * m + 1) a Q := mem_moves.2 ⟨he, heQ, h⟩
    simp [ht] at this
  simp only [NoRun, not_forall, not_exists, not_and, not_not] at h
  obtain ⟨t, h⟩ := h
  have hin : ∀ x, t ≤ x → x ≤ t + 2 * m → x ≠ e → x ∈ Q := fun x h1 h2 h3 => by
    have := h (x - t) (by omega)
    rw [show t + (x - t) = x by omega] at this
    exact (mem_insert.1 this).resolve_left h3
  have hte : t ≤ e ∧ e ≤ t + 2 * m := by
    by_contra hc
    obtain ⟨i, hi, hiQ⟩ := hQ t
    exact hiQ (hin _ (by omega) (by omega) (by omega))
  refine ⟨t, hte.1, hte.2, ?_, fun x hx h1 h2 => by_contra fun h3 => hx (hin x h1 h2 h3)⟩
  by_contra hc
  have := mem_range.1 (hQa (hin (t + 2 * m) (by omega) le_rfl (by omega)))
  omega

/-- Between two full zones exactly two cells are empty. -/
theorem cnt_mid (hQa : Q ⊆ range a) (hQ : NoRun (2 * m + 1) Q)
    (ht : moves (2 * m + 1) a Q = ∅) {u : ℕ} (h1 : Z m u ⊆ Q)
    (h2 : Z m (u + (3 * m + 2)) ⊆ Q) (hu : u + (3 * m + 2) + m ≤ a) :
    cnt Q u (u + (3 * m + 2)) = 2 := by
  have z1 : ∀ x ∉ Q, u ≤ x → u + m ≤ x := fun x hx h => by
    by_contra hc
    exact hx (h1 (mem_Ico.2 (by omega)))
  have z2 : ∀ x ∉ Q, x < u + (3 * m + 2) + m → x < u + (3 * m + 2) := fun x hx h => by
    by_contra hc
    exact hx (h2 (mem_Ico.2 (by omega)))
  obtain ⟨i, hi, hiQ⟩ := hQ u
  obtain ⟨j, hj, hjQ⟩ := hQ (u + 2 * m + 1)
  have hi' := z1 _ hiQ (by omega)
  have hj' := z2 _ hjQ (by omega)
  rw [← cnt_add (show u ≤ u + 2 * m + 1 by omega) (show u + 2 * m + 1 ≤ _ by omega),
    cnt_one (e := u + i) (by omega) hiQ, cnt_one (e := u + 2 * m + 1 + j) (by omega) hjQ]
  · intro x hx1 hx2 hx
    by_contra hne
    have := z1 _ hiQ
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · obtain ⟨t, a1, a2, a3, a4⟩ := dead_window hQa hQ ht (e := x) (by omega) hx
      have b1 := a4 _ hiQ
      have b2 := a4 _ hjQ
      omega
    · obtain ⟨t, a1, a2, a3, a4⟩ := dead_window hQa hQ ht (e := u + 2 * m + 1 + j) (by omega) hjQ
      have b1 := a4 _ hiQ
      have b2 := a4 _ hx
      omega
  · intro x hx1 hx2 hx
    by_contra hne
    have hx' := z1 _ hx hx1
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · obtain ⟨t, a1, a2, a3, a4⟩ := dead_window hQa hQ ht (e := u + i) (by omega) hiQ
      have b1 := a4 _ hx
      have b2 := a4 _ hjQ
      omega
    · obtain ⟨t, a1, a2, a3, a4⟩ := dead_window hQa hQ ht (e := x) (by omega) hx
      have b1 := a4 _ hiQ
      have b2 := a4 _ hjQ
      omega

/-- After the last full zone, `m+1` to `2m+1` cells before the wall contain one empty cell. -/
theorem cnt_last (hQa : Q ⊆ range a) (hQ : NoRun (2 * m + 1) Q)
    (ht : moves (2 * m + 1) a Q = ∅) {u : ℕ} (h1 : Z m u ⊆ Q)
    (hu1 : u + 2 * m + 1 ≤ a) (hu2 : a ≤ u + 3 * m + 1) : cnt Q u a = 1 := by
  have z1 : ∀ x ∉ Q, u ≤ x → u + m ≤ x := fun x hx h => by
    by_contra hc
    exact hx (h1 (mem_Ico.2 (by omega)))
  obtain ⟨i, hi, hiQ⟩ := hQ u
  have hi' := z1 _ hiQ (by omega)
  refine cnt_one (e := u + i) (by omega) hiQ fun x hx1 hx2 hx => ?_
  by_contra hne
  have hx' := z1 _ hx hx1
  obtain ⟨t, a1, a2, a3, a4⟩ := dead_window hQa hQ ht hx2 hx
  obtain ⟨t', c1, c2, c3, c4⟩ := dead_window hQa hQ ht (e := u + i) (by omega) hiQ
  have b1 := a4 _ hiQ
  have b2 := c4 _ hx
  omega

/-- Before the first full zone, `m+1` to `2m+1` cells after the wall contain one empty cell. -/
theorem cnt_first (hQa : Q ⊆ range a) (hQ : NoRun (2 * m + 1) Q)
    (ht : moves (2 * m + 1) a Q = ∅) {u : ℕ} (h1 : Z m u ⊆ Q)
    (hu1 : m + 1 ≤ u) (hu2 : u ≤ 2 * m + 1) (hu : u + m ≤ a) : cnt Q 0 u = 1 := by
  obtain ⟨i, hi, hiQ⟩ := hQ (u - (m + 1))
  have hi' : u - (m + 1) + i < u := by
    by_contra hc
    exact hiQ (h1 (mem_Ico.2 (by omega)))
  refine cnt_one (e := u - (m + 1) + i) (by omega) hiQ fun x hx1 hx2 hx => ?_
  by_contra hne
  obtain ⟨t, a1, a2, a3, a4⟩ := dead_window hQa hQ ht (e := x) (by omega) hx
  obtain ⟨t', c1, c2, c3, c4⟩ := dead_window hQa hQ ht (e := u - (m + 1) + i) (by omega) hiQ
  have b1 := a4 _ hiQ
  have b2 := c4 _ hx
  omega

theorem cnt_total (hQa : Q ⊆ range a) : Q.card + cnt Q 0 a = a := by
  classical
  have h : (Ico 0 a).filter (· ∉ Q) = range a \ Q := by
    ext x
    simp
  rw [cnt, h, card_sdiff_of_subset hQa, card_range]
  have := card_le_card hQa
  rw [card_range] at this
  omega

end Count

/-- Position of the `j`-th zone when the first one starts at `s`. -/
def zone (m s j : ℕ) : ℕ := s + j * (3 * m + 2)

theorem zone_succ (m s j : ℕ) : zone m s (j + 1) = zone m s j + (3 * m + 2) := by
  simp only [zone]
  ring

theorem zone_sep (m s : ℕ) (i j : ℕ) (h : i < j) : zone m s i + (3 * m + 2) ≤ zone m s j := by
  rw [← zone_succ]
  simp only [zone]
  have := Nat.mul_le_mul_right (3 * m + 2) (Nat.succ_le_of_lt h)
  exact Nat.add_le_add_left this s

/-- Zones at `s, s+(3m+2), …` (`p+1` of them): the empty strip has the parity value. -/
theorem sg_zones {m a s p c : ℕ}
    (hs : (s = 0 ∧ c = 0) ∨ (m + 1 ≤ s ∧ s ≤ 2 * m + 1 ∧ c = 1))
    (h1 : zone m s p + 2 * m + 1 ≤ a) (h2 : a ≤ zone m s p + 3 * m + 1) :
    sg (2 * m + 1) a ∅ = (a + (c + 2 * p + 1)) % 2 := by
  have hle : ∀ j < p + 1, zone m s j ≤ zone m s p := fun j hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · have := zone_sep m s j p h
      omega
    · rw [h]
  have := sg_balanced (m := m) (a := a) (z := p + 1) (D := c + 2 * p + 1) (st := zone m s)
    (zone_sep m s) (fun j hj => by have := hle j hj; omega) ?_ _ ∅ (by simp)
    (fun t => ⟨0, by omega, by simp⟩) (fun j _ => Or.inr (by simp)) rfl
  · simpa using this
  intro Q hQa hQ hf ht
  have hst : ∀ j ≤ p, cnt Q 0 (zone m s j) = c + 2 * j := by
    intro j
    induction j with
    | zero =>
      intro _
      have hz : zone m s 0 = s := by simp [zone]
      have hf0 := hf 0 (by omega)
      have := hle 0 (by omega)
      rw [hz] at hf0 this ⊢
      rcases hs with ⟨rfl, rfl⟩ | ⟨h3, h4, rfl⟩
      · simp [cnt]
      · exact cnt_first hQa hQ ht hf0 h3 h4 (by omega)
    | succ j ih =>
      intro hj
      have hf1 := hf (j + 1) (by omega)
      have := hle (j + 1) (by omega)
      rw [zone_succ] at hf1 this ⊢
      rw [← cnt_add (Nat.zero_le (zone m s j)) (by omega), ih (by omega),
        cnt_mid hQa hQ ht (hf j (by omega)) hf1 (by omega)]
      ring
  have h3 := cnt_total (a := a) hQa
  rw [← cnt_add (Nat.zero_le (zone m s p)) (by omega), hst p le_rfl,
    cnt_last hQa hQ ht (hf p (by omega)) h1 h2] at h3
  omega

/-- A strip shorter than `k` is filled completely. -/
theorem sg_short {m a : ℕ} (h : a ≤ 2 * m) : sg (2 * m + 1) a ∅ = a % 2 := by
  have := sg_balanced (m := m) (a := a) (z := 0) (D := 0) (st := zone m 0)
    (zone_sep m 0) (by simp) ?_ _ ∅ (by simp)
    (fun t => ⟨0, by omega, by simp⟩) (by simp) rfl
  · simpa using this
  intro Q hQa hQ _ ht
  have hz : cnt Q 0 a = 0 := by
    classical
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx => ?_)
    rw [not_not]
    by_contra hxQ
    obtain ⟨t, -, -, h3, -⟩ := dead_window hQa hQ ht (mem_Ico.1 hx).2 hxQ
    omega
  have := cnt_total hQa
  omega

/-- Explicit value: the parity of the number of cells minus the forced number of empty cells. -/
theorem sg_empty (m a : ℕ) : sg (2 * m + 1) a ∅ = (a + dead m a) % 2 := by
  have hdiv := Nat.div_add_mod' a (3 * m + 2)
  have hlt := Nat.mod_lt a (show 0 < 3 * m + 2 by omega)
  unfold dead
  generalize a / (3 * m + 2) = q at *
  generalize a % (3 * m + 2) = r at *
  split_ifs with hr
  · rcases q with _ | p
    · rw [sg_short (by omega)]
      simp
    · rw [Nat.succ_mul] at hdiv
      rw [sg_zones (s := max r m + 1) (p := p) (c := 1) (Or.inr (by omega))
        (by simp only [zone]; omega) (by simp only [zone]; omega)]
      omega
  · rw [sg_zones (s := 0) (p := q) (c := 0) (Or.inl ⟨rfl, rfl⟩)
      (by simp only [zone]; omega) (by simp only [zone]; omega)]
    omega

theorem xor_parity (x y : ℕ) : (x % 2) ^^^ (y % 2) = (x + y) % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one y with h' | h' <;>
    simp [h, h', Nat.add_mod]

/-- Conjecture `conj:k_odd` of arXiv:2604.16759v2: for `k = 2m+1`, `m ≥ 1`, the empty strip has
value at most `1`, and `G([2+3m+a]) = G([a]) ⊕ (m mod 2)`, `G([2+5m-a]) = G([a]) ⊕ (m mod 2)`. -/
theorem inverse_kcross_odd (m : ℕ) (_hm : 1 ≤ m) :
    (∀ a, sg (2 * m + 1) a ∅ ≤ 1) ∧
    (∀ a, sg (2 * m + 1) (2 + 3 * m + a) ∅ = sg (2 * m + 1) a ∅ ^^^ (m % 2)) ∧
    (∀ a ≤ 2 + 5 * m,
      sg (2 * m + 1) (2 + 5 * m - a) ∅ = sg (2 * m + 1) a ∅ ^^^ (m % 2)) := by
  refine ⟨fun a => ?_, fun a => ?_, fun a ha => ?_⟩
  · rw [sg_empty]
    omega
  · have h : dead m (2 + 3 * m + a) = dead m a + 2 := by
      unfold dead
      rw [show 2 + 3 * m + a = a + (3 * m + 2) by ring, Nat.add_div_right _ (by omega),
        Nat.add_mod_right]
      omega
    rw [sg_empty, sg_empty, h, xor_parity]
    omega
  · have hd : ∀ b ≤ 2 + 5 * m,
        dead m b = if b ≤ 2 * m then 0 else if b < 3 * m + 2 then 1 else 2 := by
      intro b hb
      unfold dead
      by_cases h : b < 3 * m + 2
      · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
        split_ifs <;> omega
      · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
        rw [Nat.add_div_left _ (by omega), Nat.add_mod_left, Nat.div_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        split_ifs <;> omega
    rw [sg_empty, sg_empty, xor_parity, hd _ (by omega), hd _ ha]
    split_ifs <;> omega

end InverseKcrossOdd

#print axioms InverseKcrossOdd.inverse_kcross_odd
#print axioms InverseKcrossOdd.sg_empty
