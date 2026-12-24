-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
OEIS A356326 (Rémy Sigrist, Aug 03 2022): a(n) is the value of the terms common to the
negaFibonacci representations of n and -n. Conjecture proved here: a(F(k)+m) = a(F(k+1)-m)
for k ≥ 0 and 0 ≤ m ≤ F(k+1)-F(k).
-/
import Mathlib

namespace NegafibReflection

open Finset

/-- `S` is the set of indices of a negaFibonacci representation of `v`: indices at least 1,
no two consecutive, and `v = ∑ i ∈ S, F(-i)`. -/
def IsNegaRep (S : Finset ℕ) (v : ℤ) : Prop :=
  (∀ i ∈ S, 1 ≤ i) ∧ (∀ i ∈ S, i + 1 ∉ S) ∧ ∑ i ∈ S, Int.fib (-(i : ℤ)) = v

theorem fib_neg_odd {k : ℕ} (hk : Odd k) : Int.fib (-(k : ℤ)) = Nat.fib k := by
  rw [Int.fib_neg_natCast, hk.add_one.neg_one_pow, one_mul]

theorem fib_neg_even {k : ℕ} (hk : Even k) : Int.fib (-(k : ℤ)) = -Nat.fib k := by
  rw [Int.fib_neg_natCast, hk.add_one.neg_one_pow, neg_one_mul]

theorem fib_step (k : ℕ) : (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
  exact_mod_cast Nat.fib_add_two

/-- Removing the index `k` from a representation removes the term `F(-k)`. -/
theorem IsNegaRep.erase {S : Finset ℕ} {v : ℤ} (h : IsNegaRep S v) {k : ℕ} (hk : k ∈ S) :
    IsNegaRep (S.erase k) (v - Int.fib (-(k : ℤ))) := by
  refine ⟨fun i hi => h.1 i (mem_of_mem_erase hi),
    fun i hi hi' => h.2.1 i (mem_of_mem_erase hi) (mem_of_mem_erase hi'), ?_⟩
  have := add_sum_erase S (fun i : ℕ => Int.fib (-(i : ℤ))) hk
  have := h.2.2
  linarith

/-- Adding an index `k` at least 2 above all others adds the term `F(-k)`. -/
theorem IsNegaRep.insert {S : Finset ℕ} {v : ℤ} (h : IsNegaRep S v) {k : ℕ} (hk : 1 ≤ k)
    (hS : ∀ i ∈ S, i + 2 ≤ k) : IsNegaRep (insert k S) (v + Int.fib (-(k : ℤ))) := by
  have hkS : k ∉ S := fun hc => by have := hS k hc; omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rcases mem_insert.1 hi with rfl | hi
    exacts [hk, h.1 i hi]
  · intro i hi hi'
    rcases mem_insert.1 hi with rfl | hi <;> rcases mem_insert.1 hi' with h' | hi'
    · omega
    · have := hS _ hi'; omega
    · have := hS _ hi; omega
    · exact h.2.1 i hi hi'
  · rw [sum_insert hkS, h.2.2, add_comm]

/-- The integers representable with indices at most `k`. -/
def InRange (k : ℕ) (v : ℤ) : Prop :=
  if Even k then 1 - (Nat.fib (k + 1) : ℤ) ≤ v ∧ v ≤ Nat.fib k
  else 1 - (Nat.fib k : ℤ) ≤ v ∧ v ≤ Nat.fib (k + 1)

theorem erase_le {S : Finset ℕ} {v : ℤ} (h : IsNegaRep S v) {k : ℕ} (hk : k + 2 ∈ S)
    (hS : ∀ i ∈ S, i ≤ k + 2) : ∀ i ∈ S.erase (k + 2), i ≤ k := by
  intro i hi
  have h1 := hS i (mem_of_mem_erase hi)
  have h2 := ne_of_mem_erase hi
  have h3 : i ≠ k + 1 := by
    rintro rfl
    exact h.2.1 _ (mem_of_mem_erase hi) hk
  omega

theorem le_of_not_mem {S : Finset ℕ} {k : ℕ} (hk : k + 1 ∉ S) (hS : ∀ i ∈ S, i ≤ k + 1) :
    ∀ i ∈ S, i ≤ k := by
  intro i hi
  have h1 := hS i hi
  have h2 : i ≠ k + 1 := by rintro rfl; exact hk hi
  omega

theorem inRange_of_rep : ∀ (k : ℕ) {S : Finset ℕ} {v : ℤ}, IsNegaRep S v →
    (∀ i ∈ S, i ≤ k) → InRange k v
  | 0, S, v, h, hS => by
    have : S = ∅ := eq_empty_of_forall_notMem fun i hi => by
      have := h.1 i hi; have := hS i hi; omega
    have hv := h.2.2
    subst this
    simp [InRange] at *
    omega
  | 1, S, v, h, hS => by
    have hS' : S ⊆ {1} := fun i hi => by
      have := h.1 i hi; have := hS i hi; simp; omega
    have hv := h.2.2
    rcases subset_singleton_iff.1 hS' with rfl | rfl <;> simp [InRange] at * <;> omega
  | k + 2, S, v, h, hS => by
    have f1 := fib_step k
    have f2 := fib_step (k + 1)
    have p1 : (0 : ℤ) ≤ Nat.fib k := by positivity
    have p2 : (0 : ℤ) ≤ Nat.fib (k + 1) := by positivity
    by_cases hk : k + 2 ∈ S
    · have ih := inRange_of_rep k (h.erase hk) (erase_le h hk hS)
      rcases Nat.even_or_odd k with e | o
      · have e2 : Even (k + 2) := by grind
        rw [fib_neg_even e2] at ih
        simp only [InRange, e, e2, ite_true] at *
        constructor <;> linarith [ih.1, ih.2]
      · have o2 : Odd (k + 2) := by grind
        rw [fib_neg_odd o2] at ih
        simp only [InRange, Nat.not_even_iff_odd.2 o, Nat.not_even_iff_odd.2 o2, ite_false] at *
        constructor <;> linarith [ih.1, ih.2]
    · have ih := inRange_of_rep (k + 1) h (le_of_not_mem hk hS)
      rcases Nat.even_or_odd k with e | o
      · have e2 : Even (k + 2) := by grind
        have o1 : ¬ Even (k + 1) := by grind
        simp only [InRange, o1, e2, ite_true, ite_false] at *
        constructor <;> linarith [ih.1, ih.2]
      · have o2 : ¬ Even (k + 2) := by grind
        have e1 : Even (k + 1) := by grind
        simp only [InRange, e1, o2, ite_true, ite_false] at *
        constructor <;> linarith [ih.1, ih.2]

theorem exists_rep : ∀ (k : ℕ) {v : ℤ}, InRange k v →
    ∃ S, IsNegaRep S v ∧ ∀ i ∈ S, i ≤ k
  | 0, v, h => by
    have : v = 0 := by simp [InRange] at h; omega
    subst this
    exact ⟨∅, by simp [IsNegaRep], by simp⟩
  | 1, v, h => by
    have : v = 0 ∨ v = 1 := by simp [InRange] at h; omega
    rcases this with rfl | rfl
    · exact ⟨∅, by simp [IsNegaRep], by simp⟩
    · exact ⟨{1}, by simp [IsNegaRep], by simp⟩
  | k + 2, v, h => by
    have f1 := fib_step k
    have f2 := fib_step (k + 1)
    by_cases h1 : InRange (k + 1) v
    · obtain ⟨S, hS, hb⟩ := exists_rep (k + 1) h1
      exact ⟨S, hS, fun i hi => (hb i hi).trans (by omega)⟩
    · have h2 : InRange k (v - Int.fib (-((k + 2 : ℕ) : ℤ))) := by
        rcases Nat.even_or_odd k with e | o
        · have e2 : Even (k + 2) := by grind
          have o1 : ¬ Even (k + 1) := by grind
          rw [fib_neg_even e2]
          simp only [InRange, e, o1, e2, ite_true, ite_false, not_and_or, not_le] at *
          constructor <;> rcases h1 with h1 | h1 <;> linarith [h.1, h.2]
        · have o2 : Odd (k + 2) := by grind
          have e1 : Even (k + 1) := by grind
          rw [fib_neg_odd o2]
          simp only [InRange, e1, Nat.not_even_iff_odd.2 o, Nat.not_even_iff_odd.2 o2,
            ite_true, ite_false, not_and_or, not_le] at *
          constructor <;> rcases h1 with h1 | h1 <;> linarith [h.1, h.2]
      obtain ⟨S, hS, hb⟩ := exists_rep k h2
      refine ⟨insert (k + 2) S, ?_, ?_⟩
      · have := hS.insert (k := k + 2) (by omega) fun i hi => by have := hb i hi; omega
        rwa [sub_add_cancel] at this
      · intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · exact le_rfl
        · exact (hb i hi).trans (by omega)

/-- A representation with top index `k + 1` is out of range for indices at most `k`. -/
theorem not_inRange_of_top {S : Finset ℕ} {v : ℤ} {k : ℕ} (h : IsNegaRep S v)
    (hk : k + 1 ∈ S) (hS : ∀ i ∈ S, i ≤ k + 1) : ¬ InRange k v := by
  rcases k with _ | k
  · have hS' : S = {1} := by
      ext i
      constructor
      · intro hi
        have := h.1 i hi; have := hS i hi; simp; omega
      · intro hi
        rw [mem_singleton.1 hi]; exact hk
    have hv := h.2.2
    subst hS'
    simp [InRange] at *
    omega
  · have ih := inRange_of_rep k (h.erase hk) (erase_le h hk hS)
    have f1 := fib_step k
    intro hc
    rcases Nat.even_or_odd k with e | o
    · have e2 : Even (k + 2) := by grind
      have o1 : ¬ Even (k + 1) := by grind
      rw [fib_neg_even e2] at ih
      simp only [InRange, e, o1, ite_true, ite_false] at *
      linarith [ih.1, ih.2, hc.1, hc.2]
    · have o2 : Odd (k + 2) := by grind
      have e1 : Even (k + 1) := by grind
      rw [fib_neg_odd o2] at ih
      simp only [InRange, e1, Nat.not_even_iff_odd.2 o, ite_true, ite_false] at *
      linarith [ih.1, ih.2, hc.1, hc.2]

theorem rep_unique_aux : ∀ (k : ℕ) {S T : Finset ℕ} {v : ℤ}, IsNegaRep S v → IsNegaRep T v →
    (∀ i ∈ S, i ≤ k) → (∀ i ∈ T, i ≤ k) → S = T
  | 0, S, T, v, hS, hT, bS, bT => by
    have e : ∀ U : Finset ℕ, IsNegaRep U v → (∀ i ∈ U, i ≤ 0) → U = ∅ := fun U hU bU =>
      eq_empty_of_forall_notMem fun i hi => by
        have := hU.1 i hi; have := bU i hi; omega
    rw [e S hS bS, e T hT bT]
  | k + 1, S, T, v, hS, hT, bS, bT => by
    by_cases kS : k + 1 ∈ S <;> by_cases kT : k + 1 ∈ T
    · have := rep_unique_aux k (hS.erase kS) (hT.erase kT)
        (le_of_not_mem (notMem_erase _ _) fun i hi => bS i (mem_of_mem_erase hi))
        (le_of_not_mem (notMem_erase _ _) fun i hi => bT i (mem_of_mem_erase hi))
      rw [← insert_erase kS, ← insert_erase kT, this]
    · exact (not_inRange_of_top hS kS bS (inRange_of_rep k hT (le_of_not_mem kT bT))).elim
    · exact (not_inRange_of_top hT kT bT (inRange_of_rep k hS (le_of_not_mem kS bS))).elim
    · exact rep_unique_aux k hS hT (le_of_not_mem kS bS) (le_of_not_mem kT bT)

/-- Every integer has exactly one negaFibonacci representation. -/
theorem existsUnique_rep (v : ℤ) : ∃! S, IsNegaRep S v := by
  have hr : InRange (v.natAbs + 5) v := by
    have h1 : v.natAbs + 5 ≤ Nat.fib (v.natAbs + 5) := Nat.le_fib_self (by omega)
    have h2 : Nat.fib (v.natAbs + 5) ≤ Nat.fib (v.natAbs + 5 + 1) := Nat.fib_le_fib_succ
    unfold InRange
    split_ifs <;> constructor <;> omega
  obtain ⟨S, hS, -⟩ := exists_rep _ hr
  refine ⟨S, hS, fun T hT => ?_⟩
  exact rep_unique_aux (max (T.sup id) (S.sup id)) hT hS
    (fun i hi => (le_sup (f := id) hi).trans (le_max_left _ _))
    (fun i hi => (le_sup (f := id) hi).trans (le_max_right _ _))

/-- The index set of the negaFibonacci representation of `v`. -/
noncomputable def rep (v : ℤ) : Finset ℕ := (existsUnique_rep v).choose

theorem rep_spec (v : ℤ) : IsNegaRep (rep v) v := (existsUnique_rep v).choose_spec.1

theorem rep_eq {S : Finset ℕ} {v : ℤ} (h : IsNegaRep S v) : rep v = S :=
  (existsUnique_rep v).unique (rep_spec v) h

/-- A356326: the sum of the terms common to the representations of `n` and `-n`. -/
noncomputable def a (n : ℕ) : ℤ := ∑ i ∈ rep n ∩ rep (-n), Int.fib (-(i : ℤ))

/-- The sequence's name: the terms representing `a n` are exactly the common terms. -/
theorem rep_a (n : ℕ) : rep (a n) = rep n ∩ rep (-n) :=
  rep_eq ⟨fun i hi => (rep_spec _).1 i (mem_inter.1 hi).1,
    fun i hi hi' => (rep_spec _).2.1 i (mem_inter.1 hi).1 (mem_inter.1 hi').1, rfl⟩

theorem rep_le {k : ℕ} {v : ℤ} (h : InRange k v) : ∀ i ∈ rep v, i ≤ k := by
  obtain ⟨S, hS, hb⟩ := exists_rep k h
  rwa [rep_eq hS]

/-- In range for `k + 1` but not for `k`: the top index is `k + 1`. -/
theorem top_mem {k : ℕ} {v : ℤ} (h : InRange (k + 1) v) (h' : ¬ InRange k v) :
    k + 1 ∈ rep v := by
  by_contra hc
  exact h' (inRange_of_rep k (rep_spec v) (le_of_not_mem hc (rep_le h)))

/-- The swap: if `v` has top index `k`, moving that index to `k + 1` represents
`v - F(-k) + F(-(k+1))`. -/
theorem rep_swap {k : ℕ} {v w : ℤ} (h : InRange (k + 1) v) (h' : ¬ InRange k v)
    (hw : w = v - Int.fib (-((k + 1 : ℕ) : ℤ)) + Int.fib (-((k + 2 : ℕ) : ℤ))) :
    rep w = insert (k + 2) ((rep v).erase (k + 1)) := by
  have ht := top_mem h h'
  subst hw
  refine rep_eq (((rep_spec v).erase ht).insert (by omega) fun i hi => ?_)
  have := le_of_not_mem (notMem_erase _ _)
    (fun i hi => rep_le h i (mem_of_mem_erase hi)) i hi
  omega

/-- Two pairs related by the swap have the same common indices. -/
theorem inter_swap {A B C D : Finset ℕ} {k : ℕ} (hA : ∀ i ∈ A, i ≤ k) (hC : ∀ i ∈ C, i ≤ k)
    (hD : D = insert (k + 1) (A.erase k)) (hB : B = insert (k + 1) (C.erase k)) :
    A ∩ B = C ∩ D := by
  subst hD hB
  ext i
  have h1 := hA i
  have h2 := hC i
  simp only [mem_inter, mem_insert, mem_erase]
  constructor
  · rintro ⟨x, rfl | ⟨y, z⟩⟩
    · have := h1 x; omega
    · exact ⟨z, .inr ⟨y, x⟩⟩
  · rintro ⟨x, rfl | ⟨y, z⟩⟩
    · have := h2 x; omega
    · exact ⟨z, .inr ⟨y, x⟩⟩

theorem fib_pos' (k : ℕ) : (1 : ℤ) ≤ Nat.fib (k + 1) := by
  exact_mod_cast Nat.fib_pos.2 (Nat.succ_pos k)

/-- Odd `k + 1`, both endpoints included. -/
theorem reflect_odd {k n N : ℕ} (hk : Even k) (h1 : Nat.fib (k + 1) ≤ n)
    (h2 : n ≤ Nat.fib (k + 2)) (hN : n + N = Nat.fib (k + 3)) : a n = a N := by
  have f1 := @Nat.fib_add_two k
  have f2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have p := fib_pos' k
  have o1 : Odd (k + 1) := hk.add_one
  have e2 : Even (k + 2) := by grind
  have q : k = 0 ∨ Nat.fib k < Nat.fib (k + 1) ∨ k = 1 := by
    rcases k with _ | _ | k
    · simp
    · simp
    · exact .inr (.inl (Nat.fib_lt_fib_succ (by omega)))
  have q' : Nat.fib k < Nat.fib (k + 1) := by
    rcases q with rfl | q | rfl
    · simp
    · exact q
    · simp at hk
  have r : ∀ x : ℕ, Nat.fib (k + 1) ≤ x → x ≤ Nat.fib (k + 2) →
      InRange (k + 1) x ∧ ¬ InRange k x := by
    intro x hx hx'
    simp only [InRange, hk, Nat.not_even_iff_odd.2 o1, ite_true, ite_false, not_and_or, not_le]
    refine ⟨⟨by omega, by exact_mod_cast hx'⟩, .inr (by exact_mod_cast q'.trans_le hx)⟩
  have rn := r n h1 h2
  have rN := r N (by omega) (by omega)
  have sn : rep (-N) = _ := rep_swap rn.1 rn.2 (by rw [fib_neg_odd o1, fib_neg_even e2]; omega)
  have sN : rep (-n) = _ := rep_swap rN.1 rN.2 (by rw [fib_neg_odd o1, fib_neg_even e2]; omega)
  unfold a
  rw [inter_swap (rep_le rn.1) (rep_le rN.1) sn sN]

/-- Even `k + 1`, both endpoints excluded. -/
theorem reflect_even {k n N : ℕ} (hk : Odd k) (h1 : Nat.fib (k + 1) < n)
    (h2 : n < Nat.fib (k + 2)) (hN : n + N = Nat.fib (k + 3)) :
    a n = a N := by
  have f1 := @Nat.fib_add_two k
  have f2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have e1 : Even (k + 1) := hk.add_one
  have o2 : Odd (k + 2) := by grind
  have q : Nat.fib k ≤ Nat.fib (k + 1) := Nat.fib_le_fib_succ
  have f3 : Nat.fib (k + 1 + 1) = Nat.fib (k + 2) := rfl
  have r : ∀ x : ℕ, Nat.fib (k + 1) ≤ x → x < Nat.fib (k + 2) →
      InRange (k + 1) (-x) ∧ ¬ InRange k (-x) := by
    intro x hx hx'
    simp only [InRange, e1, Nat.not_even_iff_odd.2 hk, ite_true, ite_false, not_and_or, not_le]
    exact ⟨⟨by omega, by omega⟩, .inl (by omega)⟩
  have rn := r n h1.le h2
  have rN := r N (by omega) (by omega)
  have sn : rep N = _ := rep_swap rn.1 rn.2 (by rw [fib_neg_even e1, fib_neg_odd o2]; omega)
  have sN : rep n = _ := rep_swap rN.1 rN.2 (by rw [fib_neg_even e1, fib_neg_odd o2]; omega)
  unfold a
  rw [inter_comm (rep n), inter_comm (rep N), inter_swap (rep_le rn.1) (rep_le rN.1) sn sN]

/-- `a` vanishes at every Fibonacci number. -/
theorem a_fib (j : ℕ) : a (Nat.fib j) = 0 := by
  suffices h : rep (Nat.fib j) ∩ rep (-(Nat.fib j : ℤ)) = ∅ by unfold a; rw [h, sum_empty]
  rcases j with _ | j
  · have : rep 0 = ∅ := rep_eq (by simp [IsNegaRep])
    simp [this]
  have single : IsNegaRep {j + 1} (Int.fib (-((j + 1 : ℕ) : ℤ))) := by simp [IsNegaRep]
  have f1 := @Nat.fib_add_two j
  have f2 : Nat.fib (j + 3) = Nat.fib (j + 1) + Nat.fib (j + 2) := Nat.fib_add_two
  have p := fib_pos' j
  have q : Nat.fib j ≤ Nat.fib (j + 1) := Nat.fib_le_fib_succ
  have f3 : Nat.fib (j + 1 + 1 + 1) = Nat.fib (j + 3) := rfl
  have f4 : Nat.fib (j + 1 + 1) = Nat.fib (j + 2) := rfl
  rcases Nat.even_or_odd j with e | o
  · have o1 : Odd (j + 1) := e.add_one
    have e2 : Even (j + 2) := by grind
    rw [fib_neg_odd o1] at single
    have t : j + 2 ∈ rep (-(Nat.fib (j + 1) : ℤ)) := by
      apply top_mem
      · simp only [InRange, e2, ite_true]; constructor <;> omega
      · simp only [InRange, Nat.not_even_iff_odd.2 o1, ite_false]; omega
    rw [rep_eq single, singleton_inter_of_notMem fun hc => (rep_spec _).2.1 _ hc t]
  · have e1 : Even (j + 1) := o.add_one
    rw [fib_neg_even e1] at single
    have t : ∀ i ∈ rep (Nat.fib (j + 1)), i ≤ j := rep_le (by
      simp only [InRange, Nat.not_even_iff_odd.2 o, ite_false]; constructor <;> omega)
    rw [rep_eq single, inter_singleton_of_notMem fun hc => by have := t _ hc; omega]

/-- Sigrist's conjecture on A356326, for all `k` and `m`. -/
theorem sigrist_A356326 (k m : ℕ) (hm : m ≤ Nat.fib (k + 1) - Nat.fib k) :
    a (Nat.fib k + m) = a (Nat.fib (k + 1) - m) := by
  have hle : Nat.fib k ≤ Nat.fib (k + 1) := Nat.fib_le_fib_succ
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · simp [a_fib]
  rcases hm.eq_or_lt with h | h
  · rw [show Nat.fib k + m = Nat.fib (k + 1) by omega,
      show Nat.fib (k + 1) - m = Nat.fib k by omega, a_fib, a_fib]
  rcases k with _ | k
  · simp at h; omega
  have f2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have f3 : Nat.fib (k + 1 + 1) = Nat.fib (k + 2) := rfl
  rcases Nat.even_or_odd k with e | o
  · exact reflect_odd e (by omega) (by omega) (by omega)
  · exact reflect_even o (by omega) (by omega) (by omega)

/-- The entry's worked example: `11 = F(-1)+F(-4)+F(-7)`, `-11 = F(-4)+F(-6)`, `a(11) = -3`. -/
example : rep 11 = {1, 4, 7} ∧ rep (-11) = {4, 6} ∧ a 11 = -3 := by
  have h1 : rep 11 = {1, 4, 7} := rep_eq (by unfold IsNegaRep; decide)
  have h2 : rep (-11) = {4, 6} := rep_eq (by unfold IsNegaRep; decide)
  refine ⟨h1, h2, ?_⟩
  unfold a
  push_cast
  rw [h1, h2]
  decide

end NegafibReflection

#print axioms NegafibReflection.existsUnique_rep
#print axioms NegafibReflection.rep_a
#print axioms NegafibReflection.sigrist_A356326
