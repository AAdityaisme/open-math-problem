-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
OEIS A331192 (Amiram Eldar, 2020): numbers whose Zeckendorf representation (A014417) and dual
Zeckendorf representation (A104326) are both palindromic.  The entry says: "Apparently union of
numbers of the form F(2*k - 1) - 1 (k > 0) and numbers of the form 2 * F(2*k - 1) - 4 (k > 1)".
This file proves it.  Words are written most significant digit first, as on the OEIS; the number 0
has the empty word.
-/
import Mathlib

namespace ZeckendorfBothPalindromic

open Nat (fib)

/-- Value of a binary word, most significant digit first, with digit weights `…, 5, 3, 2, 1`. -/
def fibValue : List Bool → ℕ
  | [] => 0
  | d :: ds => (if d then fib (ds.length + 2) else 0) + fibValue ds

/-- `w` is the Zeckendorf representation of `n` (A014417): no leading 0, no two adjacent 1's. -/
def IsZeckendorf (n : ℕ) (w : List Bool) : Prop :=
  w.head? ≠ some false ∧ w.IsChain (fun a b => ¬(a = true ∧ b = true)) ∧ fibValue w = n

/-- `w` is the dual Zeckendorf representation of `n` (A104326): no leading 0, no two adjacent 0's. -/
def IsDualZeckendorf (n : ℕ) (w : List Bool) : Prop :=
  w.head? ≠ some false ∧ w.IsChain (fun a b => ¬(a = false ∧ b = false)) ∧ fibValue w = n

/-- A331192. -/
def A331192 : Set ℕ :=
  {n | (∃ w, IsZeckendorf n w ∧ w.reverse = w) ∧ (∃ w, IsDualZeckendorf n w ∧ w.reverse = w)}

/-! ### Both representations exist and are unique -/

abbrev No11 (w : List Bool) : Prop := w.IsChain (fun a b => ¬(a = true ∧ b = true))
abbrev No00 (w : List Bool) : Prop := w.IsChain (fun a b => ¬(a = false ∧ b = false))

/-- `omega` after rewriting `n + 1 + 1` to `n + 2` inside `fib`. -/
local macro "fomega" : tactic =>
  `(tactic| ((try simp only [Nat.add_assoc, Nat.reduceAdd] at *); omega))

lemma fib3 (n : ℕ) : fib (n + 2) = fib n + fib (n + 1) := Nat.fib_add_two

lemma no11_lt : ∀ w : List Bool, No11 w → fibValue w < fib (w.length + 2) ∧
    (w.head? ≠ some true → fibValue w < fib (w.length + 1))
  | [], _ => by simp [fibValue]
  | d :: ds, h => by
    have ih := no11_lt ds h.tail
    have e := fib3 (ds.length + 1)
    have e' := fib3 ds.length
    cases d
    · simp only [fibValue, List.length_cons, List.head?_cons]
      simp only [Bool.false_eq_true, ite_false, zero_add]
      refine ⟨?_, fun _ => ih.1⟩
      have := ih.1
      fomega
    · have h0 : ds.head? ≠ some true := by
        cases ds with
        | nil => simp
        | cons a t => simp only [No11, List.isChain_cons_cons] at h; simpa using h.1
      have := ih.2 h0
      simp only [fibValue, List.length_cons, List.head?_cons, ite_true]
      refine ⟨?_, fun h => absurd rfl h⟩
      fomega

lemma no00_bounds : ∀ w : List Bool, No00 w → fibValue w + 2 ≤ fib (w.length + 3) ∧
    fib (w.length + 1) ≤ fibValue w + 1 ∧
    (w.head? ≠ some false → fib (w.length + 2) ≤ fibValue w + 1)
  | [], _ => by simp [fibValue, Nat.fib]
  | d :: ds, h => by
    have ih := no00_bounds ds h.tail
    have e := fib3 ds.length
    have e1 := fib3 (ds.length + 1)
    have e2 := fib3 (ds.length + 2)
    obtain ⟨i1, i2, i3⟩ := ih
    cases d
    · have h0 : ds.head? ≠ some false := by
        cases ds with
        | nil => simp
        | cons a t => simp only [No00, List.isChain_cons_cons] at h; simpa using h.1
      have := i3 h0
      simp only [fibValue, List.length_cons, List.head?_cons]
      simp only [Bool.false_eq_true, ite_false, zero_add]
      refine ⟨by fomega, by fomega, fun h => absurd rfl h⟩
    · simp only [fibValue, List.length_cons, List.head?_cons, ite_true]
      refine ⟨by fomega, by fomega, fun _ => by fomega⟩

lemma no11_inj : ∀ u v : List Bool, No11 u → No11 v → u.length = v.length →
    fibValue u = fibValue v → u = v
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | a :: u, b :: v, hu, hv, hl, he => by
    have hl' : u.length = v.length := by simpa using hl
    have bu := (no11_lt u hu.tail).1
    have bv := (no11_lt v hv.tail).1
    simp only [fibValue, hl'] at he bu
    cases a <;> cases b <;> simp at he
    · rw [no11_inj u v hu.tail hv.tail hl' he]
    · fomega
    · fomega
    · rw [no11_inj u v hu.tail hv.tail hl' he]

lemma no00_inj : ∀ u v : List Bool, No00 u → No00 v → u.length = v.length →
    fibValue u = fibValue v → u = v
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | a :: u, b :: v, hu, hv, hl, he => by
    have hl' : u.length = v.length := by simpa using hl
    have bu := no00_bounds u hu.tail
    have bv := no00_bounds v hv.tail
    have e := fib3 (v.length + 1)
    simp only [fibValue, hl'] at he bu
    cases a <;> cases b <;> simp at he
    · rw [no00_inj u v hu.tail hv.tail hl' he]
    · fomega
    · fomega
    · rw [no00_inj u v hu.tail hv.tail hl' he]

lemma no11_ge (w : List Bool) (h : w.head? ≠ some false) (hw : w ≠ []) :
    fib (w.length + 1) ≤ fibValue w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons d t => cases d <;> simp_all [fibValue]

lemma zeckendorf_length_le {n : ℕ} {u v : List Bool} (hu : IsZeckendorf n u)
    (hv : IsZeckendorf n v) : v.length ≤ u.length := by
  by_contra hlt
  push Not at hlt
  have h1 := (no11_lt u hu.2.1).1
  have h2 := no11_ge v hv.1 (by rintro rfl; simp at hlt)
  have h3 := Nat.fib_mono (show u.length + 2 ≤ v.length + 1 by fomega)
  have := hu.2.2
  have := hv.2.2
  fomega

lemma dual_length_le {n : ℕ} {u v : List Bool} (hu : IsDualZeckendorf n u)
    (hv : IsDualZeckendorf n v) : v.length ≤ u.length := by
  by_contra hlt
  push Not at hlt
  have h1 := (no00_bounds u hu.2.1).1
  have h2 := (no00_bounds v hv.2.1).2.2 hv.1
  have h3 := Nat.fib_mono (show u.length + 3 ≤ v.length + 2 by fomega)
  have := hu.2.2
  have := hv.2.2
  fomega

lemma zeckendorf_unique {n : ℕ} {u v : List Bool} (hu : IsZeckendorf n u)
    (hv : IsZeckendorf n v) : u = v :=
  no11_inj u v hu.2.1 hv.2.1 (le_antisymm (zeckendorf_length_le hv hu) (zeckendorf_length_le hu hv))
    (hu.2.2.trans hv.2.2.symm)

lemma dual_unique {n : ℕ} {u v : List Bool} (hu : IsDualZeckendorf n u)
    (hv : IsDualZeckendorf n v) : u = v :=
  no00_inj u v hu.2.1 hv.2.1 (le_antisymm (dual_length_le hv hu) (dual_length_le hu hv))
    (hu.2.2.trans hv.2.2.symm)

lemma no11_exists : ∀ m n : ℕ, n < fib (m + 2) → ∃ w, No11 w ∧ w.length = m ∧ fibValue w = n
  | 0, n, h => ⟨[], by simp, rfl, by simp [fibValue] at h ⊢; fomega⟩
  | 1, n, h => by
    have : n < 2 := h
    interval_cases n
    · exact ⟨[false], by simp, rfl, rfl⟩
    · exact ⟨[true], by simp, rfl, rfl⟩
  | m + 2, n, h => by
    by_cases hn : n < fib (m + 3)
    · obtain ⟨w, h1, h2, h3⟩ := no11_exists (m + 1) n hn
      refine ⟨false :: w, ?_, by simp [h2], by simp [fibValue, h3]⟩
      exact List.isChain_cons.2 ⟨by simp, h1⟩
    · have e := fib3 (m + 2)
      obtain ⟨w, h1, h2, h3⟩ := no11_exists m (n - fib (m + 3)) (by
        have : fib (m + 2 + 2) = fib (m + 4) := rfl
        have : fib (m + 2 + 1) = fib (m + 3) := rfl
        fomega)
      refine ⟨true :: false :: w, ?_, by simp [h2], ?_⟩
      · exact List.isChain_cons.2 ⟨by simp, List.isChain_cons.2 ⟨by simp, h1⟩⟩
      · simp only [fibValue, List.length_cons, h2, h3]
        simp
        have : fib (m + 1 + 2) = fib (m + 3) := rfl
        fomega

lemma no00_exists : ∀ m n : ℕ, fib (m + 2) ≤ n + 1 → n + 2 ≤ fib (m + 3) →
    ∃ w, No00 w ∧ w.head? ≠ some false ∧ w.length = m ∧ fibValue w = n
  | 0, n, _, h => ⟨[], by simp, by simp, rfl, by
      have : fib (0 + 3) = 2 := rfl
      simp only [fibValue]; fomega⟩
  | 1, n, h, h' => by
    have : fib (1 + 2) = 2 := rfl
    have : fib (1 + 3) = 3 := rfl
    obtain rfl : n = 1 := by fomega
    exact ⟨[true], by simp, by simp, rfl, rfl⟩
  | m + 2, n, h, h' => by
    have e0 : fib (m + 3) = fib (m + 1) + fib (m + 2) := fib3 (m + 1)
    have e1 : fib (m + 4) = fib (m + 2) + fib (m + 3) := fib3 (m + 2)
    have e2 : fib (m + 5) = fib (m + 3) + fib (m + 4) := fib3 (m + 3)
    have a1 : fib (m + 2 + 2) = fib (m + 4) := rfl
    have a2 : fib (m + 2 + 3) = fib (m + 5) := rfl
    have a3 : fib (m + 1 + 2) = fib (m + 3) := rfl
    have a4 : fib (m + 1 + 3) = fib (m + 4) := rfl
    have p : 0 < fib (m + 2) := Nat.fib_pos.2 (by fomega)
    by_cases hn : fib (m + 3) ≤ n - fib (m + 3) + 1
    · obtain ⟨w, h1, h2, h3, h4⟩ := no00_exists (m + 1) (n - fib (m + 3)) (by fomega) (by fomega)
      refine ⟨true :: w, ?_, by simp, by simp [h3], ?_⟩
      · exact List.isChain_cons.2 ⟨by simp, h1⟩
      · simp only [fibValue, h3, h4, ite_true]; fomega
    · obtain ⟨w, h1, h2, h3, h4⟩ := no00_exists m (n - fib (m + 3)) (by fomega) (by fomega)
      refine ⟨true :: false :: w, ?_, by simp, by simp [h3], ?_⟩
      · exact List.isChain_cons.2 ⟨by simp, List.isChain_cons.2 ⟨by rintro y hy ⟨_, rfl⟩; exact h2 hy, h1⟩⟩
      · simp only [fibValue, List.length_cons, h3, h4]
        simp
        fomega

lemma exists_window (n : ℕ) : ∃ m, fib (m + 2) ≤ n + 1 ∧ n + 1 < fib (m + 3) := by
  induction n with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨m, h1, h2⟩ := ih
    by_cases h : n + 1 + 1 < fib (m + 3)
    · exact ⟨m, by fomega, h⟩
    · refine ⟨m + 1, by simpa [add_assoc] using (not_lt.1 h), ?_⟩
      have e : fib (m + 1 + 3) = fib (m + 2) + fib (m + 3) := fib3 (m + 2)
      have p : 0 < fib (m + 2) := Nat.fib_pos.2 (by fomega)
      fomega

/-- Every `n` has exactly one Zeckendorf representation. -/
theorem existsUnique_zeckendorf (n : ℕ) : ∃! w, IsZeckendorf n w := by
  suffices h : ∃ w, IsZeckendorf n w from
    h.elim fun w hw => ⟨w, hw, fun _ hv => zeckendorf_unique hv hw⟩
  have key : ∀ w, No11 w → fibValue w = n → ∃ w, IsZeckendorf n w := by
    intro w
    induction w with
    | nil => intro h1 h2; exact ⟨[], by simp, h1, h2⟩
    | cons d t ih =>
      intro h1 h2
      cases d
      · exact ih h1.tail (by simpa [fibValue] using h2)
      · exact ⟨_, by simp, h1, h2⟩
  obtain ⟨m, _, h⟩ := exists_window n
  obtain ⟨w, h1, _, h3⟩ := no11_exists (m + 1) n (by
    have : fib (m + 1 + 2) = fib (m + 3) := rfl
    fomega)
  exact key w h1 h3

/-- Every `n` has exactly one dual Zeckendorf representation. -/
theorem existsUnique_dualZeckendorf (n : ℕ) : ∃! w, IsDualZeckendorf n w := by
  obtain ⟨m, h1, h2⟩ := exists_window n
  obtain ⟨w, a, b, _, c⟩ := no00_exists m n h1 (by fomega)
  exact ⟨w, ⟨b, a, c⟩, fun _ hv => dual_unique hv ⟨b, a, c⟩⟩

/-! ### Words as gap lists, least significant digit first -/

/-- Value of a word, least significant digit first, whose first digit has weight `fib i`. -/
def val : ℕ → List Bool → ℕ
  | _, [] => 0
  | i, d :: ds => (if d then fib i else 0) + val (i + 1) ds

lemma val_append (u v : List Bool) : ∀ i, val i (u ++ v) = val i u + val (i + u.length) v := by
  induction u with
  | nil => simp [val]
  | cons d t ih =>
    intro i
    simp only [List.cons_append, val, ih, List.length_cons]
    rw [show i + 1 + t.length = i + (t.length + 1) by ring]
    ring

lemma fibValue_eq (w : List Bool) : fibValue w = val 2 w.reverse := by
  induction w with
  | nil => rfl
  | cons d t ih =>
    simp only [List.reverse_cons, val_append, fibValue, ih, val, List.length_reverse]
    rw [add_comm 2 t.length]
    ring

lemma val_zeros (c : ℕ) : ∀ i, val i (List.replicate c false) = 0 := by
  induction c with
  | zero => simp [val]
  | succ c ih => intro i; simp [List.replicate_succ, val, ih]

/-- The word with 1's separated by `b + 1` zeros for each `b` in the list. -/
def G : List ℕ → List Bool
  | [] => [true]
  | b :: bs => true :: (List.replicate (b + 1) false ++ G bs)

/-- The lazy form of a single 1 in place `e ≥ 2` (counted from 0), on places `0, …, e - 1`. -/
def R : ℕ → List Bool
  | 0 => []
  | 1 => []
  | 2 => [true, true]
  | 3 => [false, true, true]
  | e + 4 => R (e + 2) ++ [false, true]

/-- Lazy form of `G bs` without its lowest 1, once a carry has started. -/
def M : List ℕ → List Bool
  | [] => []
  | b :: bs => R (b + 2) ++ M bs

/-- Lazy form of `G bs`. -/
def L : List ℕ → List Bool
  | [] => [true]
  | 0 :: bs => true :: false :: L bs
  | (b + 1) :: bs => true :: (R (b + 2) ++ M bs)

lemma R_length : ∀ e, (R (e + 2)).length = e + 2
  | 0 => rfl
  | 1 => rfl
  | e + 2 => by simp [R, R_length e]

lemma R_val : ∀ e i, val i (R (e + 2)) = fib (i + e + 2)
  | 0, i => by simp [R, val, fib3 i]
  | 1, i => by simp [R, val, fib3 (i + 1)]
  | e + 2, i => by
    have h : fib (i + e + 2 + 2) = fib (i + e + 2) + fib (i + e + 2 + 1) := fib3 _
    simp only [R, val_append, R_val e i, R_length, val]
    simp
    rw [show i + (e + 2) + 1 = i + e + 2 + 1 by ring, show i + (e + 2) + 2 = i + e + 2 + 2 by ring, h]

lemma G_val_cons (b : ℕ) (bs : List ℕ) (i : ℕ) :
    val i (G (b :: bs)) = fib i + val (i + b + 2) (G bs) := by
  simp only [G, val, ite_true, val_append, val_zeros, List.length_replicate, zero_add]
  rw [show i + 1 + (b + 1) = i + b + 2 by ring]

lemma M_val : ∀ bs i, val i (G bs) = fib i + val i (M bs)
  | [], i => by simp [G, M, val]
  | b :: bs, i => by
    rw [G_val_cons, M_val bs, M, val_append, R_val, R_length,
      show i + (b + 2) = i + b + 2 by ring]

lemma L_val : ∀ bs i, val i (L bs) = val i (G bs)
  | [], _ => rfl
  | 0 :: bs, i => by simp [G_val_cons, L, val, L_val bs]
  | (b + 1) :: bs, i => by
    rw [G_val_cons, M_val bs, L, val, val_append, R_val, R_length]
    simp only [ite_true]
    rw [show i + 1 + b + 2 = i + (b + 1) + 2 by ring, show i + 1 + (b + 2) = i + (b + 1) + 2 by ring]

lemma R_head (e : ℕ) : (∃ t, R (e + 2) = true :: true :: t) ∨
    (∃ t, R (e + 2) = false :: true :: true :: t) := by
  induction e using Nat.twoStepInduction with
  | zero => exact Or.inl ⟨_, rfl⟩
  | one => exact Or.inr ⟨_, rfl⟩
  | more e h _ =>
    rcases h with ⟨t, h⟩ | ⟨t, h⟩
    · exact Or.inl ⟨t ++ [false, true], by simp [R, h]⟩
    · exact Or.inr ⟨t ++ [false, true], by simp [R, h]⟩

/-- No two adjacent 0's, and a final 1 (vacuous when empty). -/
def Good (w : List Bool) : Prop := No00 w ∧ w.getLast? ≠ some false

lemma Good.append {u v : List Bool} (hu : Good u) (hv : Good v) : Good (u ++ v) := by
  refine ⟨List.isChain_append.2 ⟨hu.1, hv.1, ?_⟩, ?_⟩
  · rintro x hx y _ ⟨rfl, _⟩
    exact hu.2 hx
  · rw [List.getLast?_append]
    cases h : v.getLast? with
    | none => simpa using hu.2
    | some a => simpa [h] using hv.2

lemma good_true : Good [true] := ⟨by simp, by simp⟩
lemma good_zero_one : Good [false, true] := ⟨by simp, by simp⟩

lemma R_good : ∀ e, Good (R (e + 2))
  | 0 => ⟨by simp [R], by simp [R]⟩
  | 1 => ⟨by simp [R], by simp [R]⟩
  | e + 2 => (R_good e).append good_zero_one

lemma M_good : ∀ bs, Good (M bs)
  | [] => ⟨by simp [M], by simp [M]⟩
  | b :: bs => (R_good b).append (M_good bs)

lemma L_head : ∀ bs, ∃ t, L bs = true :: t
  | [] => ⟨_, rfl⟩
  | 0 :: _ => ⟨_, rfl⟩
  | (_ + 1) :: _ => ⟨_, rfl⟩

lemma L_good : ∀ bs, Good (L bs)
  | [] => good_true
  | 0 :: bs => by
    obtain ⟨t, ht⟩ := L_head bs
    have h := L_good bs
    rw [ht] at h
    rw [L, ht]
    refine ⟨?_, ?_⟩
    · have := h.1
      simp only [No00, List.isChain_cons_cons] at this ⊢
      simpa using this
    · simpa [List.getLast?_cons_cons] using h.2
  | (b + 1) :: bs => good_true.append ((R_good b).append (M_good bs))

/-! ### The gap list of a palindrome is a palindrome -/

lemma G_concat (bs : List ℕ) (b : ℕ) :
    G (bs ++ [b]) = G bs ++ (List.replicate (b + 1) false ++ [true]) := by
  induction bs with
  | nil => simp [G]
  | cons a t ih => simp [G, ih]

lemma G_reverse (bs : List ℕ) : (G bs).reverse = G bs.reverse := by
  induction bs with
  | nil => rfl
  | cons b t ih => simp [G, G_concat, ih]

lemma G_head : ∀ bs, ∃ t, G bs = true :: t
  | [] => ⟨_, rfl⟩
  | _ :: _ => ⟨_, rfl⟩

lemma zeros_inj : ∀ c c' (bs bs' : List ℕ),
    List.replicate c false ++ G bs = List.replicate c' false ++ G bs' → c = c' ∧ G bs = G bs'
  | 0, 0, _, _, h => ⟨rfl, by simpa using h⟩
  | 0, c' + 1, bs, _, h => by
    obtain ⟨t, ht⟩ := G_head bs
    simp [ht, List.replicate_succ] at h
  | c + 1, 0, _, bs', h => by
    obtain ⟨t, ht⟩ := G_head bs'
    simp [ht, List.replicate_succ] at h
  | c + 1, c' + 1, bs, bs', h => by
    have := zeros_inj c c' bs bs' (by simpa [List.replicate_succ] using h)
    exact ⟨by rw [this.1], this.2⟩

lemma G_inj : ∀ bs bs', G bs = G bs' → bs = bs'
  | [], [], _ => rfl
  | [], b :: t, h => by simp [G, List.replicate_succ] at h
  | b :: t, [], h => by simp [G, List.replicate_succ] at h
  | b :: t, b' :: t', h => by
    have := zeros_inj (b + 1) (b' + 1) t t' (by simpa [G] using h)
    rw [G_inj t t' this.2, show b = b' by omega]

lemma exists_gaps : ∀ w : List Bool, w ≠ [] → No11 w → w.getLast? = some true →
    ∃ c bs, w = List.replicate c false ++ G bs
  | [], h, _, _ => absurd rfl h
  | [x], _, _, h => ⟨0, [], by simpa [G] using h⟩
  | x :: y :: t, _, h, hl => by
    obtain ⟨c, bs, e⟩ := exists_gaps (y :: t) (by simp) h.tail (by simpa using hl)
    cases x
    · exact ⟨c + 1, bs, by rw [e]; simp [List.replicate_succ]⟩
    · cases c with
      | zero =>
        obtain ⟨s, hs⟩ := G_head bs
        simp only [List.replicate_zero, List.nil_append, hs, List.cons.injEq] at e
        simp only [No11, List.isChain_cons_cons] at h
        exact absurd e.1 (by simpa using h.1)
      | succ c => exact ⟨0, c :: bs, by rw [e]; simp [G]⟩

/-! ### Which lazy words are palindromes -/

lemma R_tail (e : ℕ) : R (e + 4) = R (e + 2) ++ [false, true] := rfl

lemma R_pal {b : ℕ} (h : (R (b + 2)).reverse = R (b + 2)) : b = 0 := by
  match b with
  | 0 => rfl
  | 1 => simp [R] at h
  | e + 2 =>
    rw [show e + 2 + 2 = e + 4 by ring] at h
    rcases R_head (e + 2) with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
    · rw [show e + 2 + 2 = e + 4 by ring] at ht
      nth_rewrite 2 [ht] at h
      simp [R_tail] at h

lemma R_outer {b : ℕ} (h : (R (b + 3)).reverse = true :: R (b + 2)) : b = 1 := by
  match b with
  | 0 => simp [R] at h
  | 1 => rfl
  | 2 => simp [R] at h
  | e + 3 =>
    rcases R_head (e + 3) with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
    · rw [ht, show e + 3 + 3 = (e + 2) + 4 by ring, R_tail, show e + 2 + 2 = e + 4 by ring,
        R_tail] at h
      simp at h

lemma R_single {b : ℕ} (h : (true :: R (b + 2)).reverse = true :: R (b + 2)) : b = 0 ∨ b = 3 := by
  match b with
  | 0 => exact Or.inl rfl
  | 1 => simp [R] at h
  | 2 => simp [R] at h
  | 3 => exact Or.inr rfl
  | e + 4 =>
    rcases R_head (e + 4) with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
    · nth_rewrite 2 [ht] at h
      rw [show e + 4 + 2 = (e + 2) + 4 by ring, R_tail, show e + 2 + 2 = e + 4 by ring, R_tail] at h
      simp at h

lemma M_append (u v : List ℕ) : M (u ++ v) = M u ++ M v := by
  induction u with
  | nil => rfl
  | cons a t ih => simp [M, ih]

lemma pal_split {a m c : List Bool} (hl : a.length = c.length)
    (h : (a ++ (m ++ c)).reverse = a ++ (m ++ c)) : c.reverse = a ∧ m.reverse = m := by
  simp only [List.reverse_append, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [hl])
  exact ⟨h1, (List.append_inj h2 (by simp)).1⟩

lemma M_pal {bs : List ℕ} (hp : bs.Palindrome) (h : (M bs).reverse = M bs) :
    bs = List.replicate bs.length 0 := by
  induction hp with
  | nil => rfl
  | singleton b => simp [R_pal (b := b) (by simpa [M] using h)]
  | @cons_concat b l _ ih =>
    rw [M, M_append, show M [b] = R (b + 2) by simp [M]] at h
    obtain ⟨h1, h2⟩ := pal_split rfl h
    obtain rfl := R_pal h1
    have := ih h2
    simp only [List.length_cons, List.length_append, List.length_nil]
    rw [List.replicate_succ, List.replicate_succ', ← this]

lemma L_zero_end : ∀ l : List ℕ, l ≠ List.replicate l.length 0 →
    ∃ s, L (l ++ [0]) = s ++ [true, true]
  | [], h => absurd rfl h
  | 0 :: t, h => by
    obtain ⟨s, hs⟩ := L_zero_end t (fun e => h (by
      simp only [List.length_cons, List.replicate_succ]; rw [← e]))
    exact ⟨true :: false :: s, by simp [L, hs]⟩
  | (b + 1) :: t, _ => ⟨true :: (R (b + 2) ++ M t), by simp [L, M_append, M, R]⟩

lemma classify {bs : List ℕ} (hp : bs.Palindrome) (h : (L bs).reverse = L bs) :
    (∃ r, bs = List.replicate r 0) ∨ bs = [1] ∨ bs = [4] ∨
      ∃ r, bs = 2 :: (List.replicate r 0 ++ [2]) := by
  cases hp with
  | nil => exact Or.inl ⟨0, rfl⟩
  | singleton b =>
    match b with
    | 0 => exact Or.inl ⟨1, rfl⟩
    | b + 1 =>
      rcases R_single (b := b) (by simpa [L, M] using h) with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  | @cons_concat b l hl =>
    match b with
    | 0 =>
      by_cases h0 : l = List.replicate l.length 0
      · refine Or.inl ⟨l.length + 2, ?_⟩
        rw [List.replicate_succ, List.replicate_succ', ← h0]
      · obtain ⟨s, hs⟩ := L_zero_end l h0
        simp [L, hs] at h
    | b + 1 =>
      rw [L, M_append, show M [b + 1] = R (b + 3) by simp [M],
        ← List.cons_append] at h
      obtain ⟨h1, h2⟩ := pal_split (by simp [R_length, show R (b + 3) = R (b + 1 + 2) from rfl]) h
      obtain rfl := R_outer h1
      exact Or.inr (Or.inr (Or.inr ⟨l.length, by rw [← M_pal hl h2]⟩))

/-! ### Values -/

lemma val_alt : ∀ r i, val (i + 1) (G (List.replicate r 0)) + fib i = fib (i + 2 * r + 2)
  | 0, i => by simp [G, val, fib3 i, add_comm]
  | r + 1, i => by
    have h := val_alt r (i + 2)
    rw [List.replicate_succ, G_val_cons, show i + 1 + 0 + 2 = i + 2 + 1 by ring]
    rw [show i + 2 * (r + 1) + 2 = i + 2 + 2 * r + 2 by ring, ← h, fib3 i]
    ring

lemma val_outer (r : ℕ) :
    val 2 (G (2 :: (List.replicate r 0 ++ [2]))) + 4 = 2 * fib (2 * r + 9) := by
  have h := val_alt r 5
  have e1 : fib (2 * r + 9) = fib (2 * r + 7) + fib (2 * r + 8) := fib3 _
  have e2 : fib (2 * r + 10) = fib (2 * r + 8) + fib (2 * r + 9) := fib3 _
  have hl : ∀ r, (G (List.replicate r 0)).length = 2 * r + 1 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => simp [List.replicate_succ, G, ih]; ring
  rw [G_val_cons, G_concat, val_append, hl]
  simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, val]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [show 2 + 2 + 2 + (2 * r + 1) + 1 + 1 + 1 = 2 * r + 10 by ring]
  rw [show 5 + 2 * r + 2 = 2 * r + 7 by ring] at h
  have : fib 5 = 5 := rfl
  have : fib 2 = 1 := rfl
  have : val (2 + 2 + 2) (G (List.replicate r 0)) = val (5 + 1) (G (List.replicate r 0)) := rfl
  omega

/-! ### The theorem -/

lemma G_no11 : ∀ bs, No11 (G bs)
  | [] => by simp [G]
  | b :: bs => by
    have hz : ∀ c, No11 (List.replicate c false ++ G bs) := by
      intro c
      induction c with
      | zero => simpa using G_no11 bs
      | succ c ih =>
        rw [List.replicate_succ, List.cons_append]
        exact List.isChain_cons.2 ⟨by simp, ih⟩
    exact List.isChain_cons.2 ⟨by simp [List.replicate_succ], hz (b + 1)⟩

lemma dual_L (bs : List ℕ) : IsDualZeckendorf (val 2 (G bs)) (L bs).reverse := by
  refine ⟨by simpa using (L_good bs).2, ?_, by rw [fibValue_eq, List.reverse_reverse, L_val]⟩
  exact List.isChain_reverse.2 ((L_good bs).1.imp fun _ _ h h' => h ⟨h'.2, h'.1⟩)

lemma mem_of_gaps {bs : List ℕ} (h1 : bs.reverse = bs) (h2 : (L bs).reverse = L bs) :
    val 2 (G bs) ∈ A331192 := by
  have hG : (G bs).reverse = G bs := by rw [G_reverse, h1]
  refine ⟨⟨G bs, ⟨?_, G_no11 bs, by rw [fibValue_eq, hG]⟩, hG⟩,
    ⟨_, dual_L bs, by rw [List.reverse_reverse, h2]⟩⟩
  obtain ⟨t, ht⟩ := G_head bs
  simp [ht]

lemma zero_mem : 0 ∈ A331192 :=
  ⟨⟨[], ⟨by simp, by simp, rfl⟩, rfl⟩, ⟨[], ⟨by simp, by simp, rfl⟩, rfl⟩⟩

lemma L_alt (r : ℕ) : L (List.replicate r 0) = G (List.replicate r 0) := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ, L, G, ih]

lemma M_alt_pal (r : ℕ) : (M (List.replicate r 0)).reverse = M (List.replicate r 0) := by
  have : M (List.replicate r 0) = List.replicate (2 * r) true := by
    induction r with
    | zero => rfl
    | succ r ih => simp [List.replicate_succ, M, R, ih, Nat.mul_succ]
  simp [this]

/-- Eldar's conjecture in A331192: the sequence is the union of the numbers `F(2k-1) - 1` (`k > 0`)
and the numbers `2 F(2k-1) - 4` (`k > 1`). -/
theorem A331192_eq :
    A331192 = {n | ∃ k > 0, n = fib (2 * k - 1) - 1} ∪ {n | ∃ k > 1, n = 2 * fib (2 * k - 1) - 4} := by
  ext n
  constructor
  · rintro ⟨⟨z, hz, pz⟩, ⟨d, hd, pd⟩⟩
    by_cases hz0 : z = []
    · subst hz0
      exact Or.inl ⟨1, by simp, by simpa [fibValue] using hz.2.2.symm⟩
    obtain ⟨t, rfl⟩ : ∃ t, z = true :: t := by
      obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hz0
      have := hz.1
      cases a
      · simp at this
      · exact ⟨t, rfl⟩
    obtain ⟨c, bs, e⟩ := exists_gaps _ hz0 hz.2.1 (by rw [← pz, List.getLast?_reverse]; rfl)
    obtain rfl : c = 0 := by
      cases c with
      | zero => rfl
      | succ c => simp [List.replicate_succ] at e
    simp only [List.replicate_zero, List.nil_append] at e
    rw [e] at hz pz
    have hp : bs.reverse = bs := G_inj _ _ (by rw [← G_reverse, pz])
    have hn : val 2 (G bs) = n := by rw [← hz.2.2, fibValue_eq, pz]
    have hdL : d = (L bs).reverse := dual_unique hd (hn ▸ dual_L bs)
    have hL : (L bs).reverse = L bs := by
      rw [hdL, List.reverse_reverse] at pd
      exact pd.symm
    rcases classify (List.Palindrome.of_reverse_eq hp) hL with ⟨r, rfl⟩ | rfl | rfl | ⟨r, rfl⟩
    · have := val_alt r 1
      refine Or.inl ⟨r + 2, by simp, ?_⟩
      rw [show 2 * (r + 2) - 1 = 1 + 2 * r + 2 by omega, ← this, ← hn]
      simp
    · exact Or.inr ⟨3, by simp, hn ▸ by decide⟩
    · exact Or.inr ⟨4, by simp, hn ▸ by decide⟩
    · have := val_outer r
      refine Or.inr ⟨r + 5, by simp, ?_⟩
      rw [show 2 * (r + 5) - 1 = 2 * r + 9 by omega]
      omega
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · match k, hk with
      | 1, _ => exact zero_mem
      | r + 2, _ =>
        have h := val_alt r 1
        have h' : fib (2 * (r + 2) - 1) - 1 = val 2 (G (List.replicate r 0)) := by
          rw [show 2 * (r + 2) - 1 = 1 + 2 * r + 2 by omega, ← h]
          simp
        rw [h']
        exact mem_of_gaps (by simp) (by rw [L_alt, G_reverse, List.reverse_replicate])
    · match k, hk with
      | 2, _ => exact zero_mem
      | 3, _ => exact mem_of_gaps (bs := [1]) rfl rfl
      | 4, _ => exact mem_of_gaps (bs := [4]) rfl rfl
      | r + 5, _ =>
        have h := val_outer r
        have h' : 2 * fib (2 * (r + 5) - 1) - 4 = val 2 (G (2 :: (List.replicate r 0 ++ [2]))) := by
          rw [show 2 * (r + 5) - 1 = 2 * r + 9 by omega]
          omega
        rw [h']
        refine mem_of_gaps (by simp) ?_
        simp [L, M_append, M, R, M_alt_pal]

end ZeckendorfBothPalindromic

#print axioms ZeckendorfBothPalindromic.A331192_eq
#print axioms ZeckendorfBothPalindromic.existsUnique_zeckendorf
#print axioms ZeckendorfBothPalindromic.existsUnique_dualZeckendorf
