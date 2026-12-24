-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# OEIS A343312: the balanced ternary greedy sequence

Rémy Sigrist, Apr 11 2021. "Lexicographically earliest sequence of distinct nonnegative integers such
that for any n >= 0, the digits "-1" in the balanced ternary representation of a(n) correspond to
digits "+1" in that of a(n+1)."

Conjectured there ("Apparently"): the sequence preserves the number of digits in balanced ternary
representation (A134021), and the fixed points correspond to 0 and A007051 (`(3^k + 1) / 2`).

Words are lists of digits, least significant digit first.
-/

namespace BalancedTernaryGreedy

/-! ## Definitions used in the statement -/

/-- The digit of weight `3^i` in the balanced ternary representation of `n`. -/
def digit (n : ℕ) : ℕ → ℤ
  | 0 => if n % 3 = 2 then -1 else (n % 3 : ℕ)
  | i + 1 => digit ((n + 1) / 3) i

/-- A134021: the length of `n` in balanced ternary representation (`0` has length `1`). -/
def len (n : ℕ) : ℕ := if h : n ≤ 1 then 1 else len ((n + 1) / 3) + 1
decreasing_by omega

/-- Distinct terms, and each digit `-1` of `a n` sits over a digit `+1` of `a (n+1)`. -/
def Valid (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧ ∀ n i, digit (a n) i = -1 → digit (a (n + 1)) i = 1

/-- `a` is A343312: valid, and lexicographically smaller than every other valid sequence. -/
def IsA343312 (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ b, Valid b → b ≠ a → ∃ n, (∀ i < n, a i = b i) ∧ a n < b n

/-! ## Words -/

inductive Trit | n | z | p
  deriving DecidableEq

open Trit

def Trit.val : Trit → ℤ | n => -1 | z => 0 | p => 1
def Trit.neg : Trit → Trit | n => p | z => z | p => n

/-- Value of a word. -/
def val : List Trit → ℤ
  | [] => 0
  | d :: s => 3 * val s + d.val

def neg (w : List Trit) : List Trit := w.map Trit.neg

/-- `(3^m - 1) / 2`. -/
def tri : ℕ → ℤ
  | 0 => 0
  | m + 1 => 3 * tri m + 1

/-- Number of words with the same `+` positions. -/
def sz : List Trit → ℤ
  | [] => 1
  | p :: s => sz s
  | _ :: s => 2 * sz s

/-- Number of words whose set of `+` positions comes earlier. -/
def st : List Trit → ℤ
  | [] => 0
  | p :: s => 3 * st s
  | _ :: s => 3 * st s + sz s

/-- Rank among the words with the same `+` positions. -/
def ps : List Trit → ℤ
  | [] => 0
  | p :: s => ps s
  | n :: s => 2 * ps s
  | z :: s => 2 * ps s + 1

/-- Position of a word in the `V` order and in the `U` order. -/
def iV (v : List Trit) : ℤ := st v + ps v
def iU (u : List Trit) : ℤ := st (neg u) + if p ∈ u then 1 + ps (neg u) else 0

/-- Lower the rank by one inside a class. -/
def decE : List Trit → List Trit
  | [] => []
  | p :: s => p :: decE s
  | n :: s => z :: s
  | z :: s => n :: decE s

def flat (a b : Trit) (w : List Trit) : List Trit := w.map fun d => if d = a then b else if d = n then z else n

def pToN : List Trit → List Trit
  | [] => []
  | p :: s => n :: pToN s
  | _ :: s => z :: pToN s
def nToP : List Trit → List Trit
  | [] => []
  | n :: s => p :: nToP s
  | _ :: s => n :: nToP s

/-- The next class: the `+` mask of the word minus one, written with digits `-1` and `0`. -/
def decD : List Trit → List Trit
  | [] => []
  | p :: s => z :: pToN s
  | _ :: s => n :: decD s

def toV (u : List Trit) : List Trit := if p ∈ u then decE (neg u) else nToP u
def toU (v : List Trit) : List Trit := if n ∈ v then neg v else decD v

@[simp] theorem neg_nil : neg [] = [] := rfl
@[simp] theorem neg_cons (d s) : neg (d :: s) = d.neg :: neg s := rfl
@[simp] theorem neg_neg' (w) : neg (neg w) = w := by
  induction w with
  | nil => rfl
  | cons d s ih => cases d <;> simp [ih, Trit.neg]
@[simp] theorem neg_length (w) : (neg w).length = w.length := by simp [neg]
theorem p_mem_neg (w) : p ∈ neg w ↔ n ∈ w := by
  induction w with
  | nil => simp
  | cons d s ih => cases d <;> simp [ih, Trit.neg]
theorem n_mem_neg (w) : n ∈ neg w ↔ p ∈ w := by
  induction w with
  | nil => simp
  | cons d s ih => cases d <;> simp [ih, Trit.neg]
theorem val_neg (w) : val (neg w) = - val w := by
  induction w with
  | nil => rfl
  | cons d s ih => cases d <;> simp [val, ih, Trit.neg, Trit.val] <;> ring

theorem tri_nonneg (m) : 0 ≤ tri m := by
  induction m with
  | zero => simp [tri]
  | succ m ih => simp only [tri]; omega

theorem val_bound (w) : -tri w.length ≤ val w ∧ val w ≤ tri w.length := by
  induction w with
  | nil => simp [val, tri]
  | cons d s ih => cases d <;> simp only [val, tri, List.length_cons, Trit.val] <;> omega

theorem sz_pos (w) : 1 ≤ sz w := by
  induction w with
  | nil => simp [sz]
  | cons d s ih => cases d <;> simp only [sz] <;> omega

theorem st_nonneg (w) : 0 ≤ st w := by
  induction w with
  | nil => simp [st]
  | cons d s ih => have := sz_pos s; cases d <;> simp only [st] <;> omega

theorem st_sz (w) : st w + sz w ≤ 2 * tri w.length + 1 := by
  induction w with
  | nil => simp [st, sz, tri]
  | cons d s ih =>
    have := sz_pos s
    cases d <;> simp only [st, sz, tri, List.length_cons] <;> omega

theorem ps_bound (w) : 0 ≤ ps w ∧ ps w + 1 ≤ sz w := by
  induction w with
  | nil => simp [ps, sz]
  | cons d s ih => cases d <;> simp only [ps, sz] <;> omega

theorem ps_full (w) (h : n ∉ w) : ps w + 1 = sz w := by
  induction w with
  | nil => simp [ps, sz]
  | cons d s ih =>
    have := ih (fun h' => h (by simp [h']))
    cases d
    · simp at h
    all_goals simp only [ps, sz]; omega

theorem ps_lt (w) (h : n ∈ w) : ps w + 2 ≤ sz w := by
  induction w with
  | nil => simp at h
  | cons d s ih =>
    have hb := ps_bound s
    cases d
    · simp only [ps, sz]; omega
    all_goals
      have := ih (by simpa using h)
      simp only [ps, sz]; omega

theorem iV_bound (v) : 0 ≤ iV v ∧ iV v ≤ 2 * tri v.length := by
  have := st_sz v; have := ps_bound v; have := st_nonneg v
  unfold iV; omega

theorem iU_lt (u) : st (neg u) ≤ iU u ∧ iU u + 1 ≤ st (neg u) + sz (neg u) := by
  have h2 := ps_bound (neg u); have := sz_pos (neg u)
  unfold iU
  split_ifs with h
  · have := ps_lt (neg u) ((n_mem_neg u).2 h); omega
  · omega

theorem iU_bound (u) : 0 ≤ iU u ∧ iU u ≤ 2 * tri u.length := by
  have := st_sz (neg u); have := st_nonneg (neg u); have := iU_lt u
  rw [neg_length] at *; omega

/-! ## The successor maps raise the index by one -/

@[simp] theorem decE_length (w) : (decE w).length = w.length := by
  induction w with
  | nil => rfl
  | cons d s ih => cases d <;> simp [decE, ih]
@[simp] theorem pToN_length (w) : (pToN w).length = w.length := by
  induction w with
  | nil => rfl
  | cons d s ih => cases d <;> simp [pToN, ih]
@[simp] theorem nToP_length (w) : (nToP w).length = w.length := by
  induction w with
  | nil => rfl
  | cons d s ih => cases d <;> simp [nToP, ih]
@[simp] theorem decD_length (w) : (decD w).length = w.length := by
  induction w with
  | nil => rfl
  | cons d s ih => cases d <;> simp [decD, ih]
@[simp] theorem toV_length (w) : (toV w).length = w.length := by unfold toV; split_ifs <;> simp
@[simp] theorem toU_length (w) : (toU w).length = w.length := by unfold toU; split_ifs <;> simp

theorem decE_spec (w) (h : n ∈ w) :
    st (decE w) = st w ∧ sz (decE w) = sz w ∧ ps (decE w) = ps w + 1 := by
  induction w with
  | nil => simp at h
  | cons d s ih =>
    cases d
    · simp [decE, st, sz, ps]
    all_goals
      obtain ⟨h1, h2, h3⟩ := ih (by simpa using h)
      simp only [decE, st, sz, ps, h1, h2, h3]
      refine ⟨trivial, trivial, ?_⟩
      first | trivial | omega

theorem nToP_spec (u) (h : p ∉ u) : st (nToP u) = st (neg u) ∧ sz (nToP u) = sz (neg u) ∧
    ps (nToP u) = 0 := by
  induction u with
  | nil => simp [nToP, st, sz, ps]
  | cons d s ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun h' => h (by simp [h']))
    cases d
    · simp [nToP, st, sz, ps, h1, h2, h3, Trit.neg]
    · simp [nToP, st, sz, ps, h1, h2, h3, Trit.neg]
    · simp at h

theorem iV_toV (u) : iV (toV u) = iU u := by
  unfold toV iU iV
  split_ifs with h
  · obtain ⟨h1, _, h3⟩ := decE_spec (neg u) ((n_mem_neg u).2 h)
    rw [h1, h3]; ring
  · obtain ⟨h1, _, h3⟩ := nToP_spec u h
    rw [h1, h3]

theorem pToN_spec (v) (h : n ∉ v) : st (neg (pToN v)) = st v ∧ sz (neg (pToN v)) = sz v ∧
    p ∉ pToN v := by
  induction v with
  | nil => simp [pToN]
  | cons d s ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun h' => h (by simp [h']))
    cases d
    · simp at h
    all_goals simp [pToN, st, sz, h1, h2, h3, Trit.neg]

theorem decD_spec (v) (h : n ∉ v) (hp : p ∈ v) :
    st (neg (decD v)) = st v + sz v ∧ p ∉ decD v := by
  induction v with
  | nil => simp at hp
  | cons d s ih =>
    have hs : n ∉ s := fun h' => h (by simp [h'])
    cases d
    · simp at h
    · obtain ⟨h1, h3⟩ := ih hs (by simpa using hp)
      refine ⟨?_, by simp [decD, h3]⟩
      simp only [decD, neg_cons, Trit.neg, st, sz, h1]; ring
    · obtain ⟨h1, h2, h3⟩ := pToN_spec s hs
      refine ⟨?_, by simp [decD, h3]⟩
      simp only [decD, neg_cons, Trit.neg, st, sz, h1, h2]

theorem iU_toU (v) (h : n ∈ v ∨ p ∈ v) : iU (toU v) = iV v + 1 := by
  unfold toU iU iV
  split_ifs with h1 h2 h2
  · rw [neg_neg']; ring
  · exact absurd ((p_mem_neg v).2 h1) h2
  · exact absurd h2 (decD_spec v h1 (h.resolve_left h1)).2
  · have := ps_full v h1
    rw [(decD_spec v h1 (h.resolve_left h1)).1]; omega

/-! ## Compatibility and minimality on words -/

/-- Each `-1` of the first word sits over a `+1` of the second. -/
def Compat : List Trit → List Trit → Prop
  | d :: s, e :: t => (d = n → e = p) ∧ Compat s t
  | _, _ => True

theorem compat_decE (w) : Compat (neg w) (decE w) := by
  induction w with
  | nil => trivial
  | cons d s ih =>
    cases d
    · refine ⟨by simp [Trit.neg], ?_⟩
      clear ih
      induction s with
      | nil => trivial
      | cons d s ih => exact ⟨by cases d <;> simp [Trit.neg], ih⟩
    · exact ⟨by simp [Trit.neg], ih⟩
    · exact ⟨by simp, ih⟩

theorem compat_toV (u) : Compat u (toV u) := by
  unfold toV
  split_ifs with h
  · have := compat_decE (neg u); rwa [neg_neg'] at this
  · clear h
    induction u with
    | nil => trivial
    | cons d s ih => cases d <;> exact ⟨by simp, ih⟩

theorem compat_neg (v) : Compat v (neg v) := by
  induction v with
  | nil => trivial
  | cons d s ih => exact ⟨by cases d <;> simp [Trit.neg], ih⟩

theorem compat_of_no_n (v w) (h : n ∉ v) : Compat v w := by
  induction v generalizing w with
  | nil => simp [Compat]
  | cons d s ih =>
    cases w with
    | nil => trivial
    | cons e t =>
      refine ⟨fun hd => ?_, ih t (fun h' => h (by simp [h']))⟩
      subst hd; simp at h

theorem compat_toU (v) : Compat v (toU v) := by
  unfold toU
  split_ifs with h
  · exact compat_neg v
  · exact compat_of_no_n v _ h

/-- The `+` positions of the first word are `+` positions of the second. -/
def Sup : List Trit → List Trit → Prop
  | d :: s, e :: t => (d = p → e = p) ∧ Sup s t
  | _, _ => True

theorem sup_decE (w z) (hl : z.length = w.length) (h : Compat (neg w) z) : Sup (decE w) z := by
  induction w generalizing z with
  | nil => simp [decE, Sup]
  | cons d s ih =>
    cases z with
    | nil => trivial
    | cons e t =>
      obtain ⟨h1, h2⟩ := h
      cases d
      · refine ⟨by simp, ?_⟩
        clear ih h1
        have hl' : t.length = s.length := by simpa using hl
        clear hl
        induction s generalizing t with
        | nil => trivial
        | cons d s ih =>
          cases t with
          | nil => trivial
          | cons e t =>
            exact ⟨fun hd => h2.1 (by subst hd; rfl), ih t h2.2 (by simpa using hl')⟩
      · exact ⟨by simp, ih t (by simpa using hl) h2⟩
      · exact ⟨fun _ => h1 rfl, ih t (by simpa using hl) h2⟩

theorem sup_toV (u z) (hl : z.length = u.length) (h : Compat u z) : Sup (toV u) z := by
  unfold toV
  split_ifs with hp
  · exact sup_decE (neg u) z (by simpa using hl) (by rwa [neg_neg'])
  · clear hp
    induction u generalizing z with
    | nil => trivial
    | cons d s ih =>
      cases z with
      | nil => cases d <;> trivial
      | cons e t =>
        have := ih t (by simpa using hl) h.2
        cases d
        · exact ⟨fun _ => h.1 rfl, this⟩
        all_goals exact ⟨by simp, this⟩

theorem sup_toU (v z) (h : Compat v z) : Sup (toU v) z := by
  unfold toU
  split_ifs with hn
  · clear hn
    induction v generalizing z with
    | nil => trivial
    | cons d s ih =>
      cases z with
      | nil => trivial
      | cons e t => exact ⟨fun hd => h.1 (by cases d <;> simp_all [Trit.neg]), ih t h.2⟩
  · by_cases hp : p ∈ v
    · have := (decD_spec v hn hp).2
      clear h hn hp
      generalize decD v = w at this
      induction w generalizing z with
      | nil => trivial
      | cons d s ih =>
        cases z with
        | nil => trivial
        | cons e t =>
          exact ⟨fun hd => absurd (by simp [hd]) this, ih t (fun h' => this (by simp [h']))⟩
    · have : p ∉ decD v := by
        clear h hn
        induction v with
        | nil => simp [decD]
        | cons d s ih =>
          have := ih (fun h' => hp (by simp [h']))
          cases d
          · simp [decD, this]
          · simp [decD, this]
          · simp at hp
      clear h hn hp
      generalize decD v = w at this
      induction w generalizing z with
      | nil => trivial
      | cons d s ih =>
        cases z with
        | nil => trivial
        | cons e t =>
          exact ⟨fun hd => absurd (by simp [hd]) this, ih t (fun h' => this (by simp [h']))⟩

/-- Classes with more `+` positions come earlier; inside a class the order is by value. -/
theorem sup_index (v z) (hl : z.length = v.length) (h : Sup v z) :
    st z + sz z ≤ st v ∨ (st z = st v ∧ sz z = sz v ∧
      (val z < val v → ps z < ps v) ∧ (val z = val v → ps z = ps v)) := by
  induction v generalizing z with
  | nil =>
    have : z = [] := by simpa using hl
    subst this; right; simp
  | cons d s ih =>
    cases z with
    | nil => simp at hl
    | cons e t =>
      have h1 := h.1
      have := sz_pos t; have := sz_pos s
      rcases ih t (by simpa using hl) h.2 with h2 | ⟨h2, h3, h4, h5⟩
      · left
        cases d <;> cases e <;> simp only [st, sz] <;> omega
      · rcases lt_trichotomy (val t) (val s) with h6 | h6 | h6
        · have := h4 h6
          cases d <;> cases e <;> simp only [st, sz, ps, val, Trit.val] <;>
            first | omega | simp at h1
        · have := h5 h6
          cases d <;> cases e <;> simp only [st, sz, ps, val, Trit.val] <;>
            first | omega | simp at h1
        · cases d <;> cases e <;> simp only [st, sz, ps, val, Trit.val] <;>
            first | omega | simp at h1

theorem sup_neg_index (u z) (hl : z.length = u.length) (h : Sup u z) (hv : val z < val u) :
    st (neg z) + sz (neg z) ≤ st (neg u) := by
  have key : val z ≤ val u → st (neg z) + sz (neg z) ≤ st (neg u) ∨ z = u := by
    clear hv
    induction u generalizing z with
    | nil =>
      intro _; right; simpa using hl
    | cons d s ih =>
      cases z with
      | nil => simp at hl
      | cons e t =>
        intro hv
        have h1 := h.1
        have := sz_pos (neg t); have := sz_pos (neg s)
        have hts : val t ≤ val s := by
          cases d <;> cases e <;> simp only [val, Trit.val] at hv <;> omega
        rcases ih t (by simpa using hl) h.2 hts with h2 | h2
        · left
          cases d <;> cases e <;> simp only [st, sz, neg_cons, Trit.neg] <;> omega
        · subst h2
          cases d <;> cases e <;>
            simp only [st, sz, neg_cons, Trit.neg, val, Trit.val] at * <;>
            first
              | (right; trivial)
              | (left; omega)
  rcases key hv.le with h1 | h1
  · exact h1
  · subst h1; omega

theorem toV_min (u z) (hl : z.length = u.length) (h : Compat u z) (hv : val z < val (toV u)) :
    iV z < iU u := by
  rw [← iV_toV]
  have hb := ps_bound z; have hb' := ps_bound (toV u)
  unfold iV
  rcases sup_index (toV u) z (by simpa using hl) (sup_toV u z hl h) with h1 | ⟨h1, _, h3, _⟩
  · omega
  · have := h3 hv; omega

theorem toU_min (v z) (hv0 : n ∈ v ∨ p ∈ v) (hl : z.length = v.length) (h : Compat v z)
    (hv : val z < val (toU v)) : iU z ≤ iV v := by
  have h1 := sup_neg_index (toU v) z (by simpa using hl) (sup_toU v z h) hv
  have h2 := iU_lt z; have h3 := iU_lt (toU v); have h4 := iU_toU v hv0
  omega

/-! ## Surjectivity of the successor maps -/

def incE : List Trit → List Trit
  | [] => []
  | p :: s => p :: incE s
  | z :: s => n :: s
  | n :: s => z :: incE s

theorem decE_incE (w) (h : z ∈ w) : decE (incE w) = w ∧ n ∈ incE w := by
  induction w with
  | nil => simp at h
  | cons d s ih =>
    cases d
    · have := ih (by simpa using h); simp [incE, decE, this]
    · simp [incE, decE]
    · have := ih (by simpa using h); simp [incE, decE, this]

theorem toV_surj (v) : ∃ u, u.length = v.length ∧ toV u = v := by
  by_cases h : z ∈ v
  · obtain ⟨h1, h2⟩ := decE_incE v h
    refine ⟨neg (incE v), ?_, ?_⟩
    · rw [neg_length, ← decE_length, h1]
    · unfold toV; rw [ite_eq_left ((p_mem_neg _).2 h2), neg_neg', h1]
  · refine ⟨pToN v, by simp, ?_⟩
    have hp : p ∉ pToN v ∧ nToP (pToN v) = v := by
      induction v with
      | nil => simp [pToN, nToP]
      | cons d s ih =>
        have := ih (fun h' => h (by simp [h']))
        cases d <;> simp_all [pToN, nToP]
    unfold toV; rw [ite_eq_right hp.1, hp.2]

def incD : List Trit → List Trit
  | [] => []
  | z :: s => p :: nToZ s
  | _ :: s => z :: incD s
where nToZ : List Trit → List Trit
  | [] => []
  | n :: s => p :: nToZ s
  | _ :: s => z :: nToZ s

theorem nToZ_spec (w) (h : p ∉ w) : pToN (incD.nToZ w) = w ∧ n ∉ incD.nToZ w := by
  induction w with
  | nil => simp [pToN, incD.nToZ]
  | cons d s ih =>
    have := ih (fun h' => h (by simp [h']))
    cases d <;> simp_all [pToN, incD.nToZ]

theorem decD_incD (w) (h : p ∉ w) (hz : z ∈ w) :
    decD (incD w) = w ∧ n ∉ incD w ∧ p ∈ incD w := by
  induction w with
  | nil => simp at hz
  | cons d s ih =>
    have hs : p ∉ s := fun h' => h (by simp [h'])
    cases d
    · have := ih hs (by simpa using hz); simp [incD, decD, this]
    · have := nToZ_spec s hs; simp [incD, decD, this]
    · simp at h

theorem toU_surj (u) (h : z ∈ u ∨ p ∈ u) :
    ∃ v, v.length = u.length ∧ (n ∈ v ∨ p ∈ v) ∧ toU v = u := by
  by_cases hp : p ∈ u
  · refine ⟨neg u, by simp, Or.inl ((n_mem_neg u).2 hp), ?_⟩
    unfold toU; rw [ite_eq_left ((n_mem_neg u).2 hp), neg_neg']
  · obtain ⟨h1, h2, h3⟩ := decD_incD u hp (h.resolve_right hp)
    refine ⟨incD u, by rw [← decD_length, h1], Or.inr h3, ?_⟩
    unfold toU; rw [ite_eq_right h2, h1]

/-! ## Constant words -/

theorem all_z (v : List Trit) (h : ¬ (n ∈ v ∨ p ∈ v)) : v = List.replicate v.length z := by
  rw [List.eq_replicate_iff]
  refine ⟨rfl, fun b hb => ?_⟩
  cases b
  · exact absurd (Or.inl hb) h
  · rfl
  · exact absurd (Or.inr hb) h

theorem all_n (v : List Trit) (h : ¬ (z ∈ v ∨ p ∈ v)) : v = List.replicate v.length n := by
  rw [List.eq_replicate_iff]
  refine ⟨rfl, fun b hb => ?_⟩
  cases b
  · rfl
  · exact absurd (Or.inl hb) h
  · exact absurd (Or.inr hb) h

theorem zeros (m) : val (List.replicate m z) = 0 ∧ iV (List.replicate m z) = 2 * tri m := by
  have : st (List.replicate m z) + sz (List.replicate m z) = 2 * tri m + 1 := by
    induction m with
    | zero => simp [st, sz, tri]
    | succ m ih => simp only [List.replicate_succ, st, sz, tri]; omega
  constructor
  · induction m with
    | zero => rfl
    | succ m ih => simp_all [List.replicate_succ, val, Trit.val, st, sz, tri]; omega
  · have h2 := ps_full (List.replicate m z) (by simp [List.mem_replicate])
    unfold iV; omega

theorem ns (m) : val (List.replicate m n) = -tri m ∧ iU (List.replicate m n) = 0 := by
  constructor
  · induction m with
    | zero => rfl
    | succ m ih => simp only [List.replicate_succ, val, Trit.val, tri, ih]; ring
  · have : st (neg (List.replicate m n)) = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => simp only [List.replicate_succ, neg_cons, Trit.neg, st, ih]; rfl
    unfold iU; rw [this, ite_eq_right (by simp [List.mem_replicate])]; rfl

/-! ## The inequality behind the fixed points -/

/-- The value rank `val u + tri m` of a word is at most twice the start of its class. -/
theorem rank_le (u) : val u + tri u.length ≤ 2 * st (neg u) ∧
    (val u + tri u.length = 2 * st (neg u) → p ∉ u → u = List.replicate u.length n) := by
  induction u with
  | nil => simp [val, tri, st]
  | cons d s ih =>
    obtain ⟨h1, h2⟩ := ih
    have := sz_pos (neg s)
    cases d <;>
      simp only [val, tri, st, neg_cons, Trit.neg, Trit.val, List.length_cons] <;>
      refine ⟨by omega, fun h3 h4 => ?_⟩
    · rw [List.replicate_succ, ← h2 (by omega) (fun h' => h4 (by simp [h']))]
    · omega
    · simp at h4

theorem rank_iU (u) (h : val u + tri u.length = 2 * iU u) : u = List.replicate u.length n := by
  have h1 := rank_le u
  have h2 := ps_bound (neg u)
  unfold iU at h
  split_ifs at h with hp
  · omega
  · exact h1.2 (by omega) hp

/-! ## States: every nonnegative integer, its index, and its successor -/

/-- `zero` is `0`; `one K` is `1 0^K`; `A r u` is `1 0^r T u`; `B r v` is `1 0^r 1 v`. -/
inductive S
  | zero
  | one (K : ℕ)
  | A (r : ℕ) (u : List Trit)
  | B (r : ℕ) (v : List Trit)

namespace S

/-- The full word, least significant digit first. -/
def word : S → List Trit
  | zero => []
  | one K => List.replicate K z ++ [p]
  | A r u => u ++ n :: (List.replicate r z ++ [p])
  | B r v => v ++ p :: (List.replicate r z ++ [p])

def value : S → ℤ
  | zero => 0
  | one K => 2 * tri K + 1
  | A r u => 2 * tri (r + 1 + u.length) - 2 * tri u.length + val u
  | B r v => 2 * tri (r + 1 + v.length) + 2 * tri v.length + 2 + val v

def idx : S → ℤ
  | zero => 0
  | one K => 3 * tri K + 1
  | A r u => 3 * tri (r + 1 + u.length) - 6 * tri u.length - 1 + 2 * iU u
  | B r v => 3 * tri (r + 1 + v.length) - 6 * tri v.length + 2 * iV v

def next : S → S
  | zero => one 0
  | one K => A 0 (List.replicate K n)
  | A r u => B r (toV u)
  | B r v => if n ∈ v ∨ p ∈ v then A r (toU v) else
      match v.length with
      | 0 => one (r + 1)
      | m + 1 => A (r + 1) (List.replicate m n)

/-- Weight of the leading digit; `K + 1` is the number of digits. -/
def top : S → ℕ
  | zero => 0
  | one K => K
  | A r u => r + 1 + u.length
  | B r v => r + 1 + v.length


theorem value_zero : value zero = 0 := rfl
theorem value_one (K) : value (one K) = 2 * tri K + 1 := rfl
theorem value_A (r u) : value (A r u) =
    2 * tri (r + 1 + u.length) - 2 * tri u.length + val u := rfl
theorem value_B (r v) : value (B r v) =
    2 * tri (r + 1 + v.length) + 2 * tri v.length + 2 + val v := rfl
theorem idx_zero : idx zero = 0 := rfl
theorem idx_one (K) : idx (one K) = 3 * tri K + 1 := rfl
theorem idx_A (r u) : idx (A r u) =
    3 * tri (r + 1 + u.length) - 6 * tri u.length - 1 + 2 * iU u := rfl
theorem idx_B (r v) : idx (B r v) =
    3 * tri (r + 1 + v.length) - 6 * tri v.length + 2 * iV v := rfl
theorem top_one (K) : top (one K) = K := rfl
theorem top_A (r u) : top (A r u) = r + 1 + u.length := rfl
theorem top_B (r v) : top (B r v) = r + 1 + v.length := rfl
theorem next_zero : next zero = one 0 := rfl
theorem next_one (K) : next (one K) = A 0 (List.replicate K n) := rfl
theorem next_A (r u) : next (A r u) = B r (toV u) := rfl
theorem next_B (r v) : next (B r v) = if n ∈ v ∨ p ∈ v then A r (toU v) else
    match v.length with
    | 0 => one (r + 1)
    | m + 1 => A (r + 1) (List.replicate m n) := rfl

end S

open S

theorem tri_mono {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b := by
  induction h with
  | refl => rfl
  | step _ ih => have := tri_nonneg a; simp only [tri]; omega

theorem tri_lt {a b : ℕ} (h : a < b) : 3 * tri a + 1 ≤ tri b := tri_mono (a := a + 1) h

theorem val_append (w w') : val (w ++ w') = val w + (2 * tri w.length + 1) * val w' := by
  induction w with
  | nil => simp [val, tri]
  | cons d s ih => simp only [List.cons_append, val, List.length_cons, tri, ih]; ring

theorem tri_add (a b) : 2 * tri (a + b) + 1 = (2 * tri a + 1) * (2 * tri b + 1) := by
  induction a with
  | zero => simp [tri]
  | succ a ih => rw [Nat.succ_add]; simp only [tri]; linarith

theorem word_val (s : S) : val s.word = s.value := by
  have hrep : ∀ r, val (List.replicate r z ++ [p]) = 2 * tri r + 1 := fun r => by
    rw [val_append, (zeros r).1]; simp [val, Trit.val]
  cases s with
  | zero => rfl
  | one K => exact hrep K
  | A r u =>
    have := tri_add (r + 1) u.length
    simp only [word, value_zero, value_one, value_A, value_B, val_append, val, hrep, Trit.val]
    simp only [tri] at this ⊢; linarith
  | B r u =>
    have := tri_add (r + 1) u.length
    simp only [word, value_zero, value_one, value_A, value_B, val_append, val, hrep, Trit.val]
    simp only [tri] at this ⊢; linarith

theorem word_length (s : S) (h : s ≠ zero) : s.word.length = s.top + 1 := by
  cases s <;> simp [word, top_one, top_A, top_B] at * <;> omega

/-- Values and indices of `(K+1)`-digit numbers fill the same block. -/
theorem block (s : S) (h : s ≠ zero) :
    (tri s.top + 1 ≤ s.value ∧ s.value ≤ 3 * tri s.top + 1) ∧
    (tri s.top + 1 ≤ s.idx ∧ s.idx ≤ 3 * tri s.top + 1) := by
  cases s with
  | zero => exact absurd rfl h
  | one K => have := tri_nonneg K; simp only [value_zero, value_one, value_A, value_B, idx_zero, idx_one, idx_A, idx_B, top_one, top_A, top_B]; omega
  | A r u =>
    have h1 := val_bound u; have h2 := iU_bound u; have h3 := tri_nonneg u.length
    have h4 := tri_lt (show u.length < r + 1 + u.length by omega)
    simp only [value_zero, value_one, value_A, value_B, idx_zero, idx_one, idx_A, idx_B, top_one, top_A, top_B]; omega
  | B r u =>
    have h1 := val_bound u; have h2 := iV_bound u; have h3 := tri_nonneg u.length
    have h4 := tri_lt (show u.length < r + 1 + u.length by omega)
    simp only [value_zero, value_one, value_A, value_B, idx_zero, idx_one, idx_A, idx_B, top_one, top_A, top_B]; omega

theorem idx_next (s : S) : s.next.idx = s.idx + 1 := by
  cases s with
  | zero => simp [next_zero, next_one, next_A, next_B, idx_zero, idx_one, idx_A, idx_B, tri]
  | one K => simp only [next_zero, next_one, next_A, next_B, idx_zero, idx_one, idx_A, idx_B, (ns K).2, List.length_replicate, Nat.zero_add, Nat.add_comm 1, tri]; ring
  | A r u => simp only [next_zero, next_one, next_A, next_B, idx_zero, idx_one, idx_A, idx_B, iV_toV, toV_length]; ring
  | B r v =>
    rw [next_B]
    split_ifs with h
    · simp only [idx_zero, idx_one, idx_A, idx_B, iU_toU v h, toU_length]; ring
    · have h1 := all_z v h
      have h2 := (zeros v.length).2
      rw [← h1] at h2
      split
      · next h3 => simp only [idx_zero, idx_one, idx_A, idx_B, h2, h3, tri, Nat.add_zero]; ring
      · next m h3 =>
        simp only [idx_zero, idx_one, idx_A, idx_B, h2, h3, (ns m).2, List.length_replicate]
        rw [show r + 1 + (m + 1) = r + 1 + 1 + m by omega]
        simp only [tri]; ring

theorem next_surj (s : S) (h : s ≠ zero) : ∃ t, S.next t = s := by
  cases s with
  | zero => exact absurd rfl h
  | one K =>
    cases K with
    | zero => exact ⟨zero, rfl⟩
    | succ r => exact ⟨B r [], by simp [next_zero, next_one, next_A, next_B]⟩
  | A r u =>
    by_cases hu : z ∈ u ∨ p ∈ u
    · obtain ⟨v, _, h2, h3⟩ := toU_surj u hu
      exact ⟨B r v, by simp [next_zero, next_one, next_A, next_B, h2, h3]⟩
    · have h1 := all_n u hu
      cases r with
      | zero => exact ⟨one u.length, by simp only [next_zero, next_one, next_A, next_B]; rw [← h1]⟩
      | succ r =>
        refine ⟨B r (List.replicate (u.length + 1) z), ?_⟩
        rw [next_B, ite_eq_right (by simp [List.mem_replicate])]
        simp only [List.length_replicate]
        rw [← h1]
  | B r v =>
    obtain ⟨u, _, h2⟩ := toV_surj v
    exact ⟨A r u, by simp [next_zero, next_one, next_A, next_B, h2]⟩

/-- The state after `k` steps. -/
def seq : ℕ → S
  | 0 => zero
  | k + 1 => (seq k).next

theorem idx_seq (k : ℕ) : (seq k).idx = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [seq, idx_next, ih]; push_cast; ring

theorem idx_pos (s : S) (h : s ≠ zero) : 1 ≤ s.idx := by
  have := (block s h).2.1; have := tri_nonneg s.top; omega

theorem seq_of_idx (k : ℕ) (s : S) (h : s.idx = k) : seq k = s := by
  induction k generalizing s with
  | zero =>
    by_contra h0
    have := idx_pos s (fun h' => h0 h'.symm)
    simp at h; omega
  | succ k ih =>
    have h0 : s ≠ zero := by rintro rfl; simp only [idx_zero, idx_one, idx_A, idx_B] at h; push_cast at h; omega
    obtain ⟨t, rfl⟩ := next_surj s h0
    rw [idx_next] at h
    simp only [seq]; rw [ih t (by push_cast at h; omega)]

/-- Every nonnegative integer is the value of a state. -/
theorem value_surj (x : ℕ) : ∃ s : S, s.value = x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.lt_or_ge x 2 with h | h
    · interval_cases x
      · exact ⟨zero, rfl⟩
      · exact ⟨one 0, by simp [value_zero, value_one, value_A, value_B, tri]⟩
    · obtain ⟨s, hs⟩ := ih ((x + 1) / 3) (by omega)
      have hx : ∃ d : Trit, (x : ℤ) = 3 * s.value + d.val := by
        rw [hs]
        rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h' | h' | h'
        · exact ⟨z, by simp only [Trit.val]; omega⟩
        · exact ⟨p, by simp only [Trit.val]; omega⟩
        · exact ⟨n, by simp only [Trit.val]; omega⟩
      obtain ⟨d, hd⟩ := hx
      cases s with
      | zero => simp only [value_zero, value_one, value_A, value_B] at hs; omega
      | one K =>
        cases d
        · exact ⟨A K [], by rw [hd]; simp only [value_zero, value_one, value_A, value_B, val, List.length_nil, Nat.add_zero, tri, Trit.val]; ring⟩
        · exact ⟨one (K + 1), by rw [hd]; simp only [value_zero, value_one, value_A, value_B, tri, Trit.val]; ring⟩
        · exact ⟨B K [], by rw [hd]; simp only [value_zero, value_one, value_A, value_B, val, List.length_nil, Nat.add_zero, tri, Trit.val]; ring⟩
      | A r u =>
        exact ⟨A r (d :: u), by rw [hd]; simp only [value_zero, value_one, value_A, value_B, val, List.length_cons, ← Nat.add_assoc, tri]; ring⟩
      | B r u =>
        exact ⟨B r (d :: u), by rw [hd]; simp only [value_zero, value_one, value_A, value_B, val, List.length_cons, ← Nat.add_assoc, tri]; ring⟩

/-! ## Digits -/

theorem digit_zero (i) : digit 0 i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [digit] using ih

theorem digit_word (w : List Trit) (x : ℕ) (h : val w = x) (i : ℕ) :
    digit x i = (w.getD i z).val := by
  induction w generalizing x i with
  | nil =>
    have : x = 0 := by simp only [val] at h; omega
    subst this; simp [digit_zero, Trit.val]
  | cons d s ih =>
    simp only [val] at h
    cases i with
    | zero =>
      simp only [digit, List.getD_cons_zero]
      cases d <;> simp only [Trit.val] at * <;> split_ifs <;> omega
    | succ i =>
      simp only [digit, List.getD_cons_succ]
      exact ih _ (by cases d <;> simp only [Trit.val] at h <;> omega) i

theorem compat_iff (w w' : List Trit) (hl : w.length = w'.length) :
    Compat w w' ↔ ∀ i, (w.getD i z).val = -1 → (w'.getD i z).val = 1 := by
  induction w generalizing w' with
  | nil => simp [Compat, Trit.val]
  | cons d s ih =>
    cases w' with
    | nil => simp at hl
    | cons e t =>
      have := ih t (by simpa using hl)
      constructor
      · rintro ⟨h1, h2⟩ i hi
        cases i with
        | zero =>
          simp only [List.getD_cons_zero] at *
          rw [h1 (by cases d <;> simp_all [Trit.val])]; rfl
        | succ i => simp only [List.getD_cons_succ] at *; exact this.1 h2 i hi
      · intro h
        refine ⟨fun hd => ?_, this.2 fun i hi => by simpa using h (i + 1) (by simpa using hi)⟩
        have := h 0 (by simp [hd, Trit.val])
        cases e <;> simp_all [Trit.val]

/-- Digit condition between two states. -/
def Good (s t : S) : Prop :=
  ∀ i, (s.word.getD i z).val = -1 → (t.word.getD i z).val = 1

theorem compat_append (a b c d : List Trit) (h : a.length = b.length) :
    Compat (a ++ c) (b ++ d) ↔ Compat a b ∧ Compat c d := by
  induction a generalizing b with
  | nil =>
    have : b = [] := by simpa using h.symm
    subst this; simp [Compat]
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b => simp only [List.cons_append, Compat, ih b (by simpa using h), and_assoc]

theorem no_n_top (r : ℕ) : n ∉ List.replicate r z ++ [p] := by simp [List.mem_replicate]

theorem good_of_no_n (s t : S) (h : n ∉ s.word) : Good s t := by
  intro i hi
  exfalso
  rcases lt_or_ge i s.word.length with h1 | h1
  · rw [List.getD_eq_getElem _ _ h1] at hi
    have h2 := List.getElem_mem h1
    generalize s.word[i] = e at *
    cases e <;> simp_all [Trit.val]
  · rw [List.getD_eq_default _ _ h1] at hi; simp [Trit.val] at hi

theorem good_next (s : S) : Good s s.next := by
  cases s with
  | zero => exact good_of_no_n _ _ (by simp [word])
  | one K => exact good_of_no_n _ _ (no_n_top K)
  | A r u =>
    apply (compat_iff _ _ (by simp [word, next_zero, next_one, next_A, next_B])).1
    simp only [word, next_zero, next_one, next_A, next_B]
    rw [compat_append _ _ _ _ (by simp)]
    exact ⟨compat_toV u, by simp, compat_of_no_n _ _ (no_n_top r)⟩
  | B r v =>
    by_cases h : n ∈ v ∨ p ∈ v
    · simp only [next_zero, next_one, next_A, next_B, ite_eq_left h]
      apply (compat_iff _ _ (by simp [word])).1
      simp only [word]
      rw [compat_append _ _ _ _ (by simp)]
      exact ⟨compat_toU v, by simp, compat_of_no_n _ _ (no_n_top r)⟩
    · refine good_of_no_n _ _ ?_
      have : n ∉ v := fun h' => h (Or.inl h')
      simp [word, this, List.mem_replicate]

/-- The digit `T` of `A r u` at position `|u|` constrains any compatible number. -/
theorem good_at (r u) (t : S) (h : Good (A r u) t) : (t.word.getD u.length z) = p := by
  have := h u.length (by simp [word, Trit.val])
  generalize t.word.getD u.length z = e at *
  cases e <;> simp_all [Trit.val]

theorem getD_mid (u : List Trit) (d : Trit) (r k : ℕ) (hk : k < r) :
    (u ++ d :: (List.replicate r z ++ [p])).getD (u.length + 1 + k) z = z := by
  rw [List.getD_append_right _ _ _ _ (by omega)]
  rw [show u.length + 1 + k - u.length = k + 1 by omega, List.getD_cons_succ,
    List.getD_append _ _ _ _ (by simpa using hk)]
  simp

/-- **Greedy step.** A smaller number that could follow `s` has been used already. -/
theorem next_min (s t : S) (hg : Good s t) (hv : t.value < s.next.value) : t.idx ≤ s.idx := by
  by_cases ht0 : t = zero
  · subst ht0
    by_cases hs : s = zero
    · subst hs; rfl
    · have := idx_pos s hs; simp only [idx_zero, idx_one, idx_A, idx_B]; omega
  by_cases hs0 : s = zero
  · subst hs0
    have := (block t ht0).1.1; have := tri_nonneg t.top
    simp only [next_zero, next_one, next_A, next_B, value_zero, value_one, value_A, value_B, tri] at hv; omega
  have bt := block t ht0
  have bs := block s hs0
  rcases Nat.lt_or_ge t.top s.top with hlt | hge
  · have := tri_lt hlt; omega
  cases s with
  | zero => exact absurd rfl hs0
  | one K =>
    simp only [next_zero, next_one, next_A, next_B, value_zero, value_one, value_A, value_B, (ns K).1, List.length_replicate, Nat.zero_add, Nat.add_comm 1, tri] at hv
    simp only [top_one, top_A, top_B, idx_zero, idx_one, idx_A, idx_B] at *
    have : t.top = K := by
      by_contra hne
      have := tri_lt (show K < t.top by omega); omega
    rw [this] at bt; omega
  | A r u =>
    have hat := good_at r u t hg
    have hvb := val_bound (toV u)
    simp only [toV_length] at hvb
    have hu := tri_nonneg u.length
    have hur := tri_lt (show u.length < r + 1 + u.length by omega)
    have htop : t.top = r + 1 + u.length := by
      by_contra hne
      have := tri_lt (show r + 1 + u.length < t.top by simp only [top_one, top_A, top_B] at hge; omega)
      simp only [next_zero, next_one, next_A, next_B, value_zero, value_one, value_A, value_B, toV_length] at hv; omega
    have hiu := iU_bound u
    cases t with
    | zero => exact absurd rfl ht0
    | one K =>
      simp only [top_one, top_A, top_B] at htop
      simp only [word] at hat
      rw [List.getD_append _ _ _ _ (by simp; omega)] at hat
      simp at hat
    | A r' u' =>
      simp only [top_one, top_A, top_B] at htop
      rcases lt_trichotomy u'.length u.length with h | h | h
      · simp only [word] at hat
        rw [show u.length = u'.length + 1 + (u.length - u'.length - 1) by omega,
          getD_mid _ _ _ _ (by omega)] at hat
        simp at hat
      · simp only [word] at hat
        rw [← h] at hat; simp at hat
      · have := tri_lt h; have := iU_bound u'
        simp only [idx_zero, idx_one, idx_A, idx_B, htop]; omega
    | B r' v' =>
      simp only [top_one, top_A, top_B] at htop
      rcases lt_trichotomy v'.length u.length with h | h | h
      · simp only [word] at hat
        rw [show u.length = v'.length + 1 + (u.length - v'.length - 1) by omega,
          getD_mid _ _ _ _ (by omega)] at hat
        simp at hat
      · have hr : r' = r := by omega
        subst hr
        have hc := (compat_iff _ _ (by simp [word, h])).2 hg
        simp only [word] at hc
        rw [compat_append _ _ _ _ h.symm] at hc
        have := toV_min u v' h hc.1 (by simp only [next_zero, next_one, next_A, next_B, value_zero, value_one, value_A, value_B, toV_length, h] at hv; omega)
        simp only [idx_zero, idx_one, idx_A, idx_B, h]; omega
      · have := tri_lt h; have := iV_bound v'
        simp only [idx_zero, idx_one, idx_A, idx_B, htop]; omega
  | B r v =>
    have hu := tri_nonneg v.length
    have hur := tri_lt (show v.length < r + 1 + v.length by omega)
    have hiv := iV_bound v
    by_cases h0 : n ∈ v ∨ p ∈ v
    · simp only [next_zero, next_one, next_A, next_B, ite_eq_left h0, value_zero, value_one, value_A, value_B, toU_length] at hv
      have hvb := val_bound (toU v)
      simp only [toU_length] at hvb
      have htop : t.top = r + 1 + v.length := by
        by_contra hne
        have := tri_lt (show r + 1 + v.length < t.top by simp only [top_one, top_A, top_B] at hge; omega)
        omega
      cases t with
      | zero => exact absurd rfl ht0
      | one K => simp only [top_one, top_A, top_B] at htop; subst htop; simp only [value_zero, value_one, value_A, value_B] at hv; omega
      | A r' u' =>
        simp only [top_one, top_A, top_B] at htop
        have hb' := val_bound u'
        rcases lt_trichotomy u'.length v.length with h | h | h
        · have := tri_lt h; simp only [value_zero, value_one, value_A, value_B, htop] at hv; omega
        · have hr : r' = r := by omega
          subst hr
          have hc := (compat_iff _ _ (by simp [word, h])).2 hg
          simp only [word] at hc
          rw [compat_append _ _ _ _ h.symm] at hc
          have := toU_min v u' h0 h hc.1 (by simp only [value_zero, value_one, value_A, value_B, h] at hv; omega)
          simp only [idx_zero, idx_one, idx_A, idx_B, h]; omega
        · have := tri_lt h; have := iU_bound u'
          simp only [idx_zero, idx_one, idx_A, idx_B, htop]; omega
      | B r' v' =>
        simp only [top_one, top_A, top_B] at htop
        have hb' := val_bound v'
        have := tri_nonneg v'.length
        simp only [value_zero, value_one, value_A, value_B, htop] at hv; omega
    · have h1 := all_z v h0
      have h2 := (zeros v.length).2
      rw [← h1] at h2
      have hnv : (S.next (B r v)).value ≤ 2 * tri (r + 1 + v.length) + 1 := by
        simp only [next_zero, next_one, next_A, next_B, ite_eq_right h0]
        split
        · next h3 => simp [value_zero, value_one, value_A, value_B, h3]
        · next m h3 =>
          have := tri_nonneg m
          simp only [value_zero, value_one, value_A, value_B, (ns m).1, List.length_replicate, h3]
          rw [show r + 1 + (m + 1) = r + 1 + 1 + m by omega]; omega
      have htop : t.top = r + 1 + v.length := by
        by_contra hne
        have := tri_lt (show r + 1 + v.length < t.top by simp only [top_one, top_A, top_B] at hge; omega)
        omega
      cases t with
      | zero => exact absurd rfl ht0
      | one K =>
        simp only [top_one, top_A, top_B] at htop
        subst htop
        simp only [value_zero, value_one, value_A, value_B] at hv; omega
      | A r' u' =>
        simp only [top_one, top_A, top_B] at htop
        have hb' := val_bound u'
        have hi' := iU_bound u'
        rcases Nat.lt_or_ge u'.length v.length with h | h
        · exfalso
          simp only [next_zero, next_one, next_A, next_B, ite_eq_right h0] at hv
          split at hv
          · next h3 => omega
          · next m h3 =>
            have := tri_mono (show u'.length ≤ m by omega)
            have := tri_nonneg m
            simp only [value_zero, value_one, value_A, value_B, (ns m).1, List.length_replicate, htop, h3] at hv
            rw [show r + 1 + (m + 1) = r + 1 + 1 + m by omega] at hv; omega
        · have := tri_mono h
          simp only [idx_zero, idx_one, idx_A, idx_B, htop, h2]; omega
      | B r' v' =>
        simp only [top_one, top_A, top_B] at htop
        have hb' := val_bound v'
        have := tri_nonneg v'.length
        simp only [value_zero, value_one, value_A, value_B, htop] at hv; omega

/-! ## The sequence -/

theorem val_inj (w w' : List Trit) (hl : w.length = w'.length) (h : val w = val w') : w = w' := by
  induction w generalizing w' with
  | nil => simpa using hl.symm
  | cons d s ih =>
    cases w' with
    | nil => simp at hl
    | cons e t =>
      have : val s = val t ∧ d = e := by
        cases d <;> cases e <;> simp only [val, Trit.val] at h <;> simp <;> omega
      rw [this.2, ih t (by simpa using hl) this.1]

theorem value_inj (s t : S) (h : s.value = t.value) : s = t := by
  by_cases hs : s = zero
  · subst hs
    by_contra ht
    have := (block t (Ne.symm ht)).1.1; have := tri_nonneg t.top
    simp only [value_zero, value_one, value_A, value_B] at h; omega
  by_cases ht : t = zero
  · subst ht
    have := (block s hs).1.1; have := tri_nonneg s.top
    simp only [value_zero, value_one, value_A, value_B] at h; omega
  have bs := (block s hs).1
  have bt := (block t ht).1
  have htop : s.top = t.top := by
    rcases lt_trichotomy s.top t.top with h1 | h1 | h1
    · have := tri_lt h1; omega
    · exact h1
    · have := tri_lt h1; omega
  cases s with
  | zero => exact absurd rfl hs
  | one K =>
    cases t with
    | zero => exact absurd rfl ht
    | one K' => simp only [top_one, top_A, top_B] at htop; rw [htop]
    | A r u =>
      have := val_bound u; have := tri_nonneg u.length
      simp only [top_one, top_A, top_B] at htop; simp only [value_zero, value_one, value_A, value_B, htop] at h; omega
    | B r u =>
      have := val_bound u; have := tri_nonneg u.length
      simp only [top_one, top_A, top_B] at htop; simp only [value_zero, value_one, value_A, value_B, htop] at h; omega
  | A r u =>
    have := val_bound u; have := tri_nonneg u.length
    cases t with
    | zero => exact absurd rfl ht
    | one K' => simp only [top_one, top_A, top_B] at htop; simp only [value_zero, value_one, value_A, value_B, htop] at h; omega
    | A r' u' =>
      have := val_bound u'; have := tri_nonneg u'.length
      simp only [top_one, top_A, top_B] at htop; simp only [value_zero, value_one, value_A, value_B, htop] at h
      have hl : u.length = u'.length := by
        rcases lt_trichotomy u.length u'.length with h1 | h1 | h1
        · have := tri_lt h1; omega
        · exact h1
        · have := tri_lt h1; omega
      rw [hl] at h
      rw [val_inj u u' hl (by omega), show r = r' by omega]
    | B r' u' =>
      have := val_bound u'; have := tri_nonneg u'.length
      simp only [top_one, top_A, top_B] at htop; simp only [value_zero, value_one, value_A, value_B, htop] at h; omega
  | B r u =>
    have := val_bound u; have := tri_nonneg u.length
    cases t with
    | zero => exact absurd rfl ht
    | one K' => simp only [top_one, top_A, top_B] at htop; simp only [value_zero, value_one, value_A, value_B, htop] at h; omega
    | B r' u' =>
      have := val_bound u'; have := tri_nonneg u'.length
      simp only [top_one, top_A, top_B] at htop; simp only [value_zero, value_one, value_A, value_B, htop] at h
      have hl : u.length = u'.length := by
        rcases lt_trichotomy u.length u'.length with h1 | h1 | h1
        · have := tri_lt h1; omega
        · exact h1
        · have := tri_lt h1; omega
      rw [hl] at h
      rw [val_inj u u' hl (by omega), show r = r' by omega]
    | A r' u' =>
      have := val_bound u'; have := tri_nonneg u'.length
      simp only [top_one, top_A, top_B] at htop; simp only [value_zero, value_one, value_A, value_B, htop] at h; omega

/-- The explicit sequence. -/
def a (k : ℕ) : ℕ := (seq k).value.toNat

theorem a_cast (k : ℕ) : (a k : ℤ) = (seq k).value := by
  have : 0 ≤ (seq k).value := by
    by_cases h : seq k = zero
    · rw [h]; rfl
    · have := (block _ h).1.1; have := tri_nonneg (seq k).top; omega
  unfold a; omega

theorem digit_a (k i : ℕ) : digit (a k) i = ((seq k).word.getD i z).val :=
  digit_word _ _ (by rw [word_val, a_cast]) i

theorem a_injective : Function.Injective a := by
  intro j k h
  have h1 : (seq j).value = (seq k).value := by rw [← a_cast, ← a_cast, h]
  have h2 := congrArg S.idx (value_inj _ _ h1)
  rw [idx_seq, idx_seq] at h2; exact_mod_cast h2

theorem a_valid : Valid a := by
  refine ⟨a_injective, fun k i h => ?_⟩
  rw [digit_a] at h ⊢
  exact good_next (seq k) i h

theorem a_surjective : Function.Surjective a := by
  intro x
  obtain ⟨s, hs⟩ := value_surj x
  have h0 : 0 ≤ s.idx := by
    by_cases h : s = zero
    · rw [h]; rfl
    · have := idx_pos s h; omega
  refine ⟨s.idx.toNat, ?_⟩
  have := seq_of_idx s.idx.toNat s (by omega)
  unfold a; rw [this, hs]; rfl

theorem a_isA343312 : IsA343312 a := by
  classical
  refine ⟨a_valid, fun b hb hne => ?_⟩
  have hex : ∃ m, a m ≠ b m := by
    by_contra h
    push Not at h
    exact hne (funext fun m => (h m).symm)
  have hmin : ∀ i < Nat.find hex, a i = b i := fun i hi => not_not.1 (Nat.find_min hex hi)
  have hdiff := Nat.find_spec hex
  refine ⟨Nat.find hex, hmin, ?_⟩
  generalize Nat.find hex = m at *
  rcases lt_trichotomy (a m) (b m) with h | h | h
  · exact h
  · exact absurd h hdiff
  · exfalso
    cases m with
    | zero => have : a 0 = 0 := rfl
              omega
    | succ k =>
      obtain ⟨t, ht⟩ := value_surj (b (k + 1))
      have hg : Good (seq k) t := by
        intro i hi
        rw [← digit_a, hmin k (by omega)] at hi
        have := hb.2 k i hi
        rwa [digit_word t.word _ (by rw [word_val, ht]) i] at this
      have h1 := next_min (seq k) t hg (by
        rw [ht]; change _ < (seq (k + 1)).value; rw [← a_cast]; exact_mod_cast h)
      rw [idx_seq] at h1
      have h0 : 0 ≤ t.idx := by
        by_cases h : t = zero
        · rw [h]; rfl
        · have := idx_pos t h; omega
      have h2 := seq_of_idx t.idx.toNat t (by omega)
      have h3 : a t.idx.toNat = b (k + 1) := by
        have := a_cast t.idx.toNat
        rw [h2, ht] at this; exact_mod_cast this
      rw [hmin _ (by omega)] at h3
      have := hb.1 h3; omega

theorem isA343312_unique (b : ℕ → ℕ) (hb : IsA343312 b) : b = a := by
  by_contra hne
  obtain ⟨m, h1, h2⟩ := a_isA343312.2 b hb.1 hne
  obtain ⟨m', h3, h4⟩ := hb.2 a a_valid (Ne.symm hne)
  rcases lt_trichotomy m m' with h | h | h
  · have := h3 m h; omega
  · subst h; omega
  · have := h1 m' h; omega

/-- A343312 is well defined. -/
theorem existsUnique_A343312 : ∃! a, IsA343312 a := ⟨a, a_isA343312, isA343312_unique⟩

/-! ## The two conjectures -/

theorem len_eq (K x : ℕ) (h1 : tri K + 1 ≤ x) (h2 : (x : ℤ) ≤ 3 * tri K + 1) : len x = K + 1 := by
  induction K generalizing x with
  | zero => simp only [tri] at h1 h2; unfold len; rw [dif_pos (by omega)]
  | succ K ih =>
    have := tri_nonneg K
    simp only [tri] at h1 h2
    unfold len
    rw [dif_neg (by omega), ih ((x + 1) / 3) (by omega) (by omega)]

theorem len_a (k : ℕ) : len (a k) = len k := by
  have hi := idx_seq k
  have hc := a_cast k
  by_cases h : seq k = zero
  · rw [h] at hi hc
    simp only [idx_zero, idx_one, idx_A, idx_B, value_zero, value_one, value_A, value_B] at hi hc
    rw [show a k = 0 by omega, show k = 0 by omega]
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := block _ h
    rw [len_eq (seq k).top (a k) (by omega) (by omega),
      len_eq (seq k).top k (by omega) (by omega)]

theorem three_pow (m : ℕ) : (3 : ℤ) ^ m = 2 * tri m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, ih]; simp only [tri]; ring

theorem A007051_eq (k : ℕ) : (((3 ^ k + 1) / 2 : ℕ) : ℤ) = tri k + 1 := by
  have := three_pow k
  push_cast; omega

theorem fixed_state (s : S) (h : s.value = s.idx) : s = zero ∨ ∃ k, s.idx = tri k + 1 := by
  cases s with
  | zero => exact Or.inl rfl
  | one K =>
    right; refine ⟨0, ?_⟩
    simp only [value_zero, value_one, value_A, value_B, idx_zero, idx_one, idx_A, idx_B, tri] at *; omega
  | A r u =>
    right
    have h1 := rank_le u; have h2 := iU_lt u; have h3 := tri_nonneg u.length
    simp only [value_zero, value_one, value_A, value_B, idx_zero, idx_one, idx_A, idx_B] at h
    have hr : r = 0 := by
      by_contra hr
      have := tri_lt (show u.length + 1 < r + 1 + u.length by omega)
      simp only [tri] at this; omega
    subst hr
    rw [show 0 + 1 + u.length = u.length + 1 by omega] at h
    refine ⟨u.length + 1, ?_⟩
    simp only [tri] at h
    have h4 := rank_iU u (by omega)
    have h5 := (ns u.length).2
    rw [← h4] at h5
    simp only [idx_zero, idx_one, idx_A, idx_B, h5]
    rw [show 0 + 1 + u.length = u.length + 1 by omega]
    simp only [tri]; ring
  | B r v =>
    exfalso
    have h1 := val_bound v; have h2 := iV_bound v; have h3 := tri_nonneg v.length
    simp only [value_zero, value_one, value_A, value_B, idx_zero, idx_one, idx_A, idx_B] at h
    by_cases hr : r = 0
    · subst hr
      rw [show 0 + 1 + v.length = v.length + 1 by omega] at h
      simp only [tri] at h; omega
    · have := tri_lt (show v.length + 1 < r + 1 + v.length by omega)
      simp only [tri] at this; omega

theorem a_fixed (k : ℕ) : a k = k ↔ k = 0 ∨ ∃ j, k = (3 ^ j + 1) / 2 := by
  have hi := idx_seq k
  have hc := a_cast k
  constructor
  · intro h
    rcases fixed_state (seq k) (by rw [hi, ← hc, h]) with h1 | ⟨j, h1⟩
    · left; rw [h1] at hi; simp only [idx_zero, idx_one, idx_A, idx_B] at hi; omega
    · right; exact ⟨j, by have := A007051_eq j; omega⟩
  · rintro (h | ⟨j, h⟩)
    · subst h; rfl
    · have h1 := A007051_eq j
      rw [← h] at h1
      cases j with
      | zero =>
        have : k = 1 := by simp only [tri] at h1; omega
        subst this; rfl
      | succ m =>
        have h2 : (A 0 (List.replicate m n)).idx = tri (m + 1) + 1 := by
          simp only [idx_zero, idx_one, idx_A, idx_B, (ns m).2, List.length_replicate]
          rw [show 0 + 1 + m = m + 1 by omega]; simp only [tri]; ring
        have h3 : (A 0 (List.replicate m n)).value = tri (m + 1) + 1 := by
          simp only [value_zero, value_one, value_A, value_B, (ns m).1, List.length_replicate]
          rw [show 0 + 1 + m = m + 1 by omega]; simp only [tri]; ring
        rw [seq_of_idx k _ (by rw [h2, h1])] at hc
        omega

/-- **First conjecture in A343312.** The sequence preserves the balanced ternary length (A134021). -/
theorem A343312_preserves_length (b : ℕ → ℕ) (hb : IsA343312 b) (k : ℕ) : len (b k) = len k := by
  rw [isA343312_unique b hb]; exact len_a k

/-- **Second conjecture in A343312.** The fixed points are `0` and the terms `(3^j + 1) / 2` of A007051. -/
theorem A343312_fixed_points (b : ℕ → ℕ) (hb : IsA343312 b) (k : ℕ) :
    b k = k ↔ k = 0 ∨ ∃ j, k = (3 ^ j + 1) / 2 := by
  rw [isA343312_unique b hb]; exact a_fixed k

/-- The entry's own remark that the sequence is a permutation. -/
theorem A343312_bijective (b : ℕ → ℕ) (hb : IsA343312 b) : Function.Bijective b := by
  rw [isA343312_unique b hb]; exact ⟨a_injective, a_surjective⟩

/-! ## Checks of the definitions -/

/-- `digit` and `len` are the balanced ternary representation: digits in `{-1, 0, 1}`, sum `n`,
leading digit `1`. -/
theorem digit_spec (x : ℕ) : (∀ i, digit x i = -1 ∨ digit x i = 0 ∨ digit x i = 1) ∧
    (x : ℤ) = ∑ i ∈ Finset.range (len x), digit x i * 3 ^ i ∧
    (0 < x → digit x (len x - 1) = 1) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases h : x ≤ 1
    · have hl : len x = 1 := by unfold len; rw [dif_pos h]
      rw [hl]
      interval_cases x
      · simp [digit_zero]
      · refine ⟨fun i => ?_, by simp [digit], fun _ => by simp [digit]⟩
        cases i with
        | zero => simp [digit]
        | succ i => right; left; simp [digit, digit_zero]
    · obtain ⟨h1, h2, h3⟩ := ih ((x + 1) / 3) (by omega)
      have hl : len x = len ((x + 1) / 3) + 1 := by rw [len, dif_neg h]
      have hpos : 1 ≤ len ((x + 1) / 3) := by unfold len; split_ifs <;> omega
      have h0 : digit x 0 = x - 3 * ((x + 1) / 3 : ℕ) ∧
          (digit x 0 = -1 ∨ digit x 0 = 0 ∨ digit x 0 = 1) := by
        simp only [digit]; split_ifs <;> omega
      refine ⟨fun i => ?_, ?_, fun _ => ?_⟩
      · cases i with
        | zero => exact h0.2
        | succ i => exact h1 i
      · rw [hl, Finset.sum_range_succ', pow_zero, mul_one, h0.1]
        have : ∑ i ∈ Finset.range (len ((x + 1) / 3)), digit x (i + 1) * 3 ^ (i + 1) =
            3 * ∑ i ∈ Finset.range (len ((x + 1) / 3)), digit ((x + 1) / 3) i * 3 ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_succ]; simp only [digit]; ring
        rw [this, ← h2]; ring
      · rw [hl, show len ((x + 1) / 3) + 1 - 1 = (len ((x + 1) / 3) - 1) + 1 by omega]
        exact h3 (by omega)

/-- The first terms printed in the entry. -/
example : (List.range 26).map a =
    [0, 1, 2, 4, 3, 5, 13, 6, 11, 7, 12, 8, 10, 9, 14, 40, 15, 38, 16, 39, 17, 34, 20, 37, 18, 32] := by
  decide

end BalancedTernaryGreedy

#print axioms BalancedTernaryGreedy.existsUnique_A343312
#print axioms BalancedTernaryGreedy.A343312_preserves_length
#print axioms BalancedTernaryGreedy.A343312_fixed_points
#print axioms BalancedTernaryGreedy.A343312_bijective
#print axioms BalancedTernaryGreedy.digit_spec
