-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# Myerson's 2003 comment in OEIS A000898

"It appears that this is also the number of permutations of 1, 2, ..., n+1 such that each term
(after the first) is within 2 of some preceding term."

`main` proves this for every `n`. `count_succ` is the same statement for any window `k`.
-/

namespace WithinTwoPermutations

open Finset

/-- OEIS A000898: `a(n) = 2*(a(n-1) + (n-1)*a(n-2))` for `n ≥ 2`, `a(0) = 1`, `a(1) = 2`. -/
def A000898 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => 2 * (A000898 (n + 1) + (n + 1) * A000898 n)

/-- Each term after the first is within `k` of some preceding term. -/
def EachWithin (k : ℕ) {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ i : Fin m, 0 < (i : ℕ) → ∃ j : Fin m, j < i ∧ |((σ i : ℕ) : ℤ) - ((σ j : ℕ) : ℤ)| ≤ k

/-- The number of permutations of `n + 1` consecutive integers with `EachWithin k`. -/
noncomputable def count (k n : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin (n + 1)) // EachWithin k σ}

/-- `x` is within `k` of a member of `S`. -/
def Near (k : ℕ) (S : Finset ℕ) (x : ℕ) : Prop := ∃ y ∈ S, x ≤ y + k ∧ y ≤ x + k

instance (k : ℕ) (S : Finset ℕ) (x : ℕ) : Decidable (Near k S x) := by
  unfold Near; infer_instance

/-- The values that can come next when `S` has been visited. -/
def next (k n : ℕ) (S : Finset ℕ) : Finset ℕ := (range (n + 1) \ S).filter (Near k S)

/-- Lists of `t` further values from `0, ..., n` that can follow the visited set `S`. -/
def exts (k n : ℕ) : ℕ → Finset ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | t + 1, S => (next k n S).biUnion fun x => (exts k n t (insert x S)).image (List.cons x)

theorem card_exts_succ (k n t : ℕ) (S : Finset ℕ) :
    (exts k n (t + 1) S).card = ∑ x ∈ next k n S, (exts k n t (insert x S)).card := by
  rw [exts, card_biUnion]
  · exact sum_congr rfl fun x _ => card_image_of_injective _ (List.cons_injective)
  · intro x _ y _ hxy
    simp only [Function.onFun, disjoint_left, mem_image]
    rintro _ ⟨L, _, rfl⟩ ⟨M, _, h⟩
    exact hxy (List.cons.inj h).1.symm

/-- `e k r * r!` is the number of orders of `0, ..., r` that start at `0`. -/
def e (k : ℕ) : ℕ → ℚ
  | 0 => 1
  | r + 1 => (∑ x : Fin (r + 1), if r + 1 ≤ (x : ℕ) + k then e k x else 0) / (r + 1)

theorem e_zero (k : ℕ) : e k 0 = 1 := by rw [e]

theorem mul_e (k r : ℕ) : (r : ℚ) * e k r = ∑ x ∈ (range r).filter (fun x => r ≤ x + k), e k x := by
  cases r with
  | zero => simp
  | succ r =>
    rw [e, sum_filter, ← Fin.sum_univ_eq_sum_range (fun x => if r + 1 ≤ x + k then e k x else 0)]
    have : (r : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp

/-- `S` runs from `lo` to `hi`, and every value skipped between them is already reachable. -/
structure Spans (k n : ℕ) (S : Finset ℕ) (lo hi : ℕ) : Prop where
  lo_mem : lo ∈ S
  hi_mem : hi ∈ S
  bounds : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi
  hi_le : hi ≤ n
  holes : ∀ x, lo < x → x < hi → Near k S x

theorem Near.mono {k : ℕ} {S : Finset ℕ} {x : ℕ} (y : ℕ) (h : Near k S x) :
    Near k (insert y S) x := by
  obtain ⟨z, hz, h⟩ := h
  exact ⟨z, mem_insert_of_mem hz, h⟩

theorem Spans.next_eq {k n lo hi : ℕ} {S : Finset ℕ} (h : Spans k n S lo hi) :
    next k n S = ((range lo).filter (fun x => lo ≤ x + k) ∪ (Ioo lo hi \ S)) ∪
      (Ioc hi n).filter (fun x => x ≤ hi + k) := by
  have hhi := h.hi_le
  have hlh := (h.bounds _ h.hi_mem).1
  ext x
  simp only [next, mem_filter, mem_sdiff, mem_range, mem_union, mem_Ioo, mem_Ioc]
  constructor
  · rintro ⟨⟨hx, hxS⟩, y, hy, h1, h2⟩
    have := h.bounds y hy
    have hlo : x ≠ lo := fun he => hxS (he ▸ h.lo_mem)
    have hhi' : x ≠ hi := fun he => hxS (he ▸ h.hi_mem)
    by_cases h3 : x < lo
    · exact Or.inl (Or.inl ⟨h3, by omega⟩)
    · by_cases h4 : x < hi
      · exact Or.inl (Or.inr ⟨⟨by omega, h4⟩, hxS⟩)
      · exact Or.inr ⟨by omega, by omega⟩
  · rintro ((⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨h1, h2⟩)
    · exact ⟨⟨by omega, fun hS => by have := h.bounds x hS; omega⟩, lo, h.lo_mem, by omega, h2⟩
    · exact ⟨⟨by omega, h3⟩, h.holes x h1 h2⟩
    · exact ⟨⟨by omega, fun hS => by have := h.bounds x hS; omega⟩, hi, h.hi_mem, h2, by omega⟩

theorem Spans.below {k n lo hi x : ℕ} {S : Finset ℕ} (h : Spans k n S lo hi)
    (h1 : x < lo) (h2 : lo ≤ x + k) : Spans k n (insert x S) x hi := by
  have hlh := (h.bounds _ h.hi_mem).1
  refine ⟨mem_insert_self _ _, mem_insert_of_mem h.hi_mem, ?_, h.hi_le, ?_⟩
  · intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · omega
    · have := h.bounds y hy; omega
  · intro y hy1 hy2
    rcases lt_trichotomy y lo with h3 | rfl | h3
    · exact ⟨x, mem_insert_self _ _, by omega, by omega⟩
    · exact ⟨y, mem_insert_of_mem h.lo_mem, by omega, by omega⟩
    · exact (h.holes y h3 hy2).mono x

theorem Spans.above {k n lo hi x : ℕ} {S : Finset ℕ} (h : Spans k n S lo hi)
    (h1 : hi < x) (h2 : x ≤ hi + k) (h3 : x ≤ n) : Spans k n (insert x S) lo x := by
  have hlh := (h.bounds _ h.hi_mem).1
  refine ⟨mem_insert_of_mem h.lo_mem, mem_insert_self _ _, ?_, h3, ?_⟩
  · intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · omega
    · have := h.bounds y hy; omega
  · intro y hy1 hy2
    rcases lt_trichotomy y hi with h3 | rfl | h3
    · exact (h.holes y hy1 h3).mono x
    · exact ⟨y, mem_insert_of_mem h.hi_mem, by omega, by omega⟩
    · exact ⟨x, mem_insert_self _ _, by omega, by omega⟩

theorem Spans.inside {k n lo hi x : ℕ} {S : Finset ℕ} (h : Spans k n S lo hi)
    (h1 : lo < x) (h2 : x < hi) : Spans k n (insert x S) lo hi := by
  refine ⟨mem_insert_of_mem h.lo_mem, mem_insert_of_mem h.hi_mem, ?_, h.hi_le,
    fun y hy1 hy2 => (h.holes y hy1 hy2).mono x⟩
  intro y hy
  rcases mem_insert.1 hy with rfl | hy
  · omega
  · exact h.bounds y hy

theorem Spans.card_add {k n lo hi : ℕ} {S : Finset ℕ} (h : Spans k n S lo hi) :
    S.card + (lo + (Ioo lo hi \ S).card + (n - hi)) = n + 1 := by
  have hhi := h.hi_le
  have hlh := (h.bounds _ h.hi_mem).1
  have hd : Disjoint S (Ioo lo hi \ S) := disjoint_sdiff
  have hu : S ∪ (Ioo lo hi \ S) = Icc lo hi := by
    ext x
    simp only [mem_union, mem_sdiff, mem_Ioo, mem_Icc]
    constructor
    · rintro (hx | ⟨hx, _⟩)
      · exact h.bounds x hx
      · omega
    · intro hx
      by_cases hS : x ∈ S
      · exact Or.inl hS
      · have h1 : x ≠ lo := fun he => hS (he ▸ h.lo_mem)
        have h2 : x ≠ hi := fun he => hS (he ▸ h.hi_mem)
        exact Or.inr ⟨by omega, hS⟩
  have := card_union_of_disjoint hd
  rw [hu, Nat.card_Icc] at this
  omega

/-- The key count: the parts below `lo`, inside, and above `hi` are filled independently. -/
theorem card_exts {k n : ℕ} : ∀ (t : ℕ) {S : Finset ℕ} {lo hi : ℕ}, Spans k n S lo hi →
    S.card + t = n + 1 → ((exts k n t S).card : ℚ) = t.factorial * (e k lo * e k (n - hi))
  | 0, S, lo, hi, h, ht => by
    have := h.card_add
    have h1 : lo = 0 := by omega
    have h2 : n - hi = 0 := by omega
    simp [exts, h1, h2, e_zero]
  | t + 1, S, lo, hi, h, ht => by
    have hc := h.card_add
    have hhi := h.hi_le
    have hlh := (h.bounds _ h.hi_mem).1
    have step : ∀ x ∉ S, ∀ {a b : ℕ}, Spans k n (insert x S) a b →
        ((exts k n t (insert x S)).card : ℚ) = t.factorial * (e k a * e k (n - b)) :=
      fun x hx a b hs => card_exts t hs (by rw [card_insert_of_notMem hx]; omega)
    have hA : ∑ x ∈ (range lo).filter (fun x => lo ≤ x + k),
        ((exts k n t (insert x S)).card : ℚ) = t.factorial * (lo * e k lo * e k (n - hi)) := by
      rw [mul_e, sum_mul, mul_sum]
      refine sum_congr rfl fun x hx => ?_
      simp only [mem_filter, mem_range] at hx
      exact step x (fun hS => by have := h.bounds x hS; omega) (h.below hx.1 hx.2)
    have hH : ∑ x ∈ Ioo lo hi \ S, ((exts k n t (insert x S)).card : ℚ) =
        t.factorial * ((Ioo lo hi \ S).card * (e k lo * e k (n - hi))) := by
      have hx : ∀ x ∈ Ioo lo hi \ S, ((exts k n t (insert x S)).card : ℚ) =
          t.factorial * (e k lo * e k (n - hi)) := by
        intro x hx
        simp only [mem_sdiff, mem_Ioo] at hx
        exact step x hx.2 (h.inside hx.1.1 hx.1.2)
      rw [sum_congr rfl hx, sum_const, nsmul_eq_mul]
      ring
    have hB : ∑ x ∈ (Ioc hi n).filter (fun x => x ≤ hi + k),
        ((exts k n t (insert x S)).card : ℚ) =
        t.factorial * (e k lo * (((n - hi : ℕ) : ℚ) * e k (n - hi))) := by
      rw [mul_e, mul_sum, mul_sum]
      refine sum_bij' (fun x _ => n - x) (fun y _ => n - y) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [mem_filter, mem_Ioc, mem_range] at hx ⊢
        omega
      · intro x hx
        simp only [mem_filter, mem_Ioc, mem_range] at hx ⊢
        omega
      · intro x hx
        simp only [mem_filter, mem_Ioc] at hx
        omega
      · intro x hx
        simp only [mem_filter, mem_range] at hx
        omega
      · intro x hx
        simp only [mem_filter, mem_Ioc] at hx
        exact step x (fun hS => by have := h.bounds x hS; omega)
          (h.above hx.1.1 hx.2 hx.1.2)
    have ht' : ((t + 1 : ℕ) : ℚ) = lo + (Ioo lo hi \ S).card + ((n - hi : ℕ) : ℚ) := by
      have : t + 1 = lo + (Ioo lo hi \ S).card + (n - hi) := by omega
      exact_mod_cast this
    rw [card_exts_succ, h.next_eq, Nat.cast_sum, sum_union, sum_union, hA, hH, hB,
      Nat.factorial_succ, Nat.cast_mul, ht']
    · ring
    · rw [disjoint_left]
      intro x hx hx'
      simp only [mem_filter, mem_range, mem_sdiff, mem_Ioo] at hx hx'
      omega
    · rw [disjoint_left]
      intro x hx hx'
      simp only [mem_union, mem_filter, mem_range, mem_sdiff, mem_Ioo, mem_Ioc] at hx hx'
      omega

/-- What membership in `exts` means, term by term. -/
theorem mem_exts {k n : ℕ} : ∀ (t : ℕ) (S : Finset ℕ) (L : List ℕ), L ∈ exts k n t S ↔
    L.length = t ∧ L.Nodup ∧ (∀ x ∈ L, x ∈ range (n + 1) ∧ x ∉ S) ∧
      ∀ i (hi : i < L.length), ∃ y, (y ∈ S ∨ ∃ j, ∃ hj : j < L.length, j < i ∧ L[j] = y) ∧
        L[i] ≤ y + k ∧ y ≤ L[i] + k
  | 0, S, L => by
    rw [exts, mem_singleton]
    constructor
    · rintro rfl
      simp
    · rintro ⟨h, _⟩
      exact List.length_eq_zero_iff.1 h
  | t + 1, S, [] => by
    simp [exts]
  | t + 1, S, x :: L => by
    have hcons : x :: L ∈ exts k n (t + 1) S ↔
        x ∈ next k n S ∧ L ∈ exts k n t (insert x S) := by
      simp only [exts, mem_biUnion, mem_image, List.cons.injEq]
      constructor
      · rintro ⟨y, hy, M, hM, rfl, rfl⟩
        exact ⟨hy, hM⟩
      · rintro ⟨hx, hL⟩
        exact ⟨x, hx, L, hL, rfl, rfl⟩
    rw [hcons, mem_exts t (insert x S) L]
    simp only [next, mem_filter, mem_sdiff, List.length_cons, List.nodup_cons, List.mem_cons,
      mem_insert, not_or, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨⟨⟨hx1, hx2⟩, y, hy, h1, h2⟩, hlen, hnd, hmem, hi⟩
      refine ⟨hlen, ⟨fun hxL => (hmem x hxL).2.1 rfl, hnd⟩, ?_, ?_⟩
      · rintro z (rfl | hz)
        · exact ⟨hx1, hx2⟩
        · exact ⟨(hmem z hz).1, (hmem z hz).2.2⟩
      · rintro (_ | i) hil
        · exact ⟨y, Or.inl hy, h1, h2⟩
        · obtain ⟨z, hz, h3⟩ := hi i (by omega)
          refine ⟨z, ?_, by simpa using h3⟩
          rcases hz with (rfl | hz) | ⟨j, hj, hji, hjz⟩
          · exact Or.inr ⟨0, by omega, by omega, rfl⟩
          · exact Or.inl hz
          · exact Or.inr ⟨j + 1, by omega, by omega, by simpa using hjz⟩
    · rintro ⟨hlen, ⟨hxL, hnd⟩, hmem, hi⟩
      refine ⟨⟨hmem x (Or.inl rfl), ?_⟩, hlen, hnd, ?_, ?_⟩
      · obtain ⟨y, hy, h1⟩ := hi 0 (by omega)
        rcases hy with hy | ⟨j, _, hj, _⟩
        · exact ⟨y, hy, by simpa using h1⟩
        · omega
      · intro z hz
        exact ⟨(hmem z (Or.inr hz)).1, fun h => hxL (h ▸ hz), (hmem z (Or.inr hz)).2⟩
      · intro i hil
        obtain ⟨z, hz, h3⟩ := hi (i + 1) (by omega)
        refine ⟨z, ?_, by simpa using h3⟩
        rcases hz with hz | ⟨j, hj, hji, hjz⟩
        · exact Or.inl (Or.inr hz)
        · cases j with
          | zero => exact Or.inl (Or.inl (by simpa using hjz.symm))
          | succ j => exact Or.inr ⟨j, by omega, by omega, by simpa using hjz⟩

/-- All admissible lists, split by first value. -/
def lists (k n : ℕ) : Finset (List ℕ) :=
  (range (n + 1)).biUnion fun x => (exts k n n {x}).image (List.cons x)

theorem mem_lists {k n : ℕ} (L : List ℕ) : L ∈ lists k n ↔
    L.length = n + 1 ∧ L.Nodup ∧ (∀ x ∈ L, x < n + 1) ∧
      ∀ i (hi : i < L.length), 0 < i → ∃ j, ∃ hj : j < L.length, j < i ∧
        L[i] ≤ L[j] + k ∧ L[j] ≤ L[i] + k := by
  cases L with
  | nil => simp [lists]
  | cons x L =>
    have hcons : x :: L ∈ lists k n ↔ x < n + 1 ∧ L ∈ exts k n n {x} := by
      simp only [lists, mem_biUnion, mem_image, List.cons.injEq, mem_range]
      constructor
      · rintro ⟨y, hy, M, hM, rfl, rfl⟩
        exact ⟨hy, hM⟩
      · rintro ⟨hx, hL⟩
        exact ⟨x, hx, L, hL, rfl, rfl⟩
    rw [hcons, mem_exts]
    simp only [List.length_cons, List.nodup_cons, List.mem_cons, mem_singleton, mem_range,
      Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨hx, hlen, hnd, hmem, hi⟩
      refine ⟨hlen, ⟨fun hxL => (hmem x hxL).2 rfl, hnd⟩, ?_, ?_⟩
      · rintro z (rfl | hz)
        · exact hx
        · exact (hmem z hz).1
      · rintro (_ | i) hil h0
        · omega
        · obtain ⟨z, hz, h3⟩ := hi i (by omega)
          rcases hz with rfl | ⟨j, hj, hji, rfl⟩
          · exact ⟨0, by omega, by omega, by simpa using h3⟩
          · exact ⟨j + 1, by omega, by omega, by simpa using h3⟩
    · rintro ⟨hlen, ⟨hxL, hnd⟩, hmem, hi⟩
      refine ⟨hmem x (Or.inl rfl), hlen, hnd,
        fun z hz => ⟨hmem z (Or.inr hz), fun h => hxL (h ▸ hz)⟩, ?_⟩
      intro i hil
      obtain ⟨j, hj, hji, h3⟩ := hi (i + 1) (by omega) (by omega)
      cases j with
      | zero => exact ⟨x, Or.inl rfl, by simpa using h3⟩
      | succ j => exact ⟨L[j], Or.inr ⟨j, by omega, by omega, rfl⟩, by simpa using h3⟩

theorem card_lists (k n : ℕ) : ((lists k n).card : ℚ) =
    n.factorial * ∑ x ∈ range (n + 1), e k x * e k (n - x) := by
  rw [lists, card_biUnion, Nat.cast_sum, mul_sum]
  · refine sum_congr rfl fun x hx => ?_
    rw [card_image_of_injective _ List.cons_injective]
    refine card_exts n ⟨mem_singleton_self x, mem_singleton_self x, ?_, ?_, ?_⟩ ?_
    · intro y hy
      rw [mem_singleton] at hy
      omega
    · have := mem_range.1 hx
      omega
    · intro y h1 h2
      omega
    · simp [add_comm]
  · intro x _ y _ hxy
    simp only [Function.onFun, disjoint_left, mem_image]
    rintro _ ⟨L, _, rfl⟩ ⟨M, _, h⟩
    exact hxy (List.cons.inj h).1.symm

/-- A permutation written as the list of its values. -/
def toList {m : ℕ} (σ : Equiv.Perm (Fin m)) : List ℕ := List.ofFn fun i => (σ i : ℕ)

theorem toList_mem {k n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    toList σ ∈ lists k n ↔ EachWithin k σ := by
  rw [mem_lists]
  have hnd : (toList σ).Nodup :=
    List.nodup_ofFn.2 (Fin.val_injective.comp σ.injective)
  constructor
  · rintro ⟨-, -, -, h⟩ i hi
    obtain ⟨j, hj, hji, h1, h2⟩ := h i (by rw [toList, List.length_ofFn]; exact i.isLt) hi
    simp only [toList, List.length_ofFn] at hj
    simp only [toList, List.getElem_ofFn] at h1 h2
    change (σ i : ℕ) ≤ (σ ⟨j, hj⟩ : ℕ) + k at h1
    change (σ ⟨j, hj⟩ : ℕ) ≤ (σ i : ℕ) + k at h2
    refine ⟨⟨j, hj⟩, hji, ?_⟩
    rw [abs_le]
    constructor <;> omega
  · intro h
    refine ⟨by simp [toList], hnd, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact (σ i).isLt
    · intro i hi h0
      simp only [toList, List.length_ofFn] at hi
      obtain ⟨j, hji, h1⟩ := h ⟨i, hi⟩ h0
      rw [abs_le] at h1
      refine ⟨j, by rw [toList, List.length_ofFn]; exact j.isLt, hji, ?_⟩
      simp only [toList, List.getElem_ofFn]
      change (σ ⟨i, hi⟩ : ℕ) ≤ (σ j : ℕ) + k ∧ (σ j : ℕ) ≤ (σ ⟨i, hi⟩ : ℕ) + k
      omega

theorem count_eq_card (k n : ℕ) : count k n = (lists k n).card := by
  have hc : Nat.card {L // L ∈ lists k n} = (lists k n).card := by simp
  rw [count, ← hc]
  refine Nat.card_congr (Equiv.ofBijective
    (fun σ => ⟨toList σ.1, (toList_mem σ.1).2 σ.2⟩) ⟨?_, ?_⟩)
  · intro σ τ h
    have h1 := List.ofFn_injective (Subtype.ext_iff.1 h)
    exact Subtype.ext (Equiv.ext fun i => Fin.ext (congrFun h1 i))
  · rintro ⟨L, hL⟩
    obtain ⟨hlen, hnd, hlt, -⟩ := (mem_lists L).1 hL
    let f : Fin (n + 1) → Fin (n + 1) := fun i =>
      ⟨L[(i : ℕ)]'(by omega), hlt _ (List.getElem_mem _)⟩
    have hf : Function.Injective f := fun i j hij =>
      Fin.ext ((hnd.getElem_inj_iff).1 (Fin.ext_iff.1 hij))
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
    have hσ : toList σ = L := by
      apply List.ext_getElem
      · simp [toList, hlen]
      · intro i h1 h2
        simp only [toList, List.getElem_ofFn]
        rfl
    exact ⟨⟨σ, (toList_mem σ).1 (hσ ▸ hL)⟩, Subtype.ext hσ⟩

/-- Generating series of `e k`. -/
noncomputable def E (k : ℕ) : PowerSeries ℚ := PowerSeries.mk (e k)

theorem count_eq_coeff (k n : ℕ) :
    (count k n : ℚ) = n.factorial * PowerSeries.coeff n (E k * E k) := by
  rw [count_eq_card, card_lists, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [E]

theorem coeff_geom_mul (k n : ℕ) (F : PowerSeries ℚ) :
    PowerSeries.coeff n ((∑ j ∈ range k, PowerSeries.X ^ j) * F) =
      ∑ j ∈ (range k).filter (· ≤ n), PowerSeries.coeff (n - j) F := by
  rw [sum_mul, map_sum, sum_filter]
  exact sum_congr rfl fun j _ => PowerSeries.coeff_X_pow_mul' F j n

theorem deriv_E (k : ℕ) : PowerSeries.derivative (R := ℚ) (E k) =
    (∑ j ∈ range k, PowerSeries.X ^ j) * E k := by
  ext n
  rw [coeff_geom_mul, PowerSeries.coeff_derivative]
  simp only [E, PowerSeries.coeff_mk]
  have h := mul_e k (n + 1)
  push_cast at h
  rw [mul_comm, h]
  refine sum_bij' (fun x _ => n - x) (fun y _ => n - y) ?_ ?_ ?_ ?_ ?_
  all_goals intro x hx; simp only [mem_filter, mem_range] at hx ⊢
  · omega
  · omega
  · omega
  · omega
  · congr 1
    omega

theorem deriv_sq (k : ℕ) : PowerSeries.derivative (R := ℚ) (E k * E k) =
    (∑ j ∈ range k, PowerSeries.X ^ j) * (2 * (E k * E k)) := by
  rw [Derivation.leibniz, deriv_E, smul_eq_mul]
  ring

/-- Any window `k`: the counts satisfy `N(n+1) = 2 * ∑_{j<k, j≤n} n(n-1)⋯(n-j+1) * N(n-j)`,
which is the recurrence of the e.g.f. `exp(2(x + x²/2 + ⋯ + xᵏ/k))`. -/
theorem count_succ (k n : ℕ) : count k (n + 1) =
    2 * ∑ j ∈ (range k).filter (· ≤ n), n.descFactorial j * count k (n - j) := by
  have h := congrArg (PowerSeries.coeff n) (deriv_sq k)
  rw [coeff_geom_mul, PowerSeries.coeff_derivative] at h
  have : (count k (n + 1) : ℚ) =
      2 * ∑ j ∈ (range k).filter (· ≤ n), (n.descFactorial j : ℚ) * count k (n - j) := by
    rw [count_eq_coeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one,
      show ∀ a b c : ℚ, a * b * c = b * (c * a) from fun a b c => by ring, h, mul_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := (mem_filter.1 hj).2
    have hf : (n.factorial : ℚ) = n.descFactorial j * (n - j).factorial := by
      rw [← Nat.factorial_mul_descFactorial hj', Nat.cast_mul, mul_comm]
    have h2 : PowerSeries.coeff (n - j) (2 * (E k * E k)) =
        2 * PowerSeries.coeff (n - j) (E k * E k) := by
      rw [two_mul, map_add, two_mul]
    rw [count_eq_coeff, hf, h2]
    ring
  exact_mod_cast this

theorem count_zero (k : ℕ) : count k 0 = 1 := by
  have h := count_eq_coeff k 0
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, PowerSeries.coeff_mul,
    Finset.Nat.antidiagonal_zero, sum_singleton, E, PowerSeries.coeff_mk, e_zero] at h
  exact_mod_cast h

/-- Myerson's comment, for every `n`. -/
theorem main (n : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin (n + 1)) //
      ∀ i : Fin (n + 1), 0 < (i : ℕ) →
        ∃ j : Fin (n + 1), j < i ∧ |((σ i : ℕ) : ℤ) - ((σ j : ℕ) : ℤ)| ≤ 2} = A000898 n := by
  change count 2 n = A000898 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact count_zero 2
    | 1 => simp [count_succ, count_zero, A000898]
    | n + 2 =>
      rw [count_succ, A000898, ← ih (n + 1) (by omega), ← ih n (by omega)]
      simp [sum_filter, sum_range_succ]

end WithinTwoPermutations

#print axioms WithinTwoPermutations.main
#print axioms WithinTwoPermutations.count_succ
