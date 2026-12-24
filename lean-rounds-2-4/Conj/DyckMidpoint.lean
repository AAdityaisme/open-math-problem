-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
Two Dyck-path midpoint conjectures of David Scambler (OEIS, Aug 08 2012).

`A112412_midpoint`: Dyck `n`-paths with as many ascents of length 1 as descents of length 1 are
equinumerous with Dyck `n`-paths with as many peaks left as right of the midpoint `x = n`.
`equidistributed` is the stronger statement for every value of the difference.

`A132889_midpoint`: the sum of the longest increasing subsequence lengths over 321-avoiding
permutations of `[n]` equals the number of ascents of length 1 right of the midpoint `x = n + 1`,
summed over Dyck `(n + 1)`-paths. `A132889_formula` is the closed formula stated in the entry.

A path is a list of steps; step `i` (from 0) goes from abscissa `i` to `i + 1`, and a peak at
abscissa `x` is an up step ending at `x` followed by a down step.
-/
import Mathlib

namespace DyckMidpoint
open DyckStep DyckWord Finset

/-- Dyck paths of semilength `n`. -/
abbrev DyckPath (n : ℕ) := {p : DyckWord // p.semilength = n}

/-- A maximal run of `s` of length one occupies position `i` of `l`. -/
def IsShortRun (s : DyckStep) (l : List DyckStep) (i : ℕ) : Prop :=
  l[i]? = some s ∧ (i = 0 ∨ l[i - 1]? ≠ some s) ∧ l[i + 1]? ≠ some s

instance (s l i) : Decidable (IsShortRun s l i) := by unfold IsShortRun; infer_instance

/-- Number of ascents of length 1. -/
def shortAscents (l : List DyckStep) : ℕ := #{i ∈ range l.length | IsShortRun U l i}
/-- Number of descents of length 1. -/
def shortDescents (l : List DyckStep) : ℕ := #{i ∈ range l.length | IsShortRun D l i}

/-- `l` has a peak at abscissa `x`. -/
def IsPeakAt (l : List DyckStep) (x : ℕ) : Prop :=
  0 < x ∧ l[x - 1]? = some U ∧ l[x]? = some D

instance (l x) : Decidable (IsPeakAt l x) := by unfold IsPeakAt; infer_instance

/-- Peaks strictly left of `x = n`. -/
def peaksLeft (n : ℕ) (l : List DyckStep) : ℕ := #{x ∈ range n | IsPeakAt l x}
/-- Peaks strictly right of `x = n`. -/
def peaksRight (n : ℕ) (l : List DyckStep) : ℕ := #{x ∈ Ioo n (2 * n) | IsPeakAt l x}

/-! ### Short runs, recursively -/

def iso (s : DyckStep) : Option DyckStep → List DyckStep → ℕ
  | _, [] => 0
  | c, x :: l => (if x = s ∧ c ≠ some s ∧ l.head? ≠ some s then 1 else 0) + iso s (some x) l

lemma iso_eq (s : DyckStep) (l : List DyckStep) : ∀ c,
    #{i ∈ range l.length | l[i]? = some s ∧ (if i = 0 then c else l[i - 1]?) ≠ some s ∧
      l[i + 1]? ≠ some s} = iso s c l := by
  induction l with
  | nil => intro c; simp [iso]
  | cons x l ih =>
    intro c
    rw [iso, ← ih (some x), card_filter, card_filter, List.length_cons, sum_range_succ', add_comm]
    congr 1
    · cases l <;> simp
    · refine sum_congr rfl fun i _ => ?_
      rcases i with _ | i <;> simp

lemma shortRuns_eq (s : DyckStep) (l : List DyckStep) :
    #{i ∈ range l.length | IsShortRun s l i} = iso s none l := by
  rw [← iso_eq]
  congr 1
  refine filter_congr fun i _ => ?_
  rcases i with _ | i <;> simp [IsShortRun]

lemma iso_append (s : DyckStep) (m : List DyckStep) (l : List DyckStep) : ∀ c,
    iso s c (l ++ [D] ++ U :: m) = iso s c (l ++ [D]) + iso s none (U :: m) := by
  induction l with
  | nil => intro c; cases s <;> simp [iso]
  | cons x l ih =>
    intro c
    have h : (l ++ [D] ++ U :: m).head? = (l ++ [D]).head? := by cases l <;> simp
    simp only [List.cons_append, iso, ih, h]
    ring

lemma iso_U_snoc (l : List DyckStep) : ∀ c, iso U c (l ++ [D]) = iso U c l := by
  induction l with
  | nil => intro c; simp [iso]
  | cons x l ih =>
    intro c
    simp only [List.cons_append, iso, ih]
    cases l <;> simp

lemma iso_D_snoc (x : DyckStep) (l : List DyckStep) : ∀ c,
    iso D c (l ++ [x, D, D]) + (if x = U then 1 else 0) = iso D c (l ++ [x, D]) := by
  induction l with
  | nil => intro c; cases x <;> simp [iso]
  | cons y l ih =>
    intro c
    have h : (l ++ [x, D, D]).head? = (l ++ [x, D]).head? := by cases l <;> simp
    simp only [List.cons_append, iso, ← ih, h]
    ring

lemma exists_cons {p : DyckWord} (h : p ≠ 0) : ∃ m, p.toList = U :: m := by
  have h' := toList_ne_nil.2 h
  refine ⟨p.toList.tail, ?_⟩
  conv_lhs => rw [← List.cons_head_tail h', head_eq_U]

lemma exists_snoc {p : DyckWord} (h : p ≠ 0) : ∃ m, p.toList = m ++ [D] := by
  have h' := toList_ne_nil.2 h
  refine ⟨p.toList.dropLast, ?_⟩
  conv_lhs => rw [← List.dropLast_append_getLast h', getLast_eq_D]

lemma toList_add (p q : DyckWord) : (p + q).toList = p.toList ++ q.toList := rfl
lemma toList_nest (p : DyckWord) : p.nest.toList = U :: (p.toList ++ [D]) := rfl
lemma toList_zero : (0 : DyckWord).toList = [] := rfl

lemma iso_add (s : DyckStep) (p q : DyckWord) :
    iso s none (p + q).toList = iso s none p.toList + iso s none q.toList := by
  by_cases hp : p = 0
  · simp [hp, toList_zero, iso]
  by_cases hq : q = 0
  · simp [hq, toList_zero, iso]
  obtain ⟨m, hm⟩ := exists_snoc hp
  obtain ⟨k, hk⟩ := exists_cons hq
  rw [toList_add, hm, hk, iso_append]

/-- `p` starts with a peak at height one. -/
def Hd (p : DyckWord) : Prop := [U, D] <+: p.toList
/-- `p` ends with a peak at height one. -/
def Tl (p : DyckWord) : Prop := [U, D] <:+ p.toList
instance (p) : Decidable (Hd p) := by unfold Hd; infer_instance
instance (p) : Decidable (Tl p) := by unfold Tl; infer_instance

lemma iso_U_nest {p : DyckWord} (hp : p ≠ 0) :
    iso U none p.nest.toList + (if Hd p then 1 else 0) = iso U none p.toList := by
  obtain ⟨m, hm⟩ := exists_cons hp
  obtain ⟨k, hk⟩ := exists_snoc hp
  have hm0 : m ≠ [] := by
    rintro rfl
    rw [hm] at hk
    rcases k with _ | ⟨y, k⟩ <;> simp at hk
  obtain ⟨y, m, rfl⟩ := List.exists_cons_of_ne_nil hm0
  have hH : Hd p ↔ y = D := by
    rw [Hd, hm]; cases y <;> simp
  have := iso_U_snoc (y :: m) (some U)
  simp only [toList_nest, hm, hH, List.cons_append, iso] at this ⊢
  cases y with
  | U => simp_all
  | D => simp_all; omega

lemma iso_D_nest {p : DyckWord} (hp : p ≠ 0) :
    iso D none p.nest.toList + (if Tl p then 1 else 0) = iso D none p.toList := by
  obtain ⟨m, hm⟩ := exists_cons hp
  obtain ⟨k, hk⟩ := exists_snoc hp
  have hk0 : k ≠ [] := by
    rintro rfl
    rw [hm] at hk
    simp at hk
  obtain ⟨k, x, rfl⟩ : ∃ k' x, k = k' ++ [x] :=
    ⟨k.dropLast, k.getLast hk0, (List.dropLast_append_getLast hk0).symm⟩
  have h1 : iso D none p.nest.toList = iso D none (p.toList ++ [D]) := by
    rw [toList_nest, hm]; simp [iso]
  have h2 : Tl p ↔ x = U := by
    rw [Tl, hk, List.append_assoc]
    constructor
    · rintro ⟨t, ht⟩
      have := congrArg List.reverse ht
      simp at this
      exact this.1.symm
    · rintro rfl; exact ⟨k, rfl⟩
  rw [h1, hk]
  simpa [h2] using iso_D_snoc x k none

lemma Hd_iff (q r : DyckWord) : Hd (q.nest + r) ↔ q = 0 := by
  by_cases hq : q = 0
  · simp [hq, Hd, toList_add, toList_nest, toList_zero]
  · obtain ⟨m, hm⟩ := exists_cons hq
    simp [hq, Hd, toList_add, toList_nest, hm]

lemma Tl_nest (q : DyckWord) : Tl q.nest ↔ q = 0 := by
  by_cases hq : q = 0
  · simp [hq, Tl, toList_nest, toList_zero]
  · obtain ⟨m, hm⟩ := exists_snoc hq
    simp only [hq, iff_false, Tl, toList_nest, hm]
    rintro ⟨t, ht⟩
    have := congrArg List.reverse ht
    simp at this

lemma Tl_add (q : DyckWord) {r : DyckWord} (hr : r ≠ 0) : Tl (q + r) ↔ Tl r := by
  obtain ⟨m, hm⟩ := exists_cons hr
  obtain ⟨k, hk⟩ := exists_snoc hr
  have hl : 2 ≤ r.toList.length := by
    rw [hm] at hk ⊢
    rcases m with _ | ⟨y, m⟩
    · rcases k with _ | ⟨y, k⟩ <;> simp at hk
    · simp
  rw [Tl, Tl, toList_add]
  exact ⟨fun h => List.suffix_of_suffix_length_le h (List.suffix_append _ _) (by simpa using hl),
    fun h => h.trans (List.suffix_append _ _)⟩

lemma not_Hd_zero : ¬ Hd 0 := by simp [Hd, toList_zero]
lemma not_Tl_zero : ¬ Tl 0 := by simp [Tl, toList_zero]

/-! ### First-return recursion for sums over Dyck paths -/

section Series
open PowerSeries
variable {R : Type*} [CommRing R]

/-- Generating function of a weight over Dyck paths, by semilength. -/
noncomputable def S (f : DyckWord → R) : R⟦X⟧ := PowerSeries.mk fun n => ∑ p : DyckPath n, f p.1

lemma sum_path (f : DyckWord → R) (n : ℕ) :
    ∑ p : DyckPath n, f p.1 = ∑ t ∈ BinaryTree.treesOfNumNodesEq n, f (ofTree t) := by
  rw [← Finset.sum_coe_sort (BinaryTree.treesOfNumNodesEq n)]
  refine Fintype.sum_equiv (equivTreesOfNumNodesEq n) _ _ fun p => ?_
  congr 1
  exact (ofTree_toTree p.1).symm

lemma sum_path_zero (f : DyckWord → R) : ∑ p : DyckPath 0, f p.1 = f 0 := by
  rw [sum_path]; simp [ofTree]

lemma sum_path_succ (f : DyckWord → R) (n : ℕ) :
    ∑ p : DyckPath (n + 1), f p.1 =
      ∑ ij ∈ antidiagonal n, ∑ q : DyckPath ij.1, ∑ r : DyckPath ij.2, f (q.1.nest + r.1) := by
  rw [sum_path, BinaryTree.treesOfNumNodesEq_succ, sum_biUnion]
  · refine sum_congr rfl fun ij _ => ?_
    rw [sum_path (fun q => ∑ r : DyckPath ij.2, f (q.nest + r.1)), BinaryTree.pairwiseNode,
      sum_map, sum_product]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_path (fun r => f ((ofTree q).nest + r))]
    rfl
  · simp_rw [Set.PairwiseDisjoint, Set.Pairwise, disjoint_left]
    aesop

lemma S_mul {f g h : DyckWord → R} (H : ∀ q r, f (q.nest + r) = g q * h r) :
    S f = C (f 0) + X * (S g * S h) := by
  ext n
  rcases n with _ | n
  · simp [S, sum_path_zero]
  · rw [map_add, coeff_succ_X_mul, coeff_mul, S, coeff_mk, sum_path_succ, coeff_C]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, zero_add]
    refine sum_congr rfl fun ij _ => ?_
    simp only [S, coeff_mk, H, Finset.sum_mul_sum]

lemma S_add (f g : DyckWord → R) : S (fun p => f p + g p) = S f + S g := by
  ext n; simp [S, sum_add_distrib]

lemma S_smul (c : R) (f : DyckWord → R) : S (fun p => c * f p) = C c * S f := by
  ext n; simp [S, mul_sum]

/-- Indicator of the empty path. -/
def e (p : DyckWord) : R := if p = 0 then 1 else 0

lemma S_e : S (e : DyckWord → R) = 1 := by
  have := S_mul (f := (e : DyckWord → R)) (g := fun _ => 0) (h := fun _ => 0) (by
    intro q r
    have : q.nest + r ≠ 0 := by
      intro h; have := congrArg DyckWord.toList h; simp [toList_add, toList_nest, toList_zero] at this
    simp [e, this])
  rw [this]
  simp [e, S, show (PowerSeries.mk fun _ => (0:R)) = 0 from by ext; simp]

/-- Weight `σ ^ (short ascents) * τ ^ (short descents)`. -/
def w (σ τ : R) (p : DyckWord) : R := σ ^ iso U none p.toList * τ ^ iso D none p.toList

variable {σ τ : R}

lemma w_add (p q : DyckWord) : w σ τ (p + q) = w σ τ p * w σ τ q := by
  simp only [w, iso_add]; ring

lemma w_zero : w σ τ 0 = 1 := by simp [w, iso]

lemma w_nest (h : σ * τ = 1) (q : DyckWord) :
    w σ τ q.nest = w σ τ q + (τ - 1) * (w σ τ q * if Hd q then 1 else 0)
      + (σ - 1) * (w σ τ q * if Tl q then 1 else 0)
      + (2 - σ - τ) * (w σ τ q * ((if Hd q then 1 else 0) * if Tl q then 1 else 0)) := by
  by_cases hq : q = 0
  · subst hq
    simp [not_Hd_zero, w_zero, not_Tl_zero]
    simpa [w, toList_nest, toList_zero, iso] using h
  have h1 := iso_U_nest hq
  have h2 := iso_D_nest hq
  simp only [w, ← h1, ← h2, pow_add]
  split_ifs
  · simp only [pow_one]; linear_combination (-(1 + (2 - σ - τ) + (τ - 1) + (σ - 1)) *
      (σ ^ iso U none q.nest.toList * τ ^ iso D none q.nest.toList)) * h
  · simp only [pow_one, pow_zero]
    linear_combination (-(σ ^ iso U none q.nest.toList * τ ^ iso D none q.nest.toList)) * h
  · simp only [pow_one, pow_zero]
    linear_combination (-(σ ^ iso U none q.nest.toList * τ ^ iso D none q.nest.toList)) * h
  · simp

/-- The quadratic equation for short ascents minus short descents. -/
theorem left_eq (h : σ * τ = 1) :
    (1 + C (σ + τ - 2) * X ^ 2) * S (w σ τ) =
      1 + X * (1 + C (σ + τ - 2) * X - C (σ + τ - 2) * X ^ 2) * S (w σ τ) ^ 2 := by
  have hw0 : w σ τ (nest 0) = 1 := by simpa [w, toList_nest, toList_zero, iso] using h
  set G := S (w σ τ) with hG
  set W := S (fun q => w σ τ q.nest) with hW
  set A := S (fun q => w σ τ q * if Hd q then (1 : R) else 0) with hA
  set B := S (fun q => w σ τ q * if Tl q then (1 : R) else 0) with hB
  set K := S (fun q => w σ τ q * ((if Hd q then (1 : R) else 0) * if Tl q then 1 else 0)) with hK
  have eG : G = 1 + X * (W * G) := by
    conv_lhs =>
      rw [hG, S_mul (g := fun q => w σ τ q.nest) (h := w σ τ) (fun q r => w_add _ _), w_zero, map_one]
  have eA : A = X * G := by
    rw [hA, S_mul (g := e) (h := w σ τ), S_e]
    · simp [not_Hd_zero, hG]
    · intro q r
      by_cases hq : q = 0
      · subst hq; simp [Hd_iff, w_add, hw0, e]
      · simp [Hd_iff, hq, e]
  have key : ∀ q r, w σ τ (q.nest + r) * (if Tl (q.nest + r) then (1 : R) else 0) =
      w σ τ q.nest * (w σ τ r * if Tl r then 1 else 0) + e q * e r := by
    intro q r
    by_cases hr : r = 0
    · subst hr
      by_cases hq : q = 0
      · subst hq; simp [Tl_nest, not_Tl_zero, hw0, e]
      · simp [Tl_nest, not_Tl_zero, e, hq]
    · simp only [Tl_add _ hr, w_add, e, hr, ite_false]; ring
  have split2 : ∀ (f g h g' h' : DyckWord → R),
      (∀ q r, f (q.nest + r) = g q * h r + g' q * h' r) → f 0 = 0 →
      S f = X * (S g * S h) + X * (S g' * S h') := by
    intro f g h g' h' H h0
    ext n
    rcases n with _ | n
    · simp [S, sum_path_zero, h0]
    · rw [map_add, coeff_succ_X_mul, coeff_succ_X_mul, coeff_mul, coeff_mul, S, coeff_mk,
        sum_path_succ, ← sum_add_distrib]
      refine sum_congr rfl fun ij _ => ?_
      simp only [S, coeff_mk, H, Finset.sum_mul_sum, sum_add_distrib]
  have eB : B = X * (W * B) + X := by
    conv_lhs => rw [hB, split2 _ _ _ _ _ key (by simp [not_Tl_zero]), S_e]
    simp [hW, hB]
  have eK : K = X * B + X := by
    conv_lhs =>
      rw [hK, split2 _ e (fun r => w σ τ r * if Tl r then 1 else 0) e e (by
        intro q r
        rw [mul_left_comm, key]
        by_cases hq : q = 0
        · subst hq; simp [Hd_iff, hw0, e]
        · simp [Hd_iff, hq, e]) (by simp [not_Tl_zero]), S_e]
    simp [hB]
  have eW : W = G + C (τ - 1) * A + C (σ - 1) * B + C (2 - σ - τ) * K := by
    rw [hW, hG, hA, hB, hK, ← S_smul, ← S_smul, ← S_smul, ← S_add, ← S_add, ← S_add]
    congr 1
    ext q
    exact w_nest h q
  have eB' : B = X * G := by linear_combination (G : R⟦X⟧) * eB - B * eG
  simp only [map_sub, map_add, map_one, map_ofNat] at eW ⊢
  rw [eK, eA, eB'] at eW
  rw [eW] at eG
  linear_combination eG

end Series
/-! ### The midpoint side: transfer operator -/

section Transfer
variable {R : Type*} [CommRing R]

/-- Step lists of length `m` from height `h` to height `0` that stay nonnegative. -/
def sufs : ℕ → ℕ → Finset (List DyckStep)
  | 0, h => if h = 0 then {[]} else ∅
  | m + 1, h => (sufs m (h + 1)).image (U :: ·) ∪
      (if h = 0 then ∅ else (sufs m (h - 1)).image (D :: ·))

lemma mem_sufs (l : List DyckStep) : ∀ m h, l ∈ sufs m h ↔ l.length = m ∧
    (∀ i, (l.take i).count D ≤ h + (l.take i).count U) ∧ l.count D = h + l.count U := by
  induction l with
  | nil =>
    intro m h
    rcases m with _ | m
    · by_cases hh : h = 0 <;> simp [sufs, hh]
      omega
    · simp only [sufs]; split_ifs <;> simp
  | cons x l ih =>
    intro m h
    rcases m with _ | m
    · simp only [sufs]; split_ifs <;> simp
    have hall : (∀ i, ((x :: l).take i).count D ≤ h + ((x :: l).take i).count U) ↔
        ∀ i, (x :: l.take i).count D ≤ h + (x :: l.take i).count U :=
      ⟨fun H i => by simpa using H (i + 1), fun H i => by
        rcases i with _ | i
        · simp
        · simpa using H i⟩
    rw [hall]
    cases x with
    | U =>
      have : U :: l ∈ sufs (m + 1) h ↔ l ∈ sufs m (h + 1) := by
        simp only [sufs]; split_ifs <;> simp
      rw [this, ih]
      simp only [List.length_cons, add_left_inj, List.count_cons, beq_self_eq_true, ite_true,
        show (U == D) = false from rfl, Bool.false_eq_true, ite_false, add_zero]
      refine and_congr Iff.rfl (and_congr (forall_congr' fun i => ?_) ?_) <;> omega
    | D =>
      have : D :: l ∈ sufs (m + 1) h ↔ h ≠ 0 ∧ l ∈ sufs m (h - 1) := by
        simp only [sufs]; split_ifs with hh <;> simp [hh]
      rw [this, ih]
      simp only [List.length_cons, add_left_inj, List.count_cons, beq_self_eq_true, ite_true,
        show (D == U) = false from rfl, Bool.false_eq_true, ite_false, add_zero]
      constructor
      · rintro ⟨h0, h1, h2, h3⟩
        exact ⟨h1, fun i => by have := h2 i; omega, by omega⟩
      · rintro ⟨h1, h2, h3⟩
        have h0 := h2 0
        simp at h0
        exact ⟨by omega, h1, fun i => by have := h2 i; omega, by omega⟩

/-- Weight of a peak at abscissa `x` when the marked abscissa is `k`. -/
def th (σ τ : R) (k x : ℕ) : R := if x < k then σ else if x = k then 1 else τ

/-- Peak weight of a list with the marked abscissa at distance `k` from its start. -/
def pw (σ τ : R) : ℕ → List DyckStep → R
  | _, [] => 1
  | k, x :: l => (if x = U ∧ l.head? = some D then th σ τ k 1 else 1) * pw σ τ (k - 1) l

lemma th_succ (σ τ : R) (k x : ℕ) : th σ τ (k - 1) (x + 1) = th σ τ k (x + 2) := by
  unfold th; split_ifs <;> first | rfl | omega

lemma pw_eq_prod (σ τ : R) (l : List DyckStep) : ∀ k, pw σ τ k l =
    ∏ x ∈ range l.length, if l[x]? = some U ∧ l[x + 1]? = some D then th σ τ k (x + 1) else 1 := by
  induction l with
  | nil => intro k; simp [pw]
  | cons y l ih =>
    intro k
    rw [pw, ih, List.length_cons, prod_range_succ', mul_comm]
    congr 1
    · refine prod_congr rfl fun x _ => ?_
      simp [th_succ]
    · cases l <;> simp

lemma pw_eq (σ τ : R) (n : ℕ) (l : List DyckStep) (hl : l.length = 2 * n) :
    pw σ τ n l = σ ^ peaksLeft n l * τ ^ peaksRight n l := by
  have h1 : pw σ τ n l = ∏ x ∈ range (2 * n + 1), if IsPeakAt l x then th σ τ n x else 1 := by
    rw [prod_range_succ', pw_eq_prod, hl]
    simp [IsPeakAt]
  have h2 : ∀ x, (if IsPeakAt l x then th σ τ n x else 1) =
      (if x < n ∧ IsPeakAt l x then σ else 1) * (if n < x ∧ IsPeakAt l x then τ else 1) := by
    intro x
    unfold th
    rcases lt_trichotomy x n with h | h | h
    · simp [h, h.not_gt]
    · simp [h]
    · simp [h, h.not_gt, h.ne']
  rw [h1, prod_congr rfl fun x _ => h2 x, prod_mul_distrib, prod_ite, prod_ite]
  simp only [prod_const, one_pow, mul_one, peaksLeft, peaksRight]
  congr 3
  · ext x; simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro h; exact ⟨by omega, h⟩
  · ext x; simp only [mem_filter, mem_range, mem_Ioo]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      by_contra h3
      have : l[x]? = none := List.getElem?_eq_none (by omega)
      simp [IsPeakAt, this] at h2
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨by omega, h1, h2⟩

/-- Sum over the two neighbours of a height. -/
def hop {S : Type*} [AddCommMonoid S] (f : ℕ → S) (h : ℕ) : S :=
  f (h + 1) + if h = 0 then 0 else f (h - 1)

def Tr (σ τ : R) (L k h : ℕ) : R := ∑ l ∈ sufs L h, pw σ τ k l

lemma Tr_zero (σ τ : R) (k : ℕ) : Tr σ τ 0 k = fun h => if h = 0 then 1 else 0 := by
  ext h; by_cases hh : h = 0 <;> simp [Tr, sufs, hh, pw]

lemma sum_sufs_succ {M : Type*} [AddCommMonoid M] (f : List DyckStep → M) (m h : ℕ) : ∑ l ∈ sufs (m + 1) h, f l =
    ∑ l ∈ sufs m (h + 1), f (U :: l) + if h = 0 then 0 else ∑ l ∈ sufs m (h - 1), f (D :: l) := by
  rw [sufs, sum_union]
  · congr 1
    · rw [sum_image (by simp)]
    · split_ifs
      · simp
      · rw [sum_image (by simp)]
  · rw [disjoint_left]
    split_ifs <;> simp

lemma Tr_one (σ τ : R) (k : ℕ) : Tr σ τ 1 k = hop (Tr σ τ 0 (k - 1)) := by
  ext h
  rw [Tr, sum_sufs_succ, hop, Tr, Tr]
  simp [pw, sufs]

lemma Tr_succ (σ τ : R) (L k : ℕ) : Tr σ τ (L + 2) k =
    fun h => hop (Tr σ τ (L + 1) (k - 1)) h + (th σ τ k 1 - 1) * Tr σ τ L (k - 2) h := by
  ext h
  rw [Tr, sum_sufs_succ, hop, Tr, Tr, Tr]
  have h1 : ∀ l, pw σ τ k (U :: l) = pw σ τ (k - 1) l +
      (th σ τ k 1 - 1) * if l.head? = some D then pw σ τ (k - 1) l else 0 := by
    intro l; simp only [pw, true_and]; split_ifs <;> ring
  have h2 : ∀ l, pw σ τ k (D :: l) = pw σ τ (k - 1) l := by intro l; simp [pw]
  simp only [h1, h2, sum_add_distrib, ← mul_sum]
  have h3 : ∑ l ∈ sufs (L + 1) (h + 1), (if l.head? = some D then pw σ τ (k - 1) l else 0) =
      ∑ l ∈ sufs L h, pw σ τ (k - 2) l := by
    rw [sum_sufs_succ]
    simp [pw, Nat.sub_sub]
  rw [h3]; ring

/-- `hop` as a linear operator. -/
def H : (ℕ → R) →ₗ[R] (ℕ → R) where
  toFun := hop
  map_add' f g := by ext h; simp only [hop, Pi.add_apply]; split_ifs <;> ring
  map_smul' c f := by ext h; simp only [hop, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

open Polynomial in
/-- Rescaled Chebyshev polynomials: `f (n+2) = X f (n+1) - a f n`. -/
noncomputable def ch (a : R) : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * ch a (n + 1) - C a * ch a n

def e0 : ℕ → R := fun h => if h = 0 then 1 else 0

open Polynomial in
lemma Tr_right (σ τ : R) : ∀ m, Tr σ τ m 0 = aeval H (ch (1 - τ) m) (e0 : ℕ → R)
  | 0 => by rw [Tr_zero, ch, map_one]; rfl
  | 1 => by simp only [Tr_one, Tr_zero, ch, aeval_X]; rfl
  | m + 2 => by
    rw [Tr_succ, ch, map_sub, map_mul, map_mul, aeval_X, aeval_C, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
      Tr_right σ τ (m + 1), Tr_right σ τ m]
    ext h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, th, H, LinearMap.coe_mk, AddHom.coe_mk]
    norm_num
    ring

open Polynomial in
lemma Tr_both (σ τ : R) (m : ℕ) : ∀ k, Tr σ τ (k + m) k =
    aeval H (ch (1 - σ) k * ch (1 - τ) m) (e0 : ℕ → R)
  | 0 => by simp [Tr_right, ch]
  | 1 => by
    have : Tr σ τ (1 + m) 1 = hop (Tr σ τ m 0) := by
      rcases m with _ | m
      · rw [add_zero, Tr_one]
      · rw [show 1 + (m + 1) = m + 2 by ring, Tr_succ]; ext h; simp [th]
    rw [this, Tr_right, ch, map_mul, aeval_X, Module.End.mul_apply]; rfl
  | k + 2 => by
    rw [show k + 2 + m = (k + m) + 2 by ring, Tr_succ, ch,
      show (X * ch (1 - σ) (k + 1) - C (1 - σ) * ch (1 - σ) k) * ch (1 - τ) m =
        X * (ch (1 - σ) (k + 1) * ch (1 - τ) m) - C (1 - σ) * (ch (1 - σ) k * ch (1 - τ) m) by ring,
      map_sub, map_mul, map_mul (aeval H) (C _), aeval_X, aeval_C, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
      show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
      show k + m + 1 = k + 1 + m by ring, Tr_both σ τ m (k + 1), Tr_both σ τ m k]
    ext h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, th, H, LinearMap.coe_mk, AddHom.coe_mk]
    norm_num
    ring

lemma Tr_eq_paths (σ τ : R) (n : ℕ) : Tr σ τ (n + n) n 0 =
    ∑ p : DyckPath n, σ ^ peaksLeft n p.1.toList * τ ^ peaksRight n p.1.toList := by
  symm
  refine sum_bij (fun p _ => p.1.toList) ?_ ?_ ?_ ?_
  · rintro ⟨p, hp⟩ _
    rw [mem_sufs]
    refine ⟨?_, fun i => by simpa using p.count_D_le_count_U i, by simp [p.count_U_eq_count_D]⟩
    have := p.two_mul_semilength_eq_length
    simp only; omega
  · rintro ⟨p, hp⟩ _ ⟨q, hq⟩ _ h
    exact Subtype.ext (DyckWord.ext h)
  · intro l hl
    rw [mem_sufs] at hl
    obtain ⟨h1, h2, h3⟩ := hl
    let p : DyckWord := ⟨l, by omega, fun i => by simpa using h2 i⟩
    have := p.two_mul_semilength_eq_length
    exact ⟨⟨p, by change 2 * p.semilength = l.length at this; omega⟩, mem_univ _, rfl⟩
  · rintro ⟨p, hp⟩ _
    have := p.two_mul_semilength_eq_length
    rw [hp] at this
    exact (pw_eq σ τ n _ this.symm).symm

/-! ### The product recursion and its generating function -/

open Polynomial in
lemma ch_mul (a b : R) (n : ℕ) :
    ch a (n + 4) * ch b (n + 4) = X * (X * (ch a (n + 3) * ch b (n + 3)))
      - C (a + b) * (X * (X * (ch a (n + 2) * ch b (n + 2)))) + C (2 * a * b) * (ch a (n + 2) * ch b (n + 2))
      + C (a * b) * (X * (X * (ch a (n + 1) * ch b (n + 1)))) - C (a * b * (a * b)) * (ch a n * ch b n) := by
  simp only [ch, map_add, map_mul, map_ofNat]
  ring

/-- The vector `f_n(H) g_n(H) e0`. -/
noncomputable def Phi (a b : R) (n : ℕ) : ℕ → R :=
  Polynomial.aeval H (ch a n * ch b n) (e0 : ℕ → R)

lemma aeval_X_mul (p : Polynomial R) (v : ℕ → R) :
    Polynomial.aeval H (Polynomial.X * p) v = hop (Polynomial.aeval H p v) := by
  rw [map_mul, Polynomial.aeval_X, Module.End.mul_apply]; rfl

lemma aeval_C_mul (c : R) (p : Polynomial R) (v : ℕ → R) :
    Polynomial.aeval H (Polynomial.C c * p) v = c • Polynomial.aeval H p v := by
  rw [map_mul, Polynomial.aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply]

lemma Phi_rec (a b : R) (n h : ℕ) : Phi a b (n + 4) h = hop (hop (Phi a b (n + 3))) h
    - (a + b) * hop (hop (Phi a b (n + 2))) h + 2 * a * b * Phi a b (n + 2) h
    + a * b * hop (hop (Phi a b (n + 1))) h - a * b * (a * b) * Phi a b n h := by
  simp only [Phi, ch_mul, map_add (Polynomial.aeval (R := R) (H (R := R))),
    map_sub (Polynomial.aeval (R := R) (H (R := R))), LinearMap.add_apply, LinearMap.sub_apply,
    aeval_X_mul, aeval_C_mul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

lemma Phi_zero (a b : R) : Phi a b 0 = e0 := by simp [Phi, ch]

open Polynomial in
lemma Phi_one (a b : R) (h : ℕ) : Phi a b 1 h = hop (hop (Phi a b 0)) h := by
  have : ch a 1 * ch b 1 = X * (X * (ch a 0 * ch b 0)) := by simp only [ch]; ring
  rw [Phi, this, aeval_X_mul, aeval_X_mul]; rfl

open Polynomial in
lemma Phi_two (a b : R) (h : ℕ) : Phi a b 2 h = hop (hop (Phi a b 1)) h
    - (a + b) * hop (hop (Phi a b 0)) h + a * b * Phi a b 0 h := by
  have : ch a 2 * ch b 2 = X * (X * (ch a 1 * ch b 1)) - C (a + b) * (X * (X * (ch a 0 * ch b 0)))
      + C (a * b) * (ch a 0 * ch b 0) := by
    simp only [ch, map_add, map_mul]; ring
  simp only [Phi, this, map_add (Polynomial.aeval (R := R) (H (R := R))),
    map_sub (Polynomial.aeval (R := R) (H (R := R))), LinearMap.add_apply, LinearMap.sub_apply,
    aeval_X_mul, aeval_C_mul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

open Polynomial in
lemma Phi_three (a b : R) (h : ℕ) : Phi a b 3 h = hop (hop (Phi a b 2)) h
    - (a + b) * hop (hop (Phi a b 1)) h + 2 * a * b * Phi a b 1 h
    + a * b * hop (hop (Phi a b 0)) h := by
  have : ch a 3 * ch b 3 = X * (X * (ch a 2 * ch b 2)) - C (a + b) * (X * (X * (ch a 1 * ch b 1)))
      + C (2 * a * b) * (ch a 1 * ch b 1) + C (a * b) * (X * (X * (ch a 0 * ch b 0))) := by
    simp only [ch, map_add, map_mul, map_ofNat]; ring
  simp only [Phi, this, map_add (Polynomial.aeval (R := R) (H (R := R))),
    map_sub (Polynomial.aeval (R := R) (H (R := R))), LinearMap.add_apply, LinearMap.sub_apply,
    aeval_X_mul, aeval_C_mul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

open PowerSeries

lemma hop_lin (u : ℕ → R) (v : ℕ → R⟦X⟧) : hop (fun h => C (u h) + X * v h) =
    fun h => C (hop u h) + X * hop v h := by
  ext1 h; simp only [hop]; split_ifs
  · simp
  · simp only [map_add]; ring

lemma coeff_hop (v : ℕ → R⟦X⟧) (n h : ℕ) :
    coeff n (hop v h) = hop (fun h => coeff n (v h)) h := by
  simp only [hop]; split_ifs <;> simp

noncomputable def F (a b : R) (k h : ℕ) : R⟦X⟧ := PowerSeries.mk fun n => Phi a b (n + k) h

lemma F_step (a b : R) (k : ℕ) : F a b k = fun h => C (Phi a b k h) + X * F a b (k + 1) h := by
  ext h n
  rcases n with _ | n
  · simp [F]
  · rw [map_add, coeff_succ_X_mul, coeff_C]
    simp [F, show n + 1 + k = n + (k + 1) by ring]

lemma F_four (a b : R) (h : ℕ) : F a b 4 h = hop (hop (F a b 3)) h
    - C (a + b) * hop (hop (F a b 2)) h + C (2 * a * b) * F a b 2 h
    + C (a * b) * hop (hop (F a b 1)) h - C (a * b * (a * b)) * F a b 0 h := by
  ext n
  have hc : ∀ k, coeff n (hop (hop (F a b k)) h) = hop (hop (Phi a b (n + k))) h := by
    intro k
    rw [coeff_hop]; congr 1; ext1 j; rw [coeff_hop]; simp [F]
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, hc]
  simp only [F, coeff_mk, Phi_rec, add_zero]

/-- Linear system for the midpoint generating functions, indexed by the starting height. -/
lemma F_eq (a b : R) (h : ℕ) :
    (1 - 2 * C (a * b) * X ^ 2 + C (a * b) ^ 2 * X ^ 4) * F a b 0 h =
      (X - C (a + b) * X ^ 2 + C (a * b) * X ^ 3) * hop (hop (F a b 0)) h
        + C (e0 h) * (1 - C (a * b) * X ^ 2) := by
  have ef : ∀ k, F a b k h = C (Phi a b k h) + X * F a b (k + 1) h :=
    fun k => congrFun (F_step a b k) h
  have em : ∀ k, hop (hop (F a b k)) h =
      C (hop (hop (Phi a b k)) h) + X * hop (hop (F a b (k + 1))) h := by
    intro k
    conv_lhs => rw [F_step, hop_lin, hop_lin]
  have f4 := F_four a b h
  have p1 := congrArg (C (R := R)) (Phi_one a b h)
  have p2 := congrArg (C (R := R)) (Phi_two a b h)
  have p3 := congrArg (C (R := R)) (Phi_three a b h)
  have p0 := congrArg (C (R := R)) (congrFun (Phi_zero a b) h)
  simp only [map_add, map_sub, map_mul, map_ofNat] at f4 p1 p2 p3 p0 ⊢
  linear_combination ef 0 + X * ef 1 + X ^ 2 * ef 2 + X ^ 3 * ef 3 + X ^ 4 * f4 + X * p1
    + X ^ 2 * p2 + X ^ 3 * p3 - 2 * (C a * C b) * X ^ 2 * (ef 0 + X * ef 1)
    - X * (em 0 + X * em 1 + X ^ 2 * em 2) + (C a + C b) * X ^ 2 * (em 0 + X * em 1)
    - (C a * C b) * X ^ 3 * em 0 + (1 - C a * C b * X ^ 2) * p0

/-- The linear system has at most one solution. -/
lemma F_unique (c : R) (D : ℕ → R⟦X⟧)
    (hD : ∀ h, (1 - C c * X ^ 2) ^ 2 * D h =
      (X - C c * X ^ 2 + C c * X ^ 3) * hop (hop D) h) : ∀ h, D h = 0 := by
  have key : ∀ n h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro h
      have h1 : ∀ (v : ℕ → R⟦X⟧), (∀ h, X ^ n ∣ v h) → ∀ h, X ^ n ∣ hop v h := by
        intro v hv h; unfold hop; split_ifs
        · simpa using hv _
        · exact dvd_add (hv _) (hv _)
      obtain ⟨q, hq⟩ := h1 _ (h1 _ ih) h
      obtain ⟨r, hr⟩ := ih h
      have h2 := hD h
      rw [hq] at h2
      refine ⟨(1 - C c * X + C c * X ^ 2) * q + (2 * C c * X - C c ^ 2 * X ^ 3) * r, ?_⟩
      linear_combination h2 + (2 * C c * X ^ 2 - C c ^ 2 * X ^ 4) * hr
  intro h
  ext n
  exact X_pow_dvd_iff.1 (key (n + 1) h) n (Nat.lt_succ_self n)

/-- The geometric solution built from a root `g` of the quadratic. -/
noncomputable def geo (g r : R⟦X⟧) (h : ℕ) : R⟦X⟧ := if Even h then g * r ^ (h / 2) else 0

lemma geo_even (g r : R⟦X⟧) (j : ℕ) : geo g r (2 * j) = g * r ^ j := by simp [geo]
lemma geo_odd (g r : R⟦X⟧) (j : ℕ) : geo g r (2 * j + 1) = 0 := by simp [geo]

lemma F_zero_eq (a b : R) (hab : a + b = a * b) (g : R⟦X⟧)
    (hg : (1 - C (a * b) * X ^ 2) * g =
      1 + (X - C (a * b) * X ^ 2 + C (a * b) * X ^ 3) * g ^ 2) : F a b 0 0 = g := by
  set c := C (a * b) with hc
  set r := (1 - c * X ^ 2) * g - 1 with hr
  have sol : ∀ h, (1 - c * X ^ 2) ^ 2 * geo g r h =
      (X - c * X ^ 2 + c * X ^ 3) * hop (hop (geo g r)) h + C (e0 h) * (1 - c * X ^ 2) := by
    intro h
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' h
    · rcases j with _ | j
      · have : hop (hop (geo g r)) (2 * 0) = g * r + g := by
          have h2 := geo_even g r 1
          have h0 := geo_even g r 0
          simp only [mul_one, pow_one, mul_zero, pow_zero] at h2 h0
          simp [hop, h2, h0]
        rw [this, geo_even]
        simp only [e0, mul_zero, ite_true, map_one, pow_zero]
        linear_combination (1 - c * X ^ 2) * hg - (X - c * X ^ 2 + c * X ^ 3) * g * hr
      · have : hop (hop (geo g r)) (2 * (j + 1)) = g * r ^ (j + 2) + 2 * (g * r ^ (j + 1)) + g * r ^ j := by
          have e1 : 2 * (j + 1) + 1 + 1 = 2 * (j + 2) := by ring
          have e2 : 2 * (j + 1) - 1 - 1 = 2 * j := by omega
          have e3 : 2 * (j + 1) - 1 + 1 = 2 * (j + 1) := by omega
          simp only [hop, Nat.add_sub_cancel, e1, e2, e3, geo_even]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          ring
        rw [this, geo_even]
        have h0 : e0 (R := R) (2 * (j + 1)) = 0 := by simp [e0]
        rw [h0, map_zero, zero_mul, add_zero]
        have hr' : 1 + r = (1 - c * X ^ 2) * g := by rw [hr]; ring
        have hrq : r = (X - c * X ^ 2 + c * X ^ 3) * g ^ 2 := by rw [hr, hg]; ring
        have : g * r ^ (j + 2) + 2 * (g * r ^ (j + 1)) + g * r ^ j = g * r ^ j * (1 + r) ^ 2 := by ring
        rw [this, hr', pow_succ]
        linear_combination (1 - c * X ^ 2) ^ 2 * g * r ^ j * hrq
    · have : hop (hop (geo g r)) (2 * j + 1) = 0 := by
        have e1 : 2 * j + 1 + 1 + 1 = 2 * (j + 1) + 1 := by ring
        have e2 : 2 * j + 1 + 1 - 1 = 2 * j + 1 := by omega
        simp only [hop, Nat.add_sub_cancel, e1, geo_odd]
        rcases j with _ | j
        · simp
        · have e3 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
          simp [e3, geo_odd]
      rw [this, geo_odd]
      simp [e0]
  have hz := F_unique (a * b) (fun h => F a b 0 h - geo g r h) (by
    intro h
    have hs : hop (hop fun h => F a b 0 h - geo g r h) h =
        hop (hop (F a b 0)) h - hop (hop (geo g r)) h := by
      simp only [hop]; split_ifs <;> ring
    rw [hs]
    have h1 := F_eq a b h
    have h2 := sol h
    rw [hab] at h1
    rw [← hc] at h1 ⊢
    linear_combination h1 - h2) 0
  have := geo_even g r 0
  simp only [mul_zero, pow_zero, mul_one] at this
  rw [this] at hz
  exact sub_eq_zero.1 hz

/-- The generating function of `σ ^ peaksLeft * τ ^ peaksRight` satisfies the same quadratic. -/
theorem right_eq (σ τ : R) (h : σ * τ = 1) (g : R⟦X⟧)
    (hg : (1 + C (σ + τ - 2) * X ^ 2) * g =
      1 + X * (1 + C (σ + τ - 2) * X - C (σ + τ - 2) * X ^ 2) * g ^ 2) (n : ℕ) :
    ∑ p : DyckPath n, σ ^ peaksLeft n p.1.toList * τ ^ peaksRight n p.1.toList = coeff n g := by
  have h1 : (1 - σ) * (1 - τ) = -(σ + τ - 2) := by linear_combination h
  rw [← F_zero_eq (1 - σ) (1 - τ) (by rw [h1]; ring) g (by
    rw [h1, map_neg]; linear_combination hg), ← Tr_eq_paths, Tr_both]
  simp [F, Phi]

end Transfer
/-! ### A112412: the two counts agree -/

section Final
open LaurentPolynomial

lemma laurent_count {ι : Type*} [Fintype ι] (f g : ι → ℕ) (d : ℤ) :
    (∑ p, (T 1 : ℤ[T;T⁻¹]) ^ f p * T (-1) ^ g p).coeff d = ((#{p | (f p : ℤ) - g p = d} : ℕ) : ℤ) := by
  have : ∀ p, (T 1 : ℤ[T;T⁻¹]) ^ f p * T (-1) ^ g p = T ((f p : ℤ) - g p) := by
    intro p; rw [T_pow, T_pow, ← T_add]; congr 1; ring
  simp only [this, card_filter]
  push_cast
  simp [Finset.sum_apply']

/-- Short ascents minus short descents has the distribution of peaks left of the midpoint minus
peaks right of it. -/
theorem equidistributed (n : ℕ) (d : ℤ) :
    #{p : DyckPath n | (shortAscents p.1.toList : ℤ) - shortDescents p.1.toList = d} =
      #{p : DyckPath n | (peaksLeft n p.1.toList : ℤ) - peaksRight n p.1.toList = d} := by
  have h : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
  have key := right_eq (T 1 : ℤ[T;T⁻¹]) (T (-1)) h _ (left_eq h) n
  have hs : PowerSeries.coeff n (S (w (T 1 : ℤ[T;T⁻¹]) (T (-1)))) =
      ∑ p : DyckPath n, (T 1 : ℤ[T;T⁻¹]) ^ shortAscents p.1.toList *
        T (-1) ^ shortDescents p.1.toList := by
    simp only [S, PowerSeries.coeff_mk, w, shortAscents, shortDescents, shortRuns_eq]
  rw [hs] at key
  have := congrArg (fun q : ℤ[T;T⁻¹] => q.coeff d) key
  simp only [laurent_count] at this
  exact_mod_cast this.symm

/-- Scambler's comment in A112412. -/
theorem A112412_midpoint (n : ℕ) :
    #{p : DyckPath n | shortAscents p.1.toList = shortDescents p.1.toList} =
      #{p : DyckPath n | peaksLeft n p.1.toList = peaksRight n p.1.toList} := by
  simpa [sub_eq_zero] using equidistributed n 0

end Final

/-! ### A132889: short ascents right of the midpoint -/

/-- Ascents of length one that start at abscissa `m` or later. -/
def shortAscentsFrom (m : ℕ) (l : List DyckStep) : ℕ :=
  #{i ∈ range l.length | m ≤ i ∧ IsShortRun U l i}

lemma sum_paths {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List DyckStep → M) :
    ∑ p : DyckPath n, f p.1.toList = ∑ l ∈ sufs (2 * n) 0, f l := by
  refine sum_bij (fun p _ => p.1.toList) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨p, hp⟩ _
    rw [mem_sufs]
    have := p.two_mul_semilength_eq_length
    rw [hp] at this
    exact ⟨this.symm, fun i => by simpa using p.count_D_le_count_U i, by simp [p.count_U_eq_count_D]⟩
  · rintro ⟨p, hp⟩ _ ⟨q, hq⟩ _ h
    exact Subtype.ext (DyckWord.ext h)
  · intro l hl
    rw [mem_sufs] at hl
    obtain ⟨h1, h2, h3⟩ := hl
    let p : DyckWord := ⟨l, by omega, fun i => by simpa using h2 i⟩
    have := p.two_mul_semilength_eq_length
    exact ⟨⟨p, by change 2 * p.semilength = l.length at this; omega⟩, mem_univ _, rfl⟩

lemma dud (j : ℕ) : ∀ M h, ∑ l ∈ sufs (M + 3) h,
      (if l[j]? = some D ∧ l[j + 1]? = some U ∧ l[j + 2]? = some D then 1 else 0) =
    ∑ l ∈ sufs (M + 1) h, if l[j]? = some D then 1 else 0 := by
  induction j with
  | zero =>
    intro M h
    rw [sum_sufs_succ, sum_sufs_succ _ M]
    by_cases hh : h = 0
    · simp [hh]
    · rw [ite_eq_right hh, ite_eq_right hh, sum_sufs_succ, sum_sufs_succ _ (M + 1)]
      have e : ∑ l ∈ sufs (M + 1) (h - 1 + 1), (if l[0]? = some D then 1 else 0) = #(sufs M (h - 1)) := by
        rw [sum_sufs_succ, ite_eq_right (Nat.succ_ne_zero _)]
        simp
      simpa using e
  | succ j ih =>
    intro M h
    rcases M with _ | M
    · rw [sum_sufs_succ, sum_sufs_succ _ 0]
      have hl : ∀ k, ∀ l ∈ sufs 2 k, l.length = 2 := fun k l hl => ((mem_sufs l _ _).1 hl).1
      have hl' : ∀ k, ∀ l ∈ sufs 0 k, l.length = 0 := fun k l hl => ((mem_sufs l _ _).1 hl).1
      have z : ∀ k, ∑ l ∈ sufs 2 k,
          (if l[j]? = some D ∧ l[j + 1]? = some U ∧ l[j + 2]? = some D then 1 else 0) = 0 := by
        intro k
        refine sum_eq_zero fun l h => ?_
        have : l[j + 2]? = none := List.getElem?_eq_none (by rw [hl k l h]; omega)
        simp [this]
      have z' : ∀ k, ∑ l ∈ sufs 0 k, (if l[j]? = some D then 1 else 0) = 0 := by
        intro k
        refine sum_eq_zero fun l h => ?_
        have : l[j]? = none := List.getElem?_eq_none (by rw [hl' k l h]; omega)
        simp [this]
      simp only [List.getElem?_cons_succ, z, z']
    · rw [sum_sufs_succ, sum_sufs_succ _ (M + 1)]
      simp only [List.getElem?_cons_succ, ih]

lemma last_D (m : ℕ) : ∀ h, ∀ l ∈ sufs (m + 1) h, l[m]? = some D := by
  induction m with
  | zero =>
    intro h l hl
    obtain ⟨h1, _, h3⟩ := (mem_sufs l _ _).1 hl
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 h1
    cases x <;> simp at h3 ⊢
  | succ m ih =>
    intro h l
    rw [sufs]
    split_ifs <;> simp only [mem_union, mem_image, notMem_empty, or_false]
    · rintro ⟨l, hl, rfl⟩; simpa using ih _ l hl
    · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩) <;> simpa using ih _ l hl

/-- Deleting the `UD` of a `DUD` factor: short ascents right of the midpoint of paths of semilength
`n + 1` against down steps right of the midpoint of paths of semilength `n`. -/
theorem shortAscents_right (n : ℕ) :
    ∑ p : DyckPath (n + 1), shortAscentsFrom (n + 1) p.1.toList =
      ∑ p : DyckPath n, (p.1.toList.drop n).count D := by
  rw [sum_paths (n + 1) (shortAscentsFrom (n + 1)), sum_paths n fun l => (l.drop n).count D]
  have h1 : ∀ l ∈ sufs (2 * (n + 1)) 0, shortAscentsFrom (n + 1) l = ∑ j ∈ Ico n (2 * n),
      if l[j]? = some D ∧ l[j + 1]? = some U ∧ l[j + 2]? = some D then 1 else 0 := by
    intro l hl
    have hlen := ((mem_sufs l _ _).1 hl).1
    have hlast := last_D (2 * n + 1) 0 l hl
    rw [← card_filter, shortAscentsFrom]
    symm
    refine card_bij (fun j _ => j + 1) ?_ (by simp) ?_
    · intro j hj
      simp only [mem_filter, mem_Ico, mem_range] at hj ⊢
      refine ⟨by omega, by omega, hj.2.2.1, Or.inr ?_, ?_⟩
      · simp [hj.2.1]
      · simp [hj.2.2.2]
    · intro i hi
      simp only [mem_filter, mem_range] at hi
      unfold IsShortRun at hi
      obtain ⟨hi1, hi2, hi3, hi4, hi5⟩ := hi
      have hne : i ≠ 2 * n + 1 := by rintro rfl; simp [hlast] at hi3
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hD : ∀ k, k < 2 * (n + 1) → l[k]? ≠ some U → l[k]? = some D := by
        intro k hk h
        rw [List.getElem?_eq_getElem (by omega)] at h ⊢
        cases hx : l[k] <;> simp_all
      refine ⟨j, ?_, rfl⟩
      simp only [mem_filter, mem_Ico]
      exact ⟨by omega, hD _ (by omega) (by simpa using hi4), hi3, hD _ (by omega) hi5⟩
  have h2 : ∀ l ∈ sufs (2 * n) 0, (l.drop n).count D =
      ∑ j ∈ Ico n (2 * n), if l[j]? = some D then 1 else 0 := by
    intro l hl
    have hlen := ((mem_sufs l _ _).1 hl).1
    have aux : ∀ l : List DyckStep, l.count D = ∑ j ∈ range l.length, if l[j]? = some D then 1 else 0 := by
      intro l
      induction l with
      | nil => simp
      | cons x l ih =>
        rw [List.length_cons, sum_range_succ', List.count_cons, ih]
        cases x <;> simp
    rw [aux, sum_Ico_eq_sum_range, List.length_drop, hlen]
    simp [List.getElem?_drop]
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_comm, sum_comm (s := sufs (2 * n) 0)]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨M, hM⟩ : ∃ M, 2 * n = M + 1 := ⟨2 * n - 1, by have := mem_Ico.1 hj; omega⟩
  rw [show 2 * (n + 1) = M + 3 by omega, hM, dud]

/-! ### Splitting at the midpoint -/

/-- Number of nonnegative paths of `k` steps between heights `0` and `h`. -/
def bal (k h : ℕ) : ℕ := #(sufs k h)

lemma bal_succ (k : ℕ) : bal (k + 1) = hop (bal k) := by
  ext h; simp only [bal, card_eq_sum_ones, sum_sufs_succ, hop]

lemma bal_eq_zero (k : ℕ) : ∀ h, k < h → bal k h = 0 := by
  induction k with
  | zero => intro h hh; simp [bal, sufs, hh.ne']
  | succ k ih =>
    intro h hh
    rw [bal_succ, hop, ih _ (by omega), ite_eq_right (by omega), ih _ (by omega)]

lemma sum_drop (f : List DyckStep → ℕ) (k m : ℕ) : ∀ h,
    ∑ l ∈ sufs (k + m) h, f (l.drop k) = (hop^[k] fun h => ∑ l ∈ sufs m h, f l) h := by
  induction k with
  | zero => intro h; simp
  | succ k ih =>
    intro h
    rw [show k + 1 + m = (k + m) + 1 by ring, sum_sufs_succ, Function.iterate_succ_apply', hop]
    simp only [List.drop_succ_cons, ih]

lemma hop_zero_eq (k : ℕ) : ∀ v : ℕ → ℕ, (hop^[k] v) 0 = ∑ h ∈ range (k + 1), bal k h * v h := by
  induction k with
  | zero => intro v; simp [bal, sufs]
  | succ k ih =>
    intro v
    rw [Function.iterate_succ_apply, ih]
    have e1 : ∑ h ∈ range (k + 1), bal k h * hop v h =
        ∑ h ∈ range (k + 1), bal k h * v (h + 1) + ∑ h ∈ range k, bal k (h + 1) * v h := by
      rw [sum_range_succ' (fun h => bal k h * hop v h), sum_range_succ' (fun h => bal k h * v (h + 1))]
      simp only [hop, mul_add, sum_add_distrib]
      simp
      ring
    have e2 : ∑ h ∈ range (k + 1 + 1), bal (k + 1) h * v h =
        ∑ h ∈ range (k + 1), bal k h * v (h + 1) + ∑ h ∈ range (k + 2), bal k (h + 1) * v h := by
      rw [sum_range_succ' (fun h => bal (k + 1) h * v h), sum_range_succ' (fun h => bal k (h + 1) * v h)]
      simp only [bal_succ, hop, add_mul, sum_add_distrib]
      simp
      ring
    have e3 : ∑ h ∈ range (k + 2), bal k (h + 1) * v h = ∑ h ∈ range k, bal k (h + 1) * v h := by
      rw [sum_range_succ, sum_range_succ, bal_eq_zero k (k + 1) (by omega),
        bal_eq_zero k (k + 1 + 1) (by omega)]
      ring
    rw [e1, e2, e3]

lemma count_add (l : List DyckStep) : l.count U + l.count D = l.length := by
  induction l with
  | nil => simp
  | cons x l ih => cases x <;> simp <;> omega

/-- Down steps right of the midpoint, summed by the height `h` at the midpoint. -/
theorem sum_down_right (n : ℕ) : ∑ p : DyckPath n, (p.1.toList.drop n).count D =
    ∑ h ∈ range (n + 1), bal n h ^ 2 * ((n + h) / 2) := by
  rw [sum_paths n fun l => (l.drop n).count D, two_mul, sum_drop (fun l => l.count D), hop_zero_eq]
  refine sum_congr rfl fun h _ => ?_
  have : ∀ l ∈ sufs n h, l.count D = (n + h) / 2 := by
    intro l hl
    obtain ⟨h1, _, h3⟩ := (mem_sufs l _ _).1 hl
    have := count_add l
    omega
  rw [sum_congr rfl this, sum_const, smul_eq_mul, ← bal]; ring

/-! ### Closed form -/

lemma bal_ballot (n : ℕ) : ∀ d h, h + 2 * d = n →
    (bal n h : ℤ) = n.choose d - if d = 0 then 0 else (n.choose (d - 1) : ℤ) := by
  induction n with
  | zero =>
    intro d h hh
    obtain ⟨rfl, rfl⟩ : d = 0 ∧ h = 0 := by omega
    simp [bal, sufs]
  | succ n ih =>
    intro d h hh
    rw [bal_succ, hop]
    rcases d with _ | d
    · obtain rfl : h = n + 1 := by omega
      rw [bal_eq_zero n _ (by omega)]
      simp [ih 0 n (by omega)]
    · rw [Nat.cast_add, ih d (h + 1) (by omega)]
      rcases h with _ | h
      · obtain rfl : n = 2 * d + 1 := by omega
        have hsym : (2 * d + 1).choose (d + 1) = (2 * d + 1).choose d := by
          rw [← Nat.choose_symm_of_eq_add (by omega : 2 * d + 1 = d + (d + 1))]
        rcases d with _ | d
        · simp
        · simp only [ite_true, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false, Nat.cast_zero, add_zero]
          have e1 : (2 * (d + 1) + 1 + 1).choose (d + 1 + 1) =
            (2 * (d + 1) + 1).choose (d + 1) + (2 * (d + 1) + 1).choose (d + 1 + 1) :=
            Nat.choose_succ_succ _ _
          have e2 : (2 * (d + 1) + 1 + 1).choose (d + 1) =
            (2 * (d + 1) + 1).choose d + (2 * (d + 1) + 1).choose (d + 1) :=
            Nat.choose_succ_succ _ _
          rw [e1, e2, hsym]
          push_cast; ring
      · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        rw [ih (d + 1) h (by omega)]
        rcases d with _ | d
        · simp
        · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
          rw [Nat.choose_succ_succ _ (d + 1), Nat.choose_succ_succ _ d]
          push_cast; ring

lemma bal_closed (n d h : ℕ) (hh : h + 2 * d = n) :
    (n + 1) * bal n h = (h + 1) * (n + 1).choose d := by
  have h1 := bal_ballot n d h hh
  zify
  rcases d with _ | d
  · simp at h1 hh; subst hh; rw [h1]; simp
  · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h1
    have e1 := Nat.add_one_mul_choose_eq n d
    have e2 := Nat.choose_succ_succ n d
    zify at e1 e2 hh
    rw [h1]
    linear_combination (n + 1 : ℤ) * (-e2) + (-2 : ℤ) * e1 - ((n + 1).choose (d + 1) : ℤ) * hh

lemma bal_parity (n : ℕ) : ∀ h, (n + h) % 2 = 1 → bal n h = 0 := by
  induction n with
  | zero => intro h hh; have : h ≠ 0 := by rintro rfl; simp at hh
            simp [bal, sufs, this]
  | succ n ih =>
    intro h hh
    rw [bal_succ, hop, ih _ (by omega)]
    split_ifs
    · rfl
    · rw [ih _ (by omega)]

/-- Deutsch's closed formula for A132889, cleared of its denominator. -/
theorem closed_form (n : ℕ) : (n + 1) ^ 2 * ∑ h ∈ range (n + 1), bal n h ^ 2 * ((n + h) / 2) =
    ∑ k ∈ Icc ((n + 1) / 2) n, k * (2 * k + 1 - n) ^ 2 * (n + 1).choose (n - k) ^ 2 := by
  rw [mul_sum]
  symm
  refine sum_of_injOn (fun k => 2 * k - n) ?_ ?_ ?_ ?_
  · intro a ha b hb h
    simp only [coe_Icc, Set.mem_Icc] at ha hb h; omega
  · intro k hk
    simp only [coe_Icc, Set.mem_Icc, coe_range, Set.mem_Iio] at hk ⊢; omega
  · intro h hh hn
    rw [bal_parity n h]
    · simp
    · by_contra hp
      refine hn ⟨(n + h) / 2, ?_, ?_⟩ <;> simp only [mem_range, coe_Icc, Set.mem_Icc] at hh ⊢ <;> omega
  · intro k hk
    have hk := mem_Icc.1 hk
    have := bal_closed n (n - k) (2 * k - n) (by omega)
    rw [show (n + (2 * k - n)) / 2 = k by omega, show 2 * k + 1 - n = 2 * k - n + 1 by omega]
    calc _ = k * ((2 * k - n + 1) * (n + 1).choose (n - k)) ^ 2 := by ring
      _ = _ := by rw [← this]; ring

/-! ### Two-row insertion for 321-avoiding words

Words are stored with the latest letter first. -/

/-- Number of elements of `R` below `v`. -/
def cl (R : Finset ℕ) (v : ℕ) : ℕ := #{r ∈ R | r < v}

lemma cl_insert {R : Finset ℕ} {x : ℕ} (hx : x ∉ R) (v : ℕ) :
    cl (insert x R) v = cl R v + if x < v then 1 else 0 := by
  unfold cl
  rw [filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (by simp [hx])]
  · rfl

lemma cl_mono (R : Finset ℕ) {a b : ℕ} (h : a ≤ b) : cl R a ≤ cl R b :=
  card_le_card fun r hr => by simp only [mem_filter] at hr ⊢; exact ⟨hr.1, by omega⟩

lemma cl_congr {R : Finset ℕ} {a b : ℕ} (h : a ≤ b) (H : ∀ r ∈ R, r < b → r < a) :
    cl R a = cl R b :=
  le_antisymm (cl_mono R h) (card_le_card fun r hr => by
    simp only [mem_filter] at hr ⊢; exact ⟨hr.1, H r hr.1 hr.2⟩)

lemma cl_all {R : Finset ℕ} {a : ℕ} (H : ∀ r ∈ R, r < a) : cl R a = #R := by
  unfold cl; rw [filter_true_of_mem H]

lemma cl_le (R : Finset ℕ) (a : ℕ) : cl R a ≤ #R := card_filter_le _ _

/-- Longest increasing subsequence with all values below `v`. -/
def L : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: w, v => if x < v then max (L w v) (L w x + 1) else L w v

/-- Some letter above `v` has a larger letter before it. -/
def Mid : List ℕ → ℕ → Prop
  | [], _ => False
  | x :: w, v => Mid w v ∨ (v < x ∧ ∃ z ∈ w, x < z)

/-- 321-avoidance, letter by letter. -/
def Av : List ℕ → Prop
  | [] => True
  | x :: w => Av w ∧ ¬ Mid w x

/-- `Reach w R S`: inserting `w` gives first row `R` and second row `S`. -/
inductive Reach : List ℕ → Finset ℕ → Finset ℕ → Prop
  | nil : Reach [] ∅ ∅
  | app {w R S x} : Reach w R S → x ∉ R → x ∉ S → (∀ r ∈ R, r < x) → Reach (x :: w) (insert x R) S
  | bump {w B S x y} : Reach w (insert y B) S → y ∉ B → x ∉ B → x ∉ S → x < y →
      (∀ r ∈ B, r < y → r < x) → (∀ s ∈ S, s < y) → Reach (x :: w) (insert x B) (insert y S)

/-- The two rows form a standard tableau. -/
def Valid (R S : Finset ℕ) : Prop := ∀ v, cl S v ≤ cl R v

namespace Reach
variable {w : List ℕ} {R S : Finset ℕ}

lemma mem (h : Reach w R S) : ∀ x, x ∈ w ↔ x ∈ R ∨ x ∈ S := by
  induction h with
  | nil => simp
  | app _ _ _ _ ih => intro z; simp [ih]; tauto
  | bump _ _ _ _ _ _ _ ih => intro z; simp [ih]; tauto

lemma disj (h : Reach w R S) : ∀ x ∈ R, x ∉ S := by
  induction h with
  | nil => simp
  | app _ _ hS _ ih =>
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact hS
    · exact ih z hz
  | bump _ hyB _ hS hxy _ _ ih =>
    intro z hz hz'
    rcases mem_insert.1 hz with rfl | hz <;> rcases mem_insert.1 hz' with rfl | hz'
    · omega
    · exact hS hz'
    · exact hyB hz
    · exact ih z (mem_insert_of_mem hz) hz'

lemma nodup (h : Reach w R S) : w.Nodup := by
  induction h with
  | nil => simp
  | app h hR hS _ ih => rw [List.nodup_cons, h.mem]; tauto
  | bump h hy hB hS hxy _ _ ih =>
    rw [List.nodup_cons, h.mem, mem_insert]
    refine ⟨?_, ih⟩
    rintro ((rfl | h) | h)
    · omega
    · exact hB h
    · exact hS h

lemma L_eq (h : Reach w R S) : ∀ v, L w v = cl R v := by
  induction h with
  | nil => simp [L, cl]
  | @app w R S x _ hR _ hlt ih =>
    intro v
    rw [L, ih, ih, cl_insert hR]
    split_ifs with hv
    · rw [cl_congr hv.le fun r hr _ => hlt r hr]; omega
    · rfl
  | @bump w B S x y _ hy hB _ hxy hgap _ ih =>
    intro v
    rw [L, ih, ih, cl_insert hB, cl_insert hy, cl_insert hy]
    have h1 : ¬ y < x := by omega
    split_ifs with hv hyv hyv
    · have := cl_mono B hv.le; omega
    · rw [cl_congr hv.le fun r hr hrv => hgap r hr (by omega)]; omega
    · omega
    · rfl

lemma mid_iff (h : Reach w R S) : ∀ v, Mid w v ↔ ∃ r ∈ R, ∃ m ∈ S, v < r ∧ r < m := by
  induction h with
  | nil => simp [Mid]
  | @app w R S x h hR _ hlt ih =>
    intro v
    rw [Mid, ih]
    constructor
    · rintro (⟨r, hr, m, hm, h1⟩ | ⟨hv, z, hz, hxz⟩)
      · exact ⟨r, mem_insert_of_mem hr, m, hm, h1⟩
      · rcases (h.mem z).1 hz with hz | hz
        · have := hlt z hz; omega
        · exact ⟨x, mem_insert_self _ _, z, hz, hv, hxz⟩
    · rintro ⟨r, hr, m, hm, h1, h2⟩
      rcases mem_insert.1 hr with rfl | hr
      · exact Or.inr ⟨h1, m, (h.mem m).2 (Or.inr hm), h2⟩
      · exact Or.inl ⟨r, hr, m, hm, h1, h2⟩
  | @bump w B S x y h hy hB _ hxy hgap hS ih =>
    intro v
    have hno : ∀ r ∈ insert y B, ∀ m ∈ S, r < m → r < x := by
      intro r hr m hm hrm
      have := hS m hm
      rcases mem_insert.1 hr with rfl | hr
      · omega
      · exact hgap r hr (by omega)
    rw [Mid, ih]
    constructor
    · intro H
      have hv : v < x := by
        rcases H with ⟨r, hr, m, hm, h1, h2⟩ | H
        · have := hno r hr m hm h2; omega
        · exact H.1
      exact ⟨x, mem_insert_self _ _, y, mem_insert_self _ _, hv, hxy⟩
    · rintro ⟨r, hr, m, hm, h1, h2⟩
      refine Or.inr ⟨?_, y, (h.mem y).2 (Or.inl (mem_insert_self _ _)), hxy⟩
      have hmy : m ≤ y := by
        rcases mem_insert.1 hm with rfl | hm
        · exact le_rfl
        · exact (hS m hm).le
      rcases mem_insert.1 hr with rfl | hr
      · exact h1
      · have := hgap r hr (by omega); omega

lemma av (h : Reach w R S) : Av w := by
  induction h with
  | nil => trivial
  | @app w R S x h _ _ hlt ih =>
    refine ⟨ih, fun H => ?_⟩
    obtain ⟨r, hr, m, hm, h1, h2⟩ := (h.mid_iff x).1 H
    have := hlt r hr; omega
  | @bump w B S x y h _ _ _ hxy hgap hS ih =>
    refine ⟨ih, fun H => ?_⟩
    obtain ⟨r, hr, m, hm, h1, h2⟩ := (h.mid_iff x).1 H
    have := hS m hm
    rcases mem_insert.1 hr with rfl | hr
    · omega
    · have := hgap r hr (by omega); omega

lemma valid (h : Reach w R S) : Valid R S := by
  induction h with
  | nil => intro v; simp [cl]
  | app _ hR _ _ ih => intro v; rw [cl_insert hR]; have := ih v; omega
  | @bump w B S x y h hy hB _ hxy _ hS ih =>
    intro v
    rw [cl_insert hB, cl_insert fun h => (hS y h).ne rfl]
    have h1 := ih v
    have h2 := ih y
    rw [cl_insert hy] at h1 h2
    split_ifs at h1 h2 ⊢ <;> try omega
    have h3 := cl_mono B (by omega : y ≤ v)
    have h4 := cl_congr (by omega : y ≤ v) fun s hs _ => hS s hs
    omega

lemma unique (h : Reach w R S) {R' S' : Finset ℕ} (h' : Reach w R' S') : R = R' ∧ S = S' := by
  have key : ∀ {R S : Finset ℕ}, Reach w R S → ∀ r, r ∈ R ↔ L w (r + 1) ≠ L w r := by
    intro R S h r
    rw [h.L_eq, h.L_eq]
    by_cases hr : r ∈ R
    · have e := insert_erase hr
      rw [← e, cl_insert (notMem_erase _ _), cl_insert (notMem_erase _ _)]
      have := cl_mono (R.erase r) (by omega : r ≤ r + 1)
      simp; omega
    · simp only [hr, false_iff, not_not]
      refine (cl_congr (Nat.le_succ r) fun s hs h1 => ?_).symm
      have : s ≠ r := by rintro rfl; exact hr hs
      omega
  have hR : R = R' := by ext r; rw [key h, key h']
  refine ⟨hR, ?_⟩
  subst hR
  ext s
  have h1 := h.mem s
  have h2 := h'.mem s
  have h3 := h.disj s
  have h4 := h'.disj s
  tauto

end Reach

lemma exists_reach : ∀ w : List ℕ, w.Nodup → Av w → ∃ R S, Reach w R S
  | [], _, _ => ⟨_, _, .nil⟩
  | x :: w, hn, ha => by
    rw [List.nodup_cons] at hn
    obtain ⟨R, S, h⟩ := exists_reach w hn.2 ha.1
    have hx := hn.1
    rw [h.mem, not_or] at hx
    by_cases hlt : ∀ r ∈ R, r < x
    · exact ⟨_, _, .app h hx.1 hx.2 hlt⟩
    · push Not at hlt
      have hne : ({r ∈ R | x < r} : Finset ℕ).Nonempty := by
        obtain ⟨r, hr, h1⟩ := hlt
        have : r ≠ x := by rintro rfl; exact hx.1 hr
        exact ⟨r, mem_filter.2 ⟨hr, by omega⟩⟩
      obtain ⟨hyR, hxy⟩ := mem_filter.1 (min'_mem _ hne)
      have hmin : ∀ r ∈ R, x < r → min' _ hne ≤ r := fun r hr h1 => min'_le _ _ (mem_filter.2 ⟨hr, h1⟩)
      generalize min' _ hne = y at hyR hxy hmin
      have e := insert_erase hyR
      refine ⟨_, _, .bump (B := R.erase y) (S := S) (by rwa [e]) (notMem_erase _ _)
        (fun h => hx.1 (mem_of_mem_erase h)) hx.2 hxy ?_ ?_⟩
      · intro r hr h1
        have hr' := mem_of_mem_erase hr
        have : r ≠ x := by rintro rfl; exact hx.1 hr'
        by_contra h2
        have := hmin r hr' (by omega)
        omega
      · intro s hs
        by_contra h1
        have : s ≠ y := by rintro rfl; exact h.disj _ hyR hs
        exact ha.2 ((h.mid_iff x).2 ⟨y, hyR, s, hs, hxy, by omega⟩)

/-! ### Counting the words with a given tableau -/

def Fib (R S : Finset ℕ) : Set (List ℕ) := {w | Reach w R S}


lemma Valid.card {R S : Finset ℕ} (h : Valid R S) : #S ≤ #R := by
  have h1 := h (S.sup id + 1)
  rw [cl_all fun s hs => Nat.lt_succ_of_le (le_sup (f := id) hs)] at h1
  exact h1.trans (cl_le _ _)

/-- Words whose last letter was appended to the first row. -/
def FibApp (R S : Finset ℕ) : Set (List ℕ) := {w | ∃ x w' R', w = x :: w' ∧ R = insert x R' ∧
  x ∉ R' ∧ x ∉ S ∧ (∀ r ∈ R', r < x) ∧ Reach w' R' S}

/-- Words whose last letter bumped an entry into the second row. -/
def FibBump (R S : Finset ℕ) : Set (List ℕ) := {w | ∃ x w' B S' y, w = x :: w' ∧ R = insert x B ∧
  S = insert y S' ∧ y ∉ B ∧ x ∉ B ∧ x ∉ S' ∧ x < y ∧ (∀ r ∈ B, r < y → r < x) ∧
  (∀ s ∈ S', s < y) ∧ Reach w' (insert y B) S'}

lemma fib_eq {R S : Finset ℕ} (h : 0 < #R + #S) : Fib R S = FibApp R S ∪ FibBump R S := by
  ext w
  constructor
  · intro hw
    cases hw with
    | nil => simp at h
    | app h1 h2 h3 h4 => exact Or.inl ⟨_, _, _, rfl, rfl, h2, h3, h4, h1⟩
    | bump h1 h2 h3 h4 h5 h6 h7 => exact Or.inr ⟨_, _, _, _, _, rfl, rfl, rfl, h2, h3, h4, h5, h6, h7, h1⟩
  · rintro (⟨x, w', R', rfl, rfl, h2, h3, h4, h1⟩ |
      ⟨x, w', B, S', y, rfl, rfl, rfl, h2, h3, h4, h5, h6, h7, h1⟩)
    · exact .app h1 h2 h3 h4
    · exact .bump h1 h2 h3 h4 h5 h6 h7

lemma fib_disj (R S : Finset ℕ) : Disjoint (FibApp R S) (FibBump R S) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, w, R', rfl, -, -, -, -, h1⟩ ⟨x', w', B, S', y, e, -, rfl, -, -, -, -, -, h7, h2⟩
  obtain ⟨rfl, rfl⟩ := List.cons.inj e
  have := (h1.unique h2).2
  have hy : y ∈ S' := this ▸ mem_insert_self _ _
  exact (h7 y hy).ne rfl

lemma insert_max_inj {A B : Finset ℕ} {x y : ℕ} (hA : ∀ r ∈ A, r < x) (hB : ∀ r ∈ B, r < y)
    (h : insert x A = insert y B) : x = y ∧ A = B := by
  have hxy : x = y := by
    have h1 : x ∈ insert y B := h ▸ mem_insert_self _ _
    have h2 : y ∈ insert x A := h ▸ mem_insert_self _ _
    rcases mem_insert.1 h1 with e | h1
    · exact e
    rcases mem_insert.1 h2 with e | h2
    · exact e.symm
    have := hA _ h2; have := hB _ h1; omega
  subst hxy
  refine ⟨rfl, ?_⟩
  rw [← erase_insert (fun h => (hA x h).ne rfl), h, erase_insert (fun h => (hB x h).ne rfl)]

lemma fibApp_empty {R S : Finset ℕ} (h : ¬ #S < #R) : FibApp R S = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨x, w, R', rfl, rfl, h2, -, -, h1⟩
  have := h1.valid.card
  rw [card_insert_of_notMem h2] at h
  omega

lemma fibApp_image {R S : Finset ℕ} (hd : ∀ x ∈ R, x ∉ S) (hv : Valid R S) (h : #S < #R) :
    ∃ x R', #R = #R' + 1 ∧ (∀ x ∈ R', x ∉ S) ∧ Valid R' S ∧ FibApp R S = (x :: ·) '' Fib R' S := by
  have hne : R.Nonempty := card_pos.1 (by omega)
  have hx := max'_mem R hne
  have hmax : ∀ r ∈ R, r ≤ R.max' hne := fun r hr => le_max' _ _ hr
  generalize R.max' hne = x at hx hmax
  have e := insert_erase hx
  have hn := notMem_erase x R
  have hlt : ∀ r ∈ R.erase x, r < x := fun r hr =>
    lt_of_le_of_ne (hmax r (mem_of_mem_erase hr)) (ne_of_mem_erase hr)
  have hc : #R = #(R.erase x) + 1 := by rw [← card_insert_of_notMem hn, e]
  refine ⟨x, R.erase x, hc, fun z hz => hd z (mem_of_mem_erase hz), ?_, ?_⟩
  · intro v
    have h1 := hv v
    rw [← e, cl_insert hn] at h1
    split_ifs at h1 with hxv
    · rw [cl_all fun r hr => (hlt r hr).trans hxv]
      have := cl_le S v; omega
    · exact h1
  · ext w
    constructor
    · rintro ⟨x', w', R', rfl, h1, h2, h3, h4, h5⟩
      obtain ⟨rfl, rfl⟩ := insert_max_inj hlt h4 (e.trans h1)
      exact ⟨w', h5, rfl⟩
    · rintro ⟨w', h5, rfl⟩
      exact ⟨x, w', _, rfl, e.symm, hn, hd x hx, hlt, h5⟩

lemma fibBump_empty (R : Finset ℕ) : FibBump R ∅ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨x, w, B, S', y, rfl, rfl, h, -⟩
  exact (insert_ne_empty _ _) h.symm

lemma fibBump_image {R S : Finset ℕ} (hd : ∀ x ∈ R, x ∉ S) (hv : Valid R S) (h : S.Nonempty) :
    ∃ x R' S', #R' = #R ∧ #S = #S' + 1 ∧ (∀ x ∈ R', x ∉ S') ∧ Valid R' S' ∧
      FibBump R S = (x :: ·) '' Fib R' S' := by
  have hy := max'_mem S h
  have hmax : ∀ s ∈ S, s ≤ S.max' h := fun r hr => le_max' _ _ hr
  generalize S.max' h = y at hy hmax
  have eS := insert_erase hy
  have hnS := notMem_erase y S
  have hltS : ∀ r ∈ S.erase y, r < y := fun r hr =>
    lt_of_le_of_ne (hmax r (mem_of_mem_erase hr)) (ne_of_mem_erase hr)
  have hyR : y ∉ R := fun h => hd y h hy
  have hne : ({r ∈ R | r < y} : Finset ℕ).Nonempty := by
    have h1 := hv (y + 1)
    rw [cl_all fun s hs => Nat.lt_succ_of_le (hmax s hs)] at h1
    obtain ⟨r, hr⟩ := card_pos.1 ((card_pos.2 h).trans_le h1)
    obtain ⟨h3, h2⟩ := mem_filter.1 hr
    have : r ≠ y := by rintro rfl; exact hyR h3
    exact ⟨r, mem_filter.2 ⟨h3, by omega⟩⟩
  obtain ⟨hx, hxy⟩ := mem_filter.1 (max'_mem _ hne)
  have hgap : ∀ r ∈ R, r < y → r ≤ max' _ hne := fun r hr h1 => le_max' _ _ (mem_filter.2 ⟨hr, h1⟩)
  generalize max' _ hne = x at hx hxy hgap
  have e := insert_erase hx
  have hn := notMem_erase x R
  have hyR' : y ∉ R.erase x := fun h => hyR (mem_of_mem_erase h)
  have hgap' : ∀ r ∈ R.erase x, r < y → r < x := fun r hr h1 =>
    lt_of_le_of_ne (hgap r (mem_of_mem_erase hr) h1) (ne_of_mem_erase hr)
  refine ⟨x, insert y (R.erase x), S.erase y, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hyR', ← card_insert_of_notMem hn, e]
  · rw [← card_insert_of_notMem hnS, eS]
  · intro z hz hz'
    rcases mem_insert.1 hz with rfl | hz
    · exact hnS hz'
    · exact hd z (mem_of_mem_erase hz) (mem_of_mem_erase hz')
  · intro v
    have h1 := hv v
    have h2 := hv (y + 1)
    rw [← e, ← eS, cl_insert hn, cl_insert hnS] at h1 h2
    rw [cl_insert hyR']
    have h3 : cl (R.erase x) x = cl (R.erase x) (y + 1) := cl_congr (by omega) fun r hr h => by
      have : r ≠ y := by rintro rfl; exact hyR' hr
      exact hgap' r hr (by omega)
    split_ifs at h1 h2 ⊢ <;> try omega
    have h4 := cl_mono (S.erase y) (by omega : v ≤ y + 1)
    have h5 := cl_mono (R.erase x) (by omega : x ≤ v)
    omega
  · ext w
    constructor
    · rintro ⟨x', w', B, S', y', rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      obtain ⟨rfl, rfl⟩ := insert_max_inj hltS h8 (eS.trans h2)
      have hxx : x = x' := by
        have a1 : x ∈ insert x' B := h1 ▸ hx
        have a2 : x' ∈ R := h1 ▸ mem_insert_self _ _
        have a3 := hgap x' a2 h6
        rcases mem_insert.1 a1 with a | a
        · exact a
        · have := h7 x a hxy; omega
      subst hxx
      have : B = R.erase x := by rw [h1, erase_insert h4]
      subst this
      exact ⟨w', h9, rfl⟩
    · rintro ⟨w', h9, rfl⟩
      exact ⟨x, w', _, _, y, rfl, e.symm, eS.symm, hyR', hn,
        fun h => hd x hx (mem_of_mem_erase h), hxy, hgap', hltS, h9⟩

/-- The number of words with a given tableau depends only on its shape. -/
theorem fib_card (n : ℕ) : ∀ R S : Finset ℕ, #R + #S = n → (∀ x ∈ R, x ∉ S) → Valid R S →
    (Fib R S).Finite ∧ (Fib R S).ncard = bal n (#R - #S) := by
  induction n with
  | zero =>
    intro R S h _ _
    obtain ⟨rfl, rfl⟩ : R = ∅ ∧ S = ∅ := by
      constructor <;> rw [← card_eq_zero] <;> omega
    have : Fib ∅ ∅ = {[]} := by
      ext w
      constructor
      · intro hw
        exact List.eq_nil_iff_forall_not_mem.2 fun x hx => by simpa using (Reach.mem hw x).1 hx
      · rintro rfl; exact .nil
    rw [this]; simp [bal, sufs]
  | succ n ih =>
    intro R S hc hd hv
    have hle := hv.card
    have hinj : ∀ x : ℕ, Function.Injective (x :: · : List ℕ → List ℕ) := fun x _ _ h => by simpa using h
    have h1 : (FibApp R S).Finite ∧
        (FibApp R S).ncard = if #R - #S = 0 then 0 else bal n (#R - #S - 1) := by
      by_cases h : #S < #R
      · obtain ⟨x, R', a1, a2, a3, a4⟩ := fibApp_image hd hv h
        obtain ⟨b1, b2⟩ := ih R' S (by omega) a2 a3
        rw [a4, Set.ncard_image_of_injective _ (hinj x), b2, ite_eq_right (by omega)]
        exact ⟨b1.image _, by congr 1; omega⟩
      · rw [fibApp_empty h]; simp; omega
    have h2 : (FibBump R S).Finite ∧ (FibBump R S).ncard = bal n (#R - #S + 1) := by
      rcases S.eq_empty_or_nonempty with rfl | h
      · rw [fibBump_empty, bal_eq_zero _ _ (by simp at hc ⊢; omega)]; simp
      · obtain ⟨x, R', S', a1, a2, a3, a4, a5⟩ := fibBump_image hd hv h
        obtain ⟨b1, b2⟩ := ih R' S' (by omega) a3 a4
        rw [a5, Set.ncard_image_of_injective _ (hinj x), b2]
        exact ⟨b1.image _, by congr 1; omega⟩
    rw [fib_eq (by omega), Set.ncard_union_eq (fib_disj R S) h1.1 h2.1, h1.2, h2.2, bal_succ, hop]
    exact ⟨h1.1.union h2.1, by ring⟩

/-- Second rows of standard two-row tableaux on `0, …, n - 1` with row difference `h`. -/
noncomputable def Tab (n h : ℕ) : Finset (Finset ℕ) :=
  open Classical in {S ∈ (range n).powerset | Valid (range n \ S) S ∧ h + 2 * #S = n}

lemma mem_Tab {n h : ℕ} {S : Finset ℕ} :
    S ∈ Tab n h ↔ S ⊆ range n ∧ Valid (range n \ S) S ∧ h + 2 * #S = n := by
  simp [Tab]

lemma tab_card (n : ℕ) : ∀ h, #(Tab n h) = bal n h := by
  induction n with
  | zero =>
    intro h
    have hz : Valid ∅ ∅ := fun v => le_rfl
    by_cases hh : h = 0
    · have : Tab 0 h = {∅} := by
        ext S; rw [mem_Tab, mem_singleton]
        constructor
        · rintro ⟨h1, -⟩; simpa using h1
        · rintro rfl; simpa [hh] using hz
      rw [this]; simp [bal, sufs, hh]
    · have : Tab 0 h = ∅ := by
        ext S; rw [mem_Tab]; simp; intro h1 _; simp [h1, hh]
      rw [this]; simp [bal, sufs, hh]
  | succ n ih =>
    intro h
    have hnot : ∀ S ⊆ range n, n ∉ S := fun S hS h => by simpa using hS h
    have key : Tab (n + 1) h = (Tab n (h + 1)).image (insert n) ∪
        if h = 0 then ∅ else Tab n (h - 1) := by
      ext S
      rw [mem_union, mem_image]
      by_cases hn : n ∈ S
      · have r1 : S ∉ if h = 0 then ∅ else Tab n (h - 1) := by
          split_ifs
          · simp
          · intro h1; exact hnot S (mem_Tab.1 h1).1 hn
        have e := insert_erase hn
        have hn' := notMem_erase n S
        have hsd : range (n + 1) \ S = range n \ S.erase n := by
          ext z; simp only [mem_sdiff, mem_range, mem_erase]
          by_cases hz : z = n
          · subst hz; simp [hn]
          · simp only [hz, ne_eq, not_false_eq_true, true_and, and_congr_left_iff]; omega
        have hc : #S = #(S.erase n) + 1 := by rw [← card_insert_of_notMem hn', e]
        simp only [r1, or_false, mem_Tab]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨S.erase n, ⟨?_, ?_, by omega⟩, e⟩
          · intro z hz
            have := mem_range.1 (h1 (mem_of_mem_erase hz)); have := ne_of_mem_erase hz
            exact mem_range.2 (by omega)
          · rw [← hsd]; intro v
            refine le_trans ?_ (h2 v)
            conv_rhs => rw [← e, cl_insert hn']
            omega
        · rintro ⟨S', ⟨h1, h2, h3⟩, rfl⟩
          have h4 := hnot S' h1
          rw [erase_insert h4] at hsd
          refine ⟨?_, ?_, by rw [card_insert_of_notMem h4]; omega⟩
          · intro z hz
            rcases mem_insert.1 hz with rfl | hz
            · simp
            · have := mem_range.1 (h1 hz); exact mem_range.2 (by omega)
          · rw [hsd]; intro v
            rw [cl_insert h4]
            split_ifs with hv
            · rw [cl_all (R := range n \ S') fun r hr => by
                have := mem_range.1 (mem_sdiff.1 hr).1; omega, card_sdiff_of_subset h1, card_range]
              have := cl_le S' v; omega
            · exact h2 v
      · have l1 : ¬ ∃ a ∈ Tab n (h + 1), insert n a = S := by
          rintro ⟨a, _, rfl⟩; exact hn (mem_insert_self _ _)
        simp only [l1, false_or]
        have hsub : S ⊆ range (n + 1) ↔ S ⊆ range n := by
          constructor
          · intro h1 z hz
            have := mem_range.1 (h1 hz)
            have : z ≠ n := by rintro rfl; exact hn hz
            exact mem_range.2 (by omega)
          · intro h1; exact h1.trans (range_subset_range.2 (by omega))
        have hsd : range (n + 1) \ S = insert n (range n \ S) := by
          rw [range_add_one, insert_sdiff_of_notMem _ hn]
        have hnn : n ∉ range n \ S := by simp
        rw [mem_Tab, hsub, hsd]
        constructor
        · rintro ⟨h1, h2, h3⟩
          have h4 : Valid (range n \ S) S := by
            intro v
            rcases le_or_gt v n with hv | hv
            · have := h2 v; rw [cl_insert hnn, ite_eq_right (by omega)] at this; exact this
            · have := h2 n; rw [cl_insert hnn, ite_eq_right (by omega)] at this
              rw [← cl_congr hv.le fun r hr _ => mem_range.1 (h1 hr)]
              exact this.trans (cl_mono _ hv.le)
          have h5 := h4.card
          rw [card_sdiff_of_subset h1, card_range] at h5
          have h6 := card_le_card h1
          rw [card_range] at h6
          rw [ite_eq_right (by omega), mem_Tab]
          exact ⟨h1, h4, by omega⟩
        · intro h1
          split_ifs at h1 with h0
          · simp at h1
          · obtain ⟨h1, h2, h3⟩ := mem_Tab.1 h1
            exact ⟨h1, fun v => (h2 v).trans (by rw [cl_insert hnn]; omega), by omega⟩
    rw [key, card_union_of_disjoint, card_image_of_injOn, ih, bal_succ, hop]
    · split_ifs
      · simp
      · rw [ih]
    · intro A hA B hB hAB
      have a := hnot A (mem_Tab.1 hA).1
      have b := hnot B (mem_Tab.1 hB).1
      have hAB : insert n A = insert n B := hAB
      rw [← erase_insert a, hAB, erase_insert b]
    · rw [disjoint_left]
      intro S hS
      obtain ⟨A, _, rfl⟩ := mem_image.1 hS
      split_ifs
      · simp
      · intro h1; exact hnot _ (mem_Tab.1 h1).1 (mem_insert_self _ _)

/-! ### From permutations to words -/

/-- The values of `f`, last one first. -/
def word {n : ℕ} (f : Fin n → ℕ) : List ℕ := (List.ofFn f).reverse

lemma word_succ {n : ℕ} (f : Fin (n + 1) → ℕ) :
    word f = f (Fin.last n) :: word fun i => f i.castSucc := by
  rw [word, List.ofFn_succ', List.concat_eq_append, List.reverse_append]; rfl

lemma mem_word {n : ℕ} (f : Fin n → ℕ) (x : ℕ) : x ∈ word f ↔ ∃ i, f i = x := by
  simp [word, List.mem_ofFn]

lemma mid_word {n : ℕ} : ∀ (f : Fin n → ℕ) (v : ℕ),
    Mid (word f) v ↔ ∃ i j, i < j ∧ v < f j ∧ f j < f i := by
  induction n with
  | zero => intro f v; simp [word, Mid]
  | succ n ih =>
    intro f v
    rw [word_succ, Mid, ih]
    constructor
    · rintro (⟨i, j, h1, h2⟩ | ⟨h1, z, hz, h2⟩)
      · exact ⟨i.castSucc, j.castSucc, h1, h2⟩
      · obtain ⟨i, rfl⟩ := (mem_word _ _).1 hz
        exact ⟨i.castSucc, Fin.last n, Fin.castSucc_lt_last i, h1, h2⟩
    · rintro ⟨i, j, h1, h2, h3⟩
      have hi : i ≠ Fin.last n := (h1.trans_le (Fin.le_last j)).ne
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      by_cases hj : j = Fin.last n
      · subst hj; exact Or.inr ⟨h2, _, (mem_word _ _).2 ⟨i, rfl⟩, h3⟩
      · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
        exact Or.inl ⟨i, j, h1, h2, h3⟩

lemma av_word {n : ℕ} : ∀ f : Fin n → ℕ,
    Av (word f) ↔ ¬ ∃ i j k, i < j ∧ j < k ∧ f j < f i ∧ f k < f j := by
  induction n with
  | zero => intro f; simp [word, Av]
  | succ n ih =>
    intro f
    rw [word_succ, Av, ih, mid_word, ← not_or, not_iff_not]
    constructor
    · rintro (⟨i, j, k, h1, h2, h3⟩ | ⟨i, j, h1, h2, h3⟩)
      · exact ⟨i.castSucc, j.castSucc, k.castSucc, h1, h2, h3⟩
      · exact ⟨i.castSucc, j.castSucc, Fin.last n, h1, Fin.castSucc_lt_last j, h3, h2⟩
    · rintro ⟨i, j, k, h1, h2, h3, h4⟩
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (h2.trans_le (Fin.le_last k)).ne
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (h1.trans_le (Fin.le_last _)).ne
      by_cases hk : k = Fin.last n
      · subst hk; exact Or.inr ⟨i, j, h1, h4, h3⟩
      · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hk
        exact Or.inl ⟨i, j, k, h1, h2, h3, h4⟩

lemma L_word {n : ℕ} : ∀ (f : Fin n → ℕ) (v : ℕ),
    (∀ s : Finset (Fin n), StrictMonoOn f s → (∀ i ∈ s, f i < v) → #s ≤ L (word f) v) ∧
    ∃ s : Finset (Fin n), StrictMonoOn f s ∧ (∀ i ∈ s, f i < v) ∧ #s = L (word f) v := by
  induction n with
  | zero =>
    intro f v
    exact ⟨fun s _ _ => by simp [eq_empty_of_isEmpty s], ∅, by simp [StrictMonoOn], by simp, by simp [word, L]⟩
  | succ n ih =>
    intro f v
    rw [word_succ, L]
    set g : Fin n → ℕ := fun i => f i.castSucc with hg
    have hsum : ∀ s : Finset (Fin (n + 1)), #s = #{i : Fin n | i.castSucc ∈ s} +
        if Fin.last n ∈ s then 1 else 0 := by
      intro s
      rw [card_filter, ← Fin.sum_univ_castSucc (fun i => if i ∈ s then 1 else 0)]; simp
    constructor
    · intro s hs hv
      have hs' : StrictMonoOn g ({i : Fin n | i.castSucc ∈ s} : Finset (Fin n)) := by
        intro a ha b hb hab
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
        exact hs ha hb hab
      rw [hsum]
      split_ifs with h1 h2 h2
      · have := (ih g (f (Fin.last n))).1 _ hs' (by
          intro i hi
          exact hs (mem_filter.1 hi).2 h1 (Fin.castSucc_lt_last i))
        omega
      · exact absurd (hv _ h1) h2
      · have := (ih g v).1 _ hs' (fun i hi => hv _ (mem_filter.1 hi).2)
        omega
      · exact (ih g v).1 _ hs' (fun i hi => hv _ (mem_filter.1 hi).2)
    · have lift : ∀ u, ∃ s : Finset (Fin (n + 1)), StrictMonoOn f s ∧ (∀ i ∈ s, f i < u) ∧
          #s = L (word g) u ∧ Fin.last n ∉ s := by
        intro u
        obtain ⟨s, h1, h2, h3⟩ := (ih g u).2
        refine ⟨s.map Fin.castSuccEmb, ?_, ?_, by rw [card_map, h3], ?_⟩
        · intro a ha b hb hab
          simp only [coe_map, Set.mem_image] at ha hb
          obtain ⟨a, ha, rfl⟩ := ha
          obtain ⟨b, hb, rfl⟩ := hb
          exact h1 ha hb hab
        · intro i hi
          obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
          exact h2 j hj
        · intro h
          obtain ⟨i, _, hi⟩ := mem_map.1 h
          exact (Fin.castSucc_lt_last i).ne hi
      by_cases hc : f (Fin.last n) < v ∧ L (word g) v < L (word g) (f (Fin.last n)) + 1
      · obtain ⟨s, h1, h2, h3, h4⟩ := lift (f (Fin.last n))
        refine ⟨insert (Fin.last n) s, ?_, ?_, ?_⟩
        · intro a ha b hb hab
          rcases mem_insert.1 ha with rfl | ha
          · exact absurd hab (Fin.le_last b).not_gt
          · rcases mem_insert.1 hb with rfl | hb
            · exact h2 a ha
            · exact h1 ha hb hab
        · intro i hi
          rcases mem_insert.1 hi with rfl | hi
          · exact hc.1
          · exact (h2 i hi).trans hc.1
        · rw [card_insert_of_notMem h4, h3, ite_eq_left hc.1, max_eq_right (by omega)]
      · obtain ⟨s, h1, h2, h3, -⟩ := lift v
        refine ⟨s, h1, h2, ?_⟩
        rw [h3]
        split_ifs with h
        · rw [max_eq_left (by by_contra; exact hc ⟨h, by omega⟩)]
        · rfl

/-- `π` has no decreasing subsequence of length three. -/
def Avoids321 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k, i < j ∧ j < k ∧ π j < π i ∧ π k < π j

open Classical in
/-- Length of the longest increasing subsequence of `π`. -/
noncomputable def lis {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ({s : Finset (Fin n) | StrictMonoOn π s} : Finset (Finset (Fin n))).sup card

/-- One-line notation of `π`, read backwards. -/
def pword {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ := word fun i => (π i : ℕ)

lemma av_pword {n : ℕ} (π : Equiv.Perm (Fin n)) : Av (pword π) ↔ Avoids321 π := av_word _

lemma lis_eq {n : ℕ} (π : Equiv.Perm (Fin n)) : lis π = L (pword π) n := by
  obtain ⟨h1, s, h2, h3, h4⟩ := L_word (fun i => (π i : ℕ)) n
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun s hs => h1 s ?_ fun i _ => (π i).2
    exact fun a ha b hb hab => (mem_filter.1 hs).2 ha hb hab
  · rw [pword, ← h4]
    exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, fun a ha b hb hab => h2 ha hb hab⟩)

lemma pword_nodup {n : ℕ} (π : Equiv.Perm (Fin n)) : (pword π).Nodup := by
  rw [pword, word, List.nodup_reverse, List.nodup_ofFn]
  exact Fin.val_injective.comp π.injective

lemma mem_pword {n : ℕ} (π : Equiv.Perm (Fin n)) (x : ℕ) : x ∈ pword π ↔ x < n := by
  rw [pword, mem_word]
  exact ⟨by rintro ⟨i, rfl⟩; exact (π i).2, fun h => ⟨π.symm ⟨x, h⟩, by simp⟩⟩

lemma pword_injective (n : ℕ) : Function.Injective (pword (n := n)) := by
  intro π ρ h
  have := List.ofFn_injective (List.reverse_injective h)
  ext i
  exact congrFun this i

lemma pword_surjective {n : ℕ} {w : List ℕ} (h : w.Nodup) (hm : ∀ x, x ∈ w ↔ x < n) :
    ∃ π : Equiv.Perm (Fin n), pword π = w := by
  have hl : w.length = n := by
    rw [← List.toFinset_card_of_nodup h, ← card_range n]
    congr 1; ext x; simp [hm]
  subst hl
  have hb : ∀ i : Fin w.length, w.reverse[i]'(by simp) < w.length := fun i =>
    (hm _).1 (List.mem_reverse.1 (List.getElem_mem _))
  let f : Fin w.length → Fin w.length := fun i => ⟨w.reverse[i]'(by simp), hb i⟩
  have hf : Function.Injective f := by
    intro i j hij
    have := congrArg Fin.val hij
    exact Fin.ext ((List.nodup_reverse.2 h).getElem_inj_iff.1 this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_⟩
  rw [pword, word, ← List.reverse_inj, List.reverse_reverse]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [f]

/-! ### A132889 -/

open Classical in
lemma perm_count (n h : ℕ) {S : Finset ℕ} (hS : S ∈ Tab n h) :
    #{π : Equiv.Perm (Fin n) | Reach (pword π) (range n \ S) S} = bal n h := by
  obtain ⟨h1, h2, h3⟩ := mem_Tab.1 hS
  have hc := card_sdiff_of_subset h1
  rw [card_range] at hc
  have key := (fib_card n (range n \ S) S (by omega) (fun x hx => (mem_sdiff.1 hx).2) h2).2
  rw [show #(range n \ S) - #S = h by omega] at key
  rw [← key, ← card_image_of_injective _ (pword_injective n), ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp only [coe_image, coe_filter, mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq, Fib]
  constructor
  · rintro ⟨π, hπ, rfl⟩; exact hπ
  · intro hw
    obtain ⟨π, rfl⟩ := pword_surjective hw.nodup fun x => by
      rw [hw.mem, mem_sdiff, mem_range]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact mem_range.1 (h1 h)
      · tauto
    exact ⟨π, hw, rfl⟩

open Classical in
/-- Longest increasing subsequences of 321-avoiding permutations, summed by tableau shape. -/
theorem sum_lis (n : ℕ) : ∑ π : Equiv.Perm (Fin n) with Avoids321 π, lis π =
    ∑ h ∈ range (n + 1), bal n h ^ 2 * ((n + h) / 2) := by
  have e1 : ({π : Equiv.Perm (Fin n) | Avoids321 π} : Finset _) = (range (n + 1)).biUnion fun h =>
      (Tab n h).biUnion fun S => {π | Reach (pword π) (range n \ S) S} := by
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · intro hπ
      obtain ⟨R, S, h⟩ := exists_reach _ (pword_nodup π) ((av_pword π).2 hπ)
      have hR : range n \ S = R := by
        ext x
        have a := h.mem x
        have b := h.disj x
        rw [mem_pword] at a
        rw [mem_sdiff, mem_range]
        tauto
      have hS : S ⊆ range n := fun x hx => mem_range.2 ((mem_pword π x).1 ((h.mem x).2 (Or.inr hx)))
      have hv := h.valid
      have hc := card_sdiff_of_subset hS
      have hv' := hv.card
      have hle := card_le_card hS
      rw [card_range] at hc hle
      rw [hR] at hc
      exact ⟨n - 2 * #S, mem_range.2 (by omega), S, mem_Tab.2 ⟨hS, hR ▸ hv, by omega⟩, hR ▸ h⟩
    · rintro ⟨_, _, _, _, h⟩
      exact (av_pword π).1 h.av
  have d1 : ∀ {S T : Finset ℕ}, S ≠ T → Disjoint
      ({π | Reach (pword π) (range n \ S) S} : Finset (Equiv.Perm (Fin n)))
      ({π | Reach (pword π) (range n \ T) T} : Finset (Equiv.Perm (Fin n))) := by
    intro S T hST
    rw [disjoint_left]
    intro π h1 h2
    exact hST ((mem_filter.1 h1).2.unique (mem_filter.1 h2).2).2
  rw [e1, sum_biUnion]
  · refine sum_congr rfl fun h _ => ?_
    rw [sum_biUnion fun S _ T _ hST => d1 hST]
    have : ∀ S ∈ Tab n h, ∑ π : Equiv.Perm (Fin n) with Reach (pword π) (range n \ S) S, lis π =
        bal n h * ((n + h) / 2) := by
      intro S hS
      rw [← perm_count n h hS, card_eq_sum_ones, sum_mul]
      refine sum_congr rfl fun π hπ => ?_
      obtain ⟨h1, _, h3⟩ := mem_Tab.1 hS
      have hc := card_sdiff_of_subset h1
      rw [card_range] at hc
      rw [lis_eq, (mem_filter.1 hπ).2.L_eq, cl_all fun r hr => mem_range.1 (mem_sdiff.1 hr).1]
      omega
    rw [sum_congr rfl this, sum_const, tab_card, smul_eq_mul]
    ring
  · intro a _ b _ hab
    rw [Function.onFun, disjoint_left]
    intro π h1 h2
    obtain ⟨S, hS, h1⟩ := mem_biUnion.1 h1
    obtain ⟨T, hT, h2⟩ := mem_biUnion.1 h2
    have : S = T := by
      by_contra h
      exact disjoint_left.1 (d1 h) h1 h2
    subst this
    have := (mem_Tab.1 hS).2.2; have := (mem_Tab.1 hT).2.2
    omega

open Classical in
/-- Scambler's comment in A132889. -/
theorem A132889_midpoint (n : ℕ) :
    ∑ π : Equiv.Perm (Fin n) with Avoids321 π, lis π =
      ∑ p : DyckPath (n + 1), shortAscentsFrom (n + 1) p.1.toList := by
  rw [shortAscents_right, sum_down_right, sum_lis]

open Classical in
/-- Deutsch's formula for A132889. -/
theorem A132889_formula (n : ℕ) : (n + 1) ^ 2 * ∑ π : Equiv.Perm (Fin n) with Avoids321 π, lis π =
    ∑ k ∈ Icc ((n + 1) / 2) n, k * (2 * k + 1 - n) ^ 2 * (n + 1).choose (n - k) ^ 2 := by
  rw [sum_lis, closed_form]

/-! ### Checks against the OEIS data -/

example : (List.range 8).map (fun n => ∑ h ∈ range (n + 1), bal n h ^ 2 * ((n + h) / 2)) =
    [0, 1, 3, 11, 39, 144, 530, 1987] := by decide +kernel

#print axioms A112412_midpoint
#print axioms equidistributed
#print axioms A132889_midpoint
#print axioms A132889_formula

end DyckMidpoint
