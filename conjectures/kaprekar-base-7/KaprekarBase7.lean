-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# OEIS A008722 counts the base-7 Kaprekar fixed points (Joseph Myers, 2009)

`kap` is the base-7 Kaprekar map A165071. The main theorem `KaprekarBase7.main` says that for every
`n`, the number of `(n+11)`-digit fixed points of `kap` is the coefficient of `x^n` in
`1/((1-x^2)^2*(1-x^9))`, which is the definition of A008722.

`Nat.digits 7 x` lists digits from the least significant one, so the list sorted in ascending order
is the number whose digits, read normally, descend.
-/

open Finset

namespace KaprekarBase7

/-- The base-7 Kaprekar map A165071: digits in descending order minus digits in ascending order. -/
def kap (x : ℕ) : ℕ :=
  Nat.ofDigits 7 ((Nat.digits 7 x).mergeSort (fun a b => decide (a ≤ b)))
    - Nat.ofDigits 7 ((Nat.digits 7 x).mergeSort (fun a b => decide (b ≤ a)))

/-- Number of digits below `c` when digit `i` occurs `k i` times. -/
def B (k : ℕ → ℕ) (c : ℕ) : ℕ := ∑ i ∈ range c, k i

/-- Digit at position `i` of the ascending arrangement. -/
def f (k : ℕ → ℕ) (i : ℕ) : ℕ := ∑ c ∈ range 6, if B k (c + 1) ≤ i then 1 else 0

/-- Number of digit pairs (outermost first) whose difference is at least `v`. -/
def M (k : ℕ → ℕ) (v : ℕ) : ℕ :=
  (range 7).sup fun a => if v ≤ a then min (B k 7 - B k a) (B k (a - v + 1)) else 0

/-- Difference of the `j`-th outermost digit pair. -/
def e (k : ℕ → ℕ) (j : ℕ) : ℕ := f k (B k 7 - 1 - j) - f k j

/-- Digit at position `i` of the descending arrangement minus the ascending one. -/
def Y (k : ℕ → ℕ) (i : ℕ) : ℕ :=
  f k i + (if i < B k 7 - M k 1 then 7 else 0) - (if 0 < i ∧ i ≤ B k 7 - M k 1 then 1 else 0)
    - f k (B k 7 - 1 - i)

lemma B_mono (k : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : B k a ≤ B k b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma f_mono (k : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : f k i ≤ f k j := by
  refine Finset.sum_le_sum fun c _ => ?_
  split_ifs <;> omega

lemma f_le (k : ℕ → ℕ) (i : ℕ) : f k i ≤ 6 := by
  calc f k i ≤ ∑ c ∈ range 6, 1 := Finset.sum_le_sum fun c _ => by split_ifs <;> omega
    _ = 6 := by simp

lemma le_f (k : ℕ → ℕ) {a i : ℕ} (ha : a ≤ 7) (hi : i < B k 7) : a ≤ f k i ↔ B k a ≤ i := by
  have h0 : B k 0 = 0 := by simp [B]
  have h1 := B_mono k (show 1 ≤ 2 by omega)
  have h2 := B_mono k (show 2 ≤ 3 by omega)
  have h3 := B_mono k (show 3 ≤ 4 by omega)
  have h4 := B_mono k (show 4 ≤ 5 by omega)
  have h5 := B_mono k (show 5 ≤ 6 by omega)
  have h6 := B_mono k (show 6 ≤ 7 by omega)
  simp only [f, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  interval_cases a <;> split_ifs <;> omega

lemma lt_M (k : ℕ → ℕ) (v j : ℕ) :
    j < M k v ↔ ∃ a < 7, v ≤ a ∧ j < B k 7 - B k a ∧ j < B k (a - v + 1) := by
  simp only [M, Finset.lt_sup_iff, Finset.mem_range]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  split_ifs with h <;> simp [h]

lemma le_e (k : ℕ → ℕ) {v j : ℕ} (hv : 1 ≤ v) (hj : j < B k 7) : v ≤ e k j ↔ j < M k v := by
  have hn : B k 7 - 1 - j < B k 7 := by omega
  rw [lt_M, e]
  constructor
  · intro h
    have h6 := f_le k (B k 7 - 1 - j)
    refine ⟨f k (B k 7 - 1 - j), by omega, by omega, ?_, ?_⟩
    · have := (le_f k (by omega) hn).1 le_rfl
      omega
    · by_contra hc
      have := (le_f k (a := f k (B k 7 - 1 - j) - v + 1) (by omega) hj).2 (by omega)
      omega
  · rintro ⟨a, ha, hva, h1, h2⟩
    have := (le_f k (a := a) (by omega) hn).2 (by omega)
    have h3 : ¬ (a - v + 1 ≤ f k j) := by
      rw [le_f k (by omega) hj]; omega
    omega

lemma M_le (k : ℕ → ℕ) (v : ℕ) : M k v ≤ B k 7 := by
  by_contra h
  obtain ⟨a, _, _, h1, _⟩ := (lt_M k v (B k 7)).1 (by omega)
  omega

lemma M_anti (k : ℕ → ℕ) {v w : ℕ} (hv : 1 ≤ v) (h : v ≤ w) : M k w ≤ M k v := by
  by_contra hc
  have hlt : M k v < M k w := by omega
  have hj : M k v < B k 7 := lt_of_lt_of_le hlt (M_le k w)
  have h1 := (le_e k (by omega) hj).2 hlt
  have h2 := (le_e k hv hj).1 (by omega)
  omega

lemma two_M (k : ℕ → ℕ) : 2 * M k 1 ≤ B k 7 := by
  by_contra hc
  have hp := M_le k 1
  have h1 := (le_e k le_rfl (j := M k 1 - 1) (by omega)).2 (by omega)
  have h2 := f_mono k (show B k 7 - 1 - (M k 1 - 1) ≤ M k 1 - 1 by omega)
  unfold e at h1
  omega

lemma Y_low (k : ℕ → ℕ) {j : ℕ} (h : j < M k 1) :
    Y k j = 7 - (if j = 0 then 0 else 1) - e k j ∧ 1 ≤ e k j ∧ e k j ≤ 6 := by
  have h2 := two_M k
  have h1 := (le_e k le_rfl (j := j) (by omega)).2 h
  have h6 := f_le k (B k 7 - 1 - j)
  unfold Y
  unfold e at *
  split_ifs <;> omega

lemma Y_high (k : ℕ → ℕ) {j : ℕ} (h : j < M k 1) :
    Y k (B k 7 - 1 - j) = e k j - (if j = M k 1 - 1 then 1 else 0) := by
  have h2 := two_M k
  have h1 := (le_e k le_rfl (j := j) (by omega)).2 h
  have hr : B k 7 - 1 - (B k 7 - 1 - j) = j := by omega
  unfold Y
  unfold e at *
  rw [hr]
  split_ifs <;> omega

lemma f_mid (k : ℕ → ℕ) {i : ℕ} (h : M k 1 ≤ i) (h' : i < B k 7 - M k 1) :
    f k (B k 7 - 1 - i) = f k i := by
  have h1 := (le_e k le_rfl (j := i) (by omega)).not.2 (by omega)
  have h3 := (le_e k le_rfl (j := B k 7 - 1 - i) (by omega)).not.2 (by omega)
  have hr : B k 7 - 1 - (B k 7 - 1 - i) = i := by omega
  unfold e at *
  rw [hr] at h3
  omega

lemma Y_mid (k : ℕ → ℕ) {i : ℕ} (h0 : 0 < M k 1) (h : M k 1 ≤ i) (h' : i < B k 7 - M k 1) :
    Y k i = 6 := by
  have := f_mid k h h'
  unfold Y
  split_ifs <;> omega

lemma Y_lt (k : ℕ → ℕ) {i : ℕ} (h0 : 0 < M k 1) (hi : i < B k 7) : Y k i < 7 := by
  rcases lt_or_ge i (M k 1) with h | h
  · have := Y_low k h
    split_ifs at this <;> omega
  rcases lt_or_ge i (B k 7 - M k 1) with h' | h'
  · have := Y_mid k h0 h h'
    omega
  · have := Y_high k (j := B k 7 - 1 - i) (by omega)
    have h6 := Y_low k (j := B k 7 - 1 - i) (by omega)
    rw [show B k 7 - 1 - (B k 7 - 1 - i) = i by omega] at this
    omega

lemma ofDigits_range (g : ℕ → ℕ) (n : ℕ) :
    Nat.ofDigits 7 ((List.range n).map g) = ∑ i ∈ range n, g i * 7 ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, Finset.sum_range_succ]
    simp [mul_comm]

lemma subtraction (k : ℕ → ℕ) (h0 : 0 < M k 1) :
    ∑ i ∈ range (B k 7), Y k i * 7 ^ i + ∑ i ∈ range (B k 7), f k (B k 7 - 1 - i) * 7 ^ i
      = ∑ i ∈ range (B k 7), f k i * 7 ^ i := by
  have h2 := two_M k
  have key : ∀ m ≤ B k 7, ∑ i ∈ range m, Y k i * 7 ^ i
      + ∑ i ∈ range m, f k (B k 7 - 1 - i) * 7 ^ i
      = ∑ i ∈ range m, f k i * 7 ^ i + (if 0 < m ∧ m ≤ B k 7 - M k 1 then 1 else 0) * 7 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have ih := ih (by omega)
      have hs : Y k m + f k (B k 7 - 1 - m) + (if 0 < m ∧ m ≤ B k 7 - M k 1 then 1 else 0)
          = f k m + 7 * (if 0 < m + 1 ∧ m + 1 ≤ B k 7 - M k 1 then 1 else 0) := by
        rcases lt_or_ge m (M k 1) with h | h
        · have h1 := Y_low k h
          unfold e at h1
          split_ifs at * <;> omega
        rcases lt_or_ge m (B k 7 - M k 1) with h' | h'
        · have h1 := Y_mid k h0 h h'
          have h3 := f_mid k h h'
          split_ifs at * <;> omega
        · have h1 := Y_high k (j := B k 7 - 1 - m) (by omega)
          have h3 := Y_low k (j := B k 7 - 1 - m) (by omega)
          unfold e at h1 h3
          rw [show B k 7 - 1 - (B k 7 - 1 - m) = m by omega] at h1 h3
          split_ifs at * <;> omega
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
      linear_combination ih + 7 ^ m * hs
  have := key _ le_rfl
  rw [ite_eq_right (by omega)] at this
  omega

lemma count_range (g : ℕ → ℕ) (n v : ℕ) :
    ((List.range n).map g).count v = ∑ i ∈ range n, if g i = v then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, Finset.sum_range_succ]
    simp [List.count_singleton]

lemma sum_lt (p m : ℕ) (h : m ≤ p) : (∑ j ∈ range p, if j < m then 1 else 0) = m := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [show (range p).filter (fun j => j < m) = range m by ext; simp; omega, Finset.card_range]

lemma sum_eq (p a c : ℕ) (h : a < p) : (∑ j ∈ range p, if j = a then c else 0) = c := by
  rw [Finset.sum_ite_eq' (range p) a (fun _ => c), ite_eq_left (Finset.mem_range.2 h)]

/-- `[e j = v]` summed over pairs. -/
lemma sum_e (k : ℕ → ℕ) {v : ℕ} (hv : 1 ≤ v) :
    (∑ j ∈ range (M k 1), if e k j = v then 1 else 0) + M k (v + 1) = M k v := by
  have hp := two_M k
  have h1 := sum_lt (M k 1) (M k v) (M_anti k le_rfl hv)
  have h2 := sum_lt (M k 1) (M k (v + 1)) (M_anti k le_rfl (by omega))
  conv_rhs => rw [← h1]
  conv_lhs => rw [← h2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  have a1 := le_e k hv (j := j) (by omega)
  have a2 := le_e k (v := v + 1) (by omega) (j := j) (by omega)
  split_ifs <;> omega

lemma split3 (g : ℕ → ℕ) {n p : ℕ} (h : 2 * p ≤ n) :
    ∑ i ∈ range n, g i = ∑ j ∈ range p, g j + ∑ i ∈ range (n - 2 * p), g (p + i)
      + ∑ j ∈ range p, g (n - 1 - j) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = p + q + p := ⟨n - 2 * p, by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_add, show p + q + p - 2 * p = q by omega]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [show p + q + (p - 1 - j) = p + q + p - 1 - j by omega]

/-- Digit counts of the difference, in terms of the pair counts `M`. -/
lemma count_Y (k : ℕ → ℕ) (h0 : 0 < M k 1) (v : ℕ) (hv : v < 7) :
    (∑ i ∈ range (B k 7), if Y k i = v then 1 else 0)
        + (if e k 0 = 6 - v then 1 else 0) + (if e k (M k 1 - 1) = v then 1 else 0)
      = (∑ j ∈ range (M k 1), if e k j = 6 - v then 1 else 0)
        + (∑ j ∈ range (M k 1), if e k j = v then 1 else 0)
        + (if e k 0 = 7 - v then 1 else 0) + (if e k (M k 1 - 1) = v + 1 then 1 else 0)
        + (if v = 6 then B k 7 - 2 * M k 1 else 0) := by
  have h2 := two_M k
  have hs : ∑ i ∈ range (B k 7), (if Y k i = v then 1 else 0)
      = (∑ j ∈ range (M k 1), if Y k j = v then 1 else 0)
        + (if v = 6 then B k 7 - 2 * M k 1 else 0)
        + ∑ j ∈ range (M k 1), if Y k (B k 7 - 1 - j) = v then 1 else 0 := by
    rw [split3 _ h2]
    congr 2
    rw [Finset.sum_congr rfl (g := fun _ => if v = 6 then 1 else 0)]
    · split_ifs <;> simp
    · intro i hi
      have hi := Finset.mem_range.1 hi
      rw [Y_mid k h0 (by omega) (by omega)]
      split_ifs <;> omega
  have hl : (∑ j ∈ range (M k 1), if Y k j = v then 1 else 0) + (if e k 0 = 6 - v then 1 else 0)
      = (∑ j ∈ range (M k 1), if e k j = 6 - v then 1 else 0)
        + (if e k 0 = 7 - v then 1 else 0) := by
    rw [← sum_eq (M k 1) 0 (if e k 0 = 6 - v then 1 else 0) h0,
      ← sum_eq (M k 1) 0 (if e k 0 = 7 - v then 1 else 0) h0,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h1 := Y_low k (Finset.mem_range.1 hj)
    by_cases hj0 : j = 0
    · subst hj0
      simp only [ite_true] at *
      split_ifs <;> omega
    · simp only [hj0, ite_false] at *
      split_ifs <;> omega
  have hh : (∑ j ∈ range (M k 1), if Y k (B k 7 - 1 - j) = v then 1 else 0)
        + (if e k (M k 1 - 1) = v then 1 else 0)
      = (∑ j ∈ range (M k 1), if e k j = v then 1 else 0)
        + (if e k (M k 1 - 1) = v + 1 then 1 else 0) := by
    rw [← sum_eq (M k 1) (M k 1 - 1) (if e k (M k 1 - 1) = v then 1 else 0) (by omega),
      ← sum_eq (M k 1) (M k 1 - 1) (if e k (M k 1 - 1) = v + 1 then 1 else 0) (by omega),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h1 := Y_low k (Finset.mem_range.1 hj)
    have h3 := Y_high k (Finset.mem_range.1 hj)
    by_cases hj0 : j = M k 1 - 1
    · subst hj0
      simp only [ite_true] at *
      split_ifs <;> omega
    · simp only [hj0, ite_false] at *
      split_ifs <;> omega
  omega

lemma lo (k : ℕ → ℕ) (v a : ℕ) (ha : a < 7) (hv : v ≤ a) :
    B k 7 - B k a ≤ M k v ∨ B k (a - v + 1) ≤ M k v := by
  by_contra h
  have := (lt_M k v (M k v)).2 ⟨a, ha, hv, by omega, by omega⟩
  omega

lemma up (k : ℕ → ℕ) (v : ℕ) (hv : v ≤ 6) :
    ∃ a < 7, v ≤ a ∧ M k v ≤ B k 7 - B k a ∧ M k v ≤ B k (a - v + 1) := by
  rcases Nat.eq_zero_or_pos (M k v) with h | h
  · exact ⟨v, by omega, le_rfl, by omega, by omega⟩
  · obtain ⟨a, ha, hva, h1, h2⟩ := (lt_M k v (M k v - 1)).1 (by omega)
    exact ⟨a, ha, hva, by omega, by omega⟩

lemma up1 (k : ℕ → ℕ) :
    M k 1 ≤ B k 7 - B k 1 ∧ M k 1 ≤ B k 1 ∨
      M k 1 ≤ B k 7 - B k 2 ∧ M k 1 ≤ B k 2 ∨
      M k 1 ≤ B k 7 - B k 3 ∧ M k 1 ≤ B k 3 ∨
      M k 1 ≤ B k 7 - B k 4 ∧ M k 1 ≤ B k 4 ∨
      M k 1 ≤ B k 7 - B k 5 ∧ M k 1 ≤ B k 5 ∨
      M k 1 ≤ B k 7 - B k 6 ∧ M k 1 ≤ B k 6 := by
  obtain ⟨a, ha, hva, h1, h2⟩ := up k 1 (by omega)
  interval_cases a <;> simp only [Nat.reduceSub, Nat.reduceAdd] at h1 h2 <;> omega

lemma up2 (k : ℕ → ℕ) :
    M k 2 ≤ B k 7 - B k 2 ∧ M k 2 ≤ B k 1 ∨
      M k 2 ≤ B k 7 - B k 3 ∧ M k 2 ≤ B k 2 ∨
      M k 2 ≤ B k 7 - B k 4 ∧ M k 2 ≤ B k 3 ∨
      M k 2 ≤ B k 7 - B k 5 ∧ M k 2 ≤ B k 4 ∨
      M k 2 ≤ B k 7 - B k 6 ∧ M k 2 ≤ B k 5 := by
  obtain ⟨a, ha, hva, h1, h2⟩ := up k 2 (by omega)
  interval_cases a <;> simp only [Nat.reduceSub, Nat.reduceAdd] at h1 h2 <;> omega

lemma up3 (k : ℕ → ℕ) :
    M k 3 ≤ B k 7 - B k 3 ∧ M k 3 ≤ B k 1 ∨
      M k 3 ≤ B k 7 - B k 4 ∧ M k 3 ≤ B k 2 ∨
      M k 3 ≤ B k 7 - B k 5 ∧ M k 3 ≤ B k 3 ∨
      M k 3 ≤ B k 7 - B k 6 ∧ M k 3 ≤ B k 4 := by
  obtain ⟨a, ha, hva, h1, h2⟩ := up k 3 (by omega)
  interval_cases a <;> simp only [Nat.reduceSub, Nat.reduceAdd] at h1 h2 <;> omega

lemma up4 (k : ℕ → ℕ) :
    M k 4 ≤ B k 7 - B k 4 ∧ M k 4 ≤ B k 1 ∨
      M k 4 ≤ B k 7 - B k 5 ∧ M k 4 ≤ B k 2 ∨
      M k 4 ≤ B k 7 - B k 6 ∧ M k 4 ≤ B k 3 := by
  obtain ⟨a, ha, hva, h1, h2⟩ := up k 4 (by omega)
  interval_cases a <;> simp only [Nat.reduceSub, Nat.reduceAdd] at h1 h2 <;> omega

lemma up5 (k : ℕ → ℕ) :
    M k 5 ≤ B k 7 - B k 5 ∧ M k 5 ≤ B k 1 ∨
      M k 5 ≤ B k 7 - B k 6 ∧ M k 5 ≤ B k 2 := by
  obtain ⟨a, ha, hva, h1, h2⟩ := up k 5 (by omega)
  interval_cases a <;> simp only [Nat.reduceSub, Nat.reduceAdd] at h1 h2 <;> omega

lemma up6 (k : ℕ → ℕ) :
    M k 6 ≤ B k 7 - B k 6 ∧ M k 6 ≤ B k 1 := by
  obtain ⟨a, ha, hva, h1, h2⟩ := up k 6 (by omega)
  interval_cases a <;> simp only [Nat.reduceSub, Nat.reduceAdd] at h1 h2 <;> omega

/-- Number of digit pairs with difference `v`. -/
def S (k : ℕ → ℕ) (v : ℕ) : ℕ := ∑ j ∈ range (M k 1), if e k j = v then 1 else 0

lemma S_zero (k : ℕ → ℕ) : S k 0 = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  have := Y_low k (Finset.mem_range.1 hj)
  split_ifs <;> omega

lemma M_seven (k : ℕ → ℕ) : M k 7 = 0 := by
  by_contra h
  obtain ⟨a, _, _, _, _⟩ := (lt_M k 7 0).1 (by omega)
  omega

lemma B_succ (k : ℕ → ℕ) (c : ℕ) : B k (c + 1) = B k c + k c := Finset.sum_range_succ _ _

lemma S_def (k : ℕ → ℕ) (v : ℕ) : S k v = ∑ j ∈ range (M k 1), if e k j = v then 1 else 0 := rfl

lemma B_zero (k : ℕ → ℕ) : B k 0 = 0 := by simp [B]

lemma S_succ (k : ℕ → ℕ) (v : ℕ) (hv : 1 ≤ v) : S k v + M k (v + 1) = M k v := sum_e k hv

/-- What is known about a self-reproducing count vector `k` whose largest pair difference is `u` and
whose smallest positive one is `w`. -/
structure Cx (k : ℕ → ℕ) (u w : ℕ) : Prop where
  E : ∀ v < 7, k v + (if u = 6 - v then 1 else 0) + (if w = v then 1 else 0)
    = S k (6 - v) + S k v + (if u = 7 - v then 1 else 0) + (if w = v + 1 then 1 else 0)
      + (if v = 6 then B k 7 - 2 * M k 1 else 0)
  hp : 2 * M k 1 ≤ B k 7
  u1 : 0 < M k u
  u2 : ¬ 0 < M k (u + 1)
  w1 : M k 1 - 1 < M k w
  w2 : ¬ M k 1 - 1 < M k (w + 1)

section
attribute [local irreducible] B M S

set_option maxHeartbeats 2000000 in
lemma case_1_1 (k : ℕ → ℕ) (h : Cx k 1 1) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 0 + 0 = S k 6 + S k 0 + 0 + 1 + 0 := E 0 (by omega)
  have E1 : k 1 + 0 + 1 = S k 5 + S k 1 + 0 + 0 + 0 := E 1 (by omega)
  have E2 : k 2 + 0 + 0 = S k 4 + S k 2 + 0 + 0 + 0 := E 2 (by omega)
  have E3 : k 3 + 0 + 0 = S k 3 + S k 3 + 0 + 0 + 0 := E 3 (by omega)
  have E4 : k 4 + 0 + 0 = S k 2 + S k 4 + 0 + 0 + 0 := E 4 (by omega)
  have E5 : k 5 + 1 + 0 = S k 1 + S k 5 + 0 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 1 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have up1 := up1 k
  have lo6_6 : B k 7 - B k 6 ≤ M k 6 ∨ B k 1 ≤ M k 6 := lo k 6 6 (by omega) (by omega)
  rcases up1 with up1|up1|up1|up1|up1|up1 <;> omega

set_option maxHeartbeats 2000000 in
lemma case_2_1 (k : ℕ → ℕ) (h : Cx k 2 1) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 0 + 0 = S k 6 + S k 0 + 0 + 1 + 0 := E 0 (by omega)
  have E1 : k 1 + 0 + 1 = S k 5 + S k 1 + 0 + 0 + 0 := E 1 (by omega)
  have E2 : k 2 + 0 + 0 = S k 4 + S k 2 + 0 + 0 + 0 := E 2 (by omega)
  have E3 : k 3 + 0 + 0 = S k 3 + S k 3 + 0 + 0 + 0 := E 3 (by omega)
  have E4 : k 4 + 1 + 0 = S k 2 + S k 4 + 0 + 0 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 0 = S k 1 + S k 5 + 1 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have lo5_5 : B k 7 - B k 5 ≤ M k 5 ∨ B k 1 ≤ M k 5 := lo k 5 5 (by omega) (by omega)
  omega

set_option maxHeartbeats 2000000 in
lemma case_2_2 (k : ℕ → ℕ) (h : Cx k 2 2) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 0 + 0 = S k 6 + S k 0 + 0 + 0 + 0 := E 0 (by omega)
  have E1 : k 1 + 0 + 0 = S k 5 + S k 1 + 0 + 1 + 0 := E 1 (by omega)
  have E2 : k 2 + 0 + 1 = S k 4 + S k 2 + 0 + 0 + 0 := E 2 (by omega)
  have E3 : k 3 + 0 + 0 = S k 3 + S k 3 + 0 + 0 + 0 := E 3 (by omega)
  have E4 : k 4 + 1 + 0 = S k 2 + S k 4 + 0 + 0 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 0 = S k 1 + S k 5 + 1 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have lo4_5 : B k 7 - B k 5 ≤ M k 4 ∨ B k 2 ≤ M k 4 := lo k 4 5 (by omega) (by omega)
  omega

set_option maxHeartbeats 2000000 in
lemma case_3_1 (k : ℕ → ℕ) (h : Cx k 3 1) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 0 + 0 = S k 6 + S k 0 + 0 + 1 + 0 := E 0 (by omega)
  have E1 : k 1 + 0 + 1 = S k 5 + S k 1 + 0 + 0 + 0 := E 1 (by omega)
  have E2 : k 2 + 0 + 0 = S k 4 + S k 2 + 0 + 0 + 0 := E 2 (by omega)
  have E3 : k 3 + 1 + 0 = S k 3 + S k 3 + 0 + 0 + 0 := E 3 (by omega)
  have E4 : k 4 + 0 + 0 = S k 2 + S k 4 + 1 + 0 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 0 = S k 1 + S k 5 + 0 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have lo5_5 : B k 7 - B k 5 ≤ M k 5 ∨ B k 1 ≤ M k 5 := lo k 5 5 (by omega) (by omega)
  omega

set_option maxHeartbeats 2000000 in
lemma case_3_2 (k : ℕ → ℕ) (h : Cx k 3 2) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 0 + 0 = S k 6 + S k 0 + 0 + 0 + 0 := E 0 (by omega)
  have E1 : k 1 + 0 + 0 = S k 5 + S k 1 + 0 + 1 + 0 := E 1 (by omega)
  have E2 : k 2 + 0 + 1 = S k 4 + S k 2 + 0 + 0 + 0 := E 2 (by omega)
  have E3 : k 3 + 1 + 0 = S k 3 + S k 3 + 0 + 0 + 0 := E 3 (by omega)
  have E4 : k 4 + 0 + 0 = S k 2 + S k 4 + 1 + 0 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 0 = S k 1 + S k 5 + 0 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have up2 := up2 k
  have lo5_6 : B k 7 - B k 6 ≤ M k 5 ∨ B k 2 ≤ M k 5 := lo k 5 6 (by omega) (by omega)
  rcases up2 with up2|up2|up2|up2|up2 <;> omega

set_option maxHeartbeats 2000000 in
lemma case_3_3 (k : ℕ → ℕ) (h : Cx k 3 3) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 0 + 0 = S k 6 + S k 0 + 0 + 0 + 0 := E 0 (by omega)
  have E1 : k 1 + 0 + 0 = S k 5 + S k 1 + 0 + 0 + 0 := E 1 (by omega)
  have E2 : k 2 + 0 + 0 = S k 4 + S k 2 + 0 + 1 + 0 := E 2 (by omega)
  have E3 : k 3 + 1 + 1 = S k 3 + S k 3 + 0 + 0 + 0 := E 3 (by omega)
  have E4 : k 4 + 0 + 0 = S k 2 + S k 4 + 1 + 0 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 0 = S k 1 + S k 5 + 0 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have up3 := up3 k
  have lo4_6 : B k 7 - B k 6 ≤ M k 4 ∨ B k 3 ≤ M k 4 := lo k 4 6 (by omega) (by omega)
  rcases up3 with up3|up3|up3|up3 <;> omega

set_option maxHeartbeats 2000000 in
lemma case_4_1 (k : ℕ → ℕ) (h : Cx k 4 1) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 0 + 0 = S k 6 + S k 0 + 0 + 1 + 0 := E 0 (by omega)
  have E1 : k 1 + 0 + 1 = S k 5 + S k 1 + 0 + 0 + 0 := E 1 (by omega)
  have E2 : k 2 + 1 + 0 = S k 4 + S k 2 + 0 + 0 + 0 := E 2 (by omega)
  have E3 : k 3 + 0 + 0 = S k 3 + S k 3 + 1 + 0 + 0 := E 3 (by omega)
  have E4 : k 4 + 0 + 0 = S k 2 + S k 4 + 0 + 0 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 0 = S k 1 + S k 5 + 0 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have lo5_5 : B k 7 - B k 5 ≤ M k 5 ∨ B k 1 ≤ M k 5 := lo k 5 5 (by omega) (by omega)
  omega

set_option maxHeartbeats 2000000 in
lemma case_4_2 (k : ℕ → ℕ) (h : Cx k 4 2) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 0 + 0 = S k 6 + S k 0 + 0 + 0 + 0 := E 0 (by omega)
  have E1 : k 1 + 0 + 0 = S k 5 + S k 1 + 0 + 1 + 0 := E 1 (by omega)
  have E2 : k 2 + 1 + 1 = S k 4 + S k 2 + 0 + 0 + 0 := E 2 (by omega)
  have E3 : k 3 + 0 + 0 = S k 3 + S k 3 + 1 + 0 + 0 := E 3 (by omega)
  have E4 : k 4 + 0 + 0 = S k 2 + S k 4 + 0 + 0 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 0 = S k 1 + S k 5 + 0 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have up4 := up4 k
  have lo5_6 : B k 7 - B k 6 ≤ M k 5 ∨ B k 2 ≤ M k 5 := lo k 5 6 (by omega) (by omega)
  rcases up4 with up4|up4|up4 <;> omega

set_option maxHeartbeats 2000000 in
lemma case_4_3 (k : ℕ → ℕ) (h : Cx k 4 3) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 0 + 0 = S k 6 + S k 0 + 0 + 0 + 0 := E 0 (by omega)
  have E1 : k 1 + 0 + 0 = S k 5 + S k 1 + 0 + 0 + 0 := E 1 (by omega)
  have E2 : k 2 + 1 + 0 = S k 4 + S k 2 + 0 + 1 + 0 := E 2 (by omega)
  have E3 : k 3 + 0 + 1 = S k 3 + S k 3 + 1 + 0 + 0 := E 3 (by omega)
  have E4 : k 4 + 0 + 0 = S k 2 + S k 4 + 0 + 0 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 0 = S k 1 + S k 5 + 0 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have lo1_4 : B k 7 - B k 4 ≤ M k 1 ∨ B k 4 ≤ M k 1 := lo k 1 4 (by omega) (by omega)
  have up3 := up3 k
  rcases up3 with up3|up3|up3|up3 <;> omega

set_option maxHeartbeats 2000000 in
lemma case_4_4 (k : ℕ → ℕ) (h : Cx k 4 4) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 0 + 0 = S k 6 + S k 0 + 0 + 0 + 0 := E 0 (by omega)
  have E1 : k 1 + 0 + 0 = S k 5 + S k 1 + 0 + 0 + 0 := E 1 (by omega)
  have E2 : k 2 + 1 + 0 = S k 4 + S k 2 + 0 + 0 + 0 := E 2 (by omega)
  have E3 : k 3 + 0 + 0 = S k 3 + S k 3 + 1 + 1 + 0 := E 3 (by omega)
  have E4 : k 4 + 0 + 1 = S k 2 + S k 4 + 0 + 0 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 0 = S k 1 + S k 5 + 0 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have up4 := up4 k
  rcases up4 with up4|up4|up4 <;> omega

set_option maxHeartbeats 2000000 in
lemma case_5_1 (k : ℕ → ℕ) (h : Cx k 5 1) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 0 + 0 = S k 6 + S k 0 + 0 + 1 + 0 := E 0 (by omega)
  have E1 : k 1 + 1 + 1 = S k 5 + S k 1 + 0 + 0 + 0 := E 1 (by omega)
  have E2 : k 2 + 0 + 0 = S k 4 + S k 2 + 1 + 0 + 0 := E 2 (by omega)
  have E3 : k 3 + 0 + 0 = S k 3 + S k 3 + 0 + 0 + 0 := E 3 (by omega)
  have E4 : k 4 + 0 + 0 = S k 2 + S k 4 + 0 + 0 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 0 = S k 1 + S k 5 + 0 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have up1 := up1 k
  have lo2_4 : B k 7 - B k 4 ≤ M k 2 ∨ B k 3 ≤ M k 2 := lo k 2 4 (by omega) (by omega)
  have lo6_6 : B k 7 - B k 6 ≤ M k 6 ∨ B k 1 ≤ M k 6 := lo k 6 6 (by omega) (by omega)
  rcases up1 with up1|up1|up1|up1|up1|up1 <;> omega

set_option maxHeartbeats 2000000 in
lemma case_5_2 (k : ℕ → ℕ) (h : Cx k 5 2) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 0 + 0 = S k 6 + S k 0 + 0 + 0 + 0 := E 0 (by omega)
  have E1 : k 1 + 1 + 0 = S k 5 + S k 1 + 0 + 1 + 0 := E 1 (by omega)
  have E2 : k 2 + 0 + 1 = S k 4 + S k 2 + 1 + 0 + 0 := E 2 (by omega)
  have E3 : k 3 + 0 + 0 = S k 3 + S k 3 + 0 + 0 + 0 := E 3 (by omega)
  have E4 : k 4 + 0 + 0 = S k 2 + S k 4 + 0 + 0 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 0 = S k 1 + S k 5 + 0 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have lo1_4 : B k 7 - B k 4 ≤ M k 1 ∨ B k 4 ≤ M k 1 := lo k 1 4 (by omega) (by omega)
  have up2 := up2 k
  have lo3_5 : B k 7 - B k 5 ≤ M k 3 ∨ B k 3 ≤ M k 3 := lo k 3 5 (by omega) (by omega)
  have up4 := up4 k
  have up5 := up5 k
  rcases up2 with up2|up2|up2|up2|up2 <;> rcases up4 with up4|up4|up4 <;> rcases up5 with up5|up5 <;> omega

set_option maxHeartbeats 2000000 in
lemma case_5_3 (k : ℕ → ℕ) (h : Cx k 5 3) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 0 + 0 = S k 6 + S k 0 + 0 + 0 + 0 := E 0 (by omega)
  have E1 : k 1 + 1 + 0 = S k 5 + S k 1 + 0 + 0 + 0 := E 1 (by omega)
  have E2 : k 2 + 0 + 0 = S k 4 + S k 2 + 1 + 1 + 0 := E 2 (by omega)
  have E3 : k 3 + 0 + 1 = S k 3 + S k 3 + 0 + 0 + 0 := E 3 (by omega)
  have E4 : k 4 + 0 + 0 = S k 2 + S k 4 + 0 + 0 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 0 = S k 1 + S k 5 + 0 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have up5 := up5 k
  rcases up5 with up5|up5 <;> omega

set_option maxHeartbeats 2000000 in
lemma case_5_4 (k : ℕ → ℕ) (h : Cx k 5 4) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 0 + 0 = S k 6 + S k 0 + 0 + 0 + 0 := E 0 (by omega)
  have E1 : k 1 + 1 + 0 = S k 5 + S k 1 + 0 + 0 + 0 := E 1 (by omega)
  have E2 : k 2 + 0 + 0 = S k 4 + S k 2 + 1 + 0 + 0 := E 2 (by omega)
  have E3 : k 3 + 0 + 0 = S k 3 + S k 3 + 0 + 1 + 0 := E 3 (by omega)
  have E4 : k 4 + 0 + 1 = S k 2 + S k 4 + 0 + 0 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 0 = S k 1 + S k 5 + 0 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have up5 := up5 k
  rcases up5 with up5|up5 <;> omega

set_option maxHeartbeats 2000000 in
lemma case_5_5 (k : ℕ → ℕ) (h : Cx k 5 5) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 0 + 0 = S k 6 + S k 0 + 0 + 0 + 0 := E 0 (by omega)
  have E1 : k 1 + 1 + 0 = S k 5 + S k 1 + 0 + 0 + 0 := E 1 (by omega)
  have E2 : k 2 + 0 + 0 = S k 4 + S k 2 + 1 + 0 + 0 := E 2 (by omega)
  have E3 : k 3 + 0 + 0 = S k 3 + S k 3 + 0 + 0 + 0 := E 3 (by omega)
  have E4 : k 4 + 0 + 0 = S k 2 + S k 4 + 0 + 1 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 1 = S k 1 + S k 5 + 0 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have up5 := up5 k
  rcases up5 with up5|up5 <;> omega

set_option maxHeartbeats 2000000 in
lemma case_6_2 (k : ℕ → ℕ) (h : Cx k 6 2) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 1 + 0 = S k 6 + S k 0 + 0 + 0 + 0 := E 0 (by omega)
  have E1 : k 1 + 0 + 0 = S k 5 + S k 1 + 1 + 1 + 0 := E 1 (by omega)
  have E2 : k 2 + 0 + 1 = S k 4 + S k 2 + 0 + 0 + 0 := E 2 (by omega)
  have E3 : k 3 + 0 + 0 = S k 3 + S k 3 + 0 + 0 + 0 := E 3 (by omega)
  have E4 : k 4 + 0 + 0 = S k 2 + S k 4 + 0 + 0 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 0 = S k 1 + S k 5 + 0 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have up6 := up6 k
  omega

set_option maxHeartbeats 2000000 in
lemma case_6_3 (k : ℕ → ℕ) (h : Cx k 6 3) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 1 + 0 = S k 6 + S k 0 + 0 + 0 + 0 := E 0 (by omega)
  have E1 : k 1 + 0 + 0 = S k 5 + S k 1 + 1 + 0 + 0 := E 1 (by omega)
  have E2 : k 2 + 0 + 0 = S k 4 + S k 2 + 0 + 1 + 0 := E 2 (by omega)
  have E3 : k 3 + 0 + 1 = S k 3 + S k 3 + 0 + 0 + 0 := E 3 (by omega)
  have E4 : k 4 + 0 + 0 = S k 2 + S k 4 + 0 + 0 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 0 = S k 1 + S k 5 + 0 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have up6 := up6 k
  omega

set_option maxHeartbeats 2000000 in
lemma case_6_4 (k : ℕ → ℕ) (h : Cx k 6 4) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 1 + 0 = S k 6 + S k 0 + 0 + 0 + 0 := E 0 (by omega)
  have E1 : k 1 + 0 + 0 = S k 5 + S k 1 + 1 + 0 + 0 := E 1 (by omega)
  have E2 : k 2 + 0 + 0 = S k 4 + S k 2 + 0 + 0 + 0 := E 2 (by omega)
  have E3 : k 3 + 0 + 0 = S k 3 + S k 3 + 0 + 1 + 0 := E 3 (by omega)
  have E4 : k 4 + 0 + 1 = S k 2 + S k 4 + 0 + 0 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 0 = S k 1 + S k 5 + 0 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have up6 := up6 k
  omega

set_option maxHeartbeats 2000000 in
lemma case_6_5 (k : ℕ → ℕ) (h : Cx k 6 5) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 1 + 0 = S k 6 + S k 0 + 0 + 0 + 0 := E 0 (by omega)
  have E1 : k 1 + 0 + 0 = S k 5 + S k 1 + 1 + 0 + 0 := E 1 (by omega)
  have E2 : k 2 + 0 + 0 = S k 4 + S k 2 + 0 + 0 + 0 := E 2 (by omega)
  have E3 : k 3 + 0 + 0 = S k 3 + S k 3 + 0 + 0 + 0 := E 3 (by omega)
  have E4 : k 4 + 0 + 0 = S k 2 + S k 4 + 0 + 1 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 1 = S k 1 + S k 5 + 0 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have up6 := up6 k
  omega

set_option maxHeartbeats 2000000 in
lemma case_6_6 (k : ℕ → ℕ) (h : Cx k 6 6) : False := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 1 + 0 = S k 6 + S k 0 + 0 + 0 + 0 := E 0 (by omega)
  have E1 : k 1 + 0 + 0 = S k 5 + S k 1 + 1 + 0 + 0 := E 1 (by omega)
  have E2 : k 2 + 0 + 0 = S k 4 + S k 2 + 0 + 0 + 0 := E 2 (by omega)
  have E3 : k 3 + 0 + 0 = S k 3 + S k 3 + 0 + 0 + 0 := E 3 (by omega)
  have E4 : k 4 + 0 + 0 = S k 2 + S k 4 + 0 + 0 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 0 = S k 1 + S k 5 + 0 + 1 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 1 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have up6 := up6 k
  omega

set_option maxHeartbeats 1000000 in
/-- The digit counts forced in the only surviving case. -/
lemma case_6_1 (k : ℕ → ℕ) (h : Cx k 6 1) :
    k 1 = k 3 ∧ k 3 = k 5 ∧ k 2 = k 4 ∧ 0 < k 1 ∧ k 1 ≤ 2 * k 2 ∧ 0 < k 0 ∧
      2 * k 6 = k 1 + 2 * k 0 ∧ k 1 % 2 = 0 := by
  obtain ⟨E, hp, u1, u2, w1, w2⟩ := h
  have E0 : k 0 + 1 + 0 = S k 6 + S k 0 + 0 + 1 + 0 := E 0 (by omega)
  have E1 : k 1 + 0 + 1 = S k 5 + S k 1 + 1 + 0 + 0 := E 1 (by omega)
  have E2 : k 2 + 0 + 0 = S k 4 + S k 2 + 0 + 0 + 0 := E 2 (by omega)
  have E3 : k 3 + 0 + 0 = S k 3 + S k 3 + 0 + 0 + 0 := E 3 (by omega)
  have E4 : k 4 + 0 + 0 = S k 2 + S k 4 + 0 + 0 + 0 := E 4 (by omega)
  have E5 : k 5 + 0 + 0 = S k 1 + S k 5 + 0 + 0 + 0 := E 5 (by omega)
  have E6 : k 6 + 0 + 0 = S k 0 + S k 6 + 0 + 0 + (B k 7 - 2 * M k 1) := E 6 (by omega)
  clear E
  norm_num at u2 w2
  have S0 : S k 0 = 0 := S_zero k
  have S1 : S k 1 + M k 2 = M k 1 := S_succ k 1 (by omega)
  have S2 : S k 2 + M k 3 = M k 2 := S_succ k 2 (by omega)
  have S3 : S k 3 + M k 4 = M k 3 := S_succ k 3 (by omega)
  have S4 : S k 4 + M k 5 = M k 4 := S_succ k 4 (by omega)
  have S5 : S k 5 + M k 6 = M k 5 := S_succ k 5 (by omega)
  have S6 : S k 6 + M k 7 = M k 6 := S_succ k 6 (by omega)
  have M7 := M_seven k
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have A1 : M k 2 ≤ M k 1 := M_anti k (by omega) (by omega)
  have A2 : M k 3 ≤ M k 2 := M_anti k (by omega) (by omega)
  have A3 : M k 4 ≤ M k 3 := M_anti k (by omega) (by omega)
  have A4 : M k 5 ≤ M k 4 := M_anti k (by omega) (by omega)
  have A5 : M k 6 ≤ M k 5 := M_anti k (by omega) (by omega)
  have A6 : M k 7 ≤ M k 6 := M_anti k (by omega) (by omega)
  have hE0 : M k 6 = k 0 := by omega
  have hE1 : k 1 + M k 6 + M k 2 = M k 1 + M k 5 := by omega
  have hE2 : k 2 + M k 3 + M k 5 = M k 2 + M k 4 := by omega
  have hE3 : k 3 + 2 * M k 4 = 2 * M k 3 := by omega
  have hE4 : k 4 = k 2 := by omega
  have hE5 : k 5 = k 1 := by omega
  have hE6 : k 6 + 2 * M k 1 = k 0 + B k 7 := by omega
  have hm1 : M k 2 < M k 1 := by omega
  have hm6 : 0 < k 0 := by omega
  clear E0 E1 E2 E3 E4 E5 E6 S0 S1 S2 S3 S4 S5 S6 u1 u2 w1 w2 M7
  have h06 : k 0 ≤ k 6 := by omega
  have h5 : M k 5 = k 6 := by
    have lo5_6 : B k 7 - B k 6 ≤ M k 5 ∨ B k 2 ≤ M k 5 := lo k 5 6 (by omega) (by omega)
    have up5 := up5 k
    omega
  have h4 : M k 4 = k 0 + k 1 := by
    have lo4_5 : B k 7 - B k 5 ≤ M k 4 ∨ B k 2 ≤ M k 4 := lo k 4 5 (by omega) (by omega)
    have up4 := up4 k
    omega
  have h3 : M k 3 = k 1 + k 6 ∧ k 6 ≤ k 0 + k 2 ∨ M k 3 = k 0 + k 1 + k 2 ∧ k 0 + k 2 ≤ k 6 := by
    have lo3_5 : B k 7 - B k 5 ≤ M k 3 ∨ B k 3 ≤ M k 3 := lo k 3 5 (by omega) (by omega)
    have up3 := up3 k
    omega
  have h1 : M k 1 = k 0 + k 1 + k 2 + (M k 3 - M k 4) := by omega
  have h1a : k 1 + 2 * k 2 + k 6 ≤ M k 1 + k 2 ∨ k 0 + k 1 + k 2 + k 3 ≤ M k 1 := by
    have lo1_4 : B k 7 - B k 4 ≤ M k 1 ∨ B k 4 ≤ M k 1 := lo k 1 4 (by omega) (by omega)
    omega
  have h62 : k 6 ≤ k 0 + k 2 := by omega
  have h2 : M k 2 = k 0 + k 1 + k 2 := by
    have lo2_4 : B k 7 - B k 4 ≤ M k 2 ∨ B k 3 ≤ M k 2 := lo k 2 4 (by omega) (by omega)
    have up2 := up2 k
    omega
  clear B0 B1 B2 B3 B4 B5 B6 B7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The digit counts of a fixed point. -/
lemma shape (k : ℕ → ℕ) (h0 : 0 < M k 1)
    (hY : ∀ v < 7, (∑ i ∈ range (B k 7), if Y k i = v then 1 else 0) = k v) :
    k 1 = k 3 ∧ k 3 = k 5 ∧ k 2 = k 4 ∧ 0 < k 1 ∧ k 1 ≤ 2 * k 2 ∧ 0 < k 0 ∧
      2 * k 6 = k 1 + 2 * k 0 ∧ k 1 % 2 = 0 := by
  have hp := two_M k
  have hu := Y_low k h0
  have hw := Y_low k (show M k 1 - 1 < M k 1 by omega)
  have wu : e k (M k 1 - 1) ≤ e k 0 := by
    have := (le_e k hw.2.1 (j := M k 1 - 1) (by omega)).1 le_rfl
    exact (le_e k hw.2.1 (by omega)).2 (by omega)
  have h : Cx k (e k 0) (e k (M k 1 - 1)) :=
    { E := fun v hv => by
        have := count_Y k h0 v hv
        rw [hY v hv] at this
        rw [S_def, S_def]
        exact this
      hp := hp
      u1 := (le_e k hu.2.1 (by omega)).1 le_rfl
      u2 := (le_e k (by omega) (by omega)).not.1 (by omega)
      w1 := (le_e k hw.2.1 (by omega)).1 le_rfl
      w2 := (le_e k (by omega) (by omega)).not.1 (by omega) }
  obtain ⟨-, hu1, hu6⟩ := hu
  obtain ⟨-, hw1, -⟩ := hw
  generalize e k 0 = u at *
  generalize e k (M k 1 - 1) = w at *
  clear hY hp h0
  interval_cases u <;> interval_cases w
  · exact (case_1_1 k h).elim
  · exact (case_2_1 k h).elim
  · exact (case_2_2 k h).elim
  · exact (case_3_1 k h).elim
  · exact (case_3_2 k h).elim
  · exact (case_3_3 k h).elim
  · exact (case_4_1 k h).elim
  · exact (case_4_2 k h).elim
  · exact (case_4_3 k h).elim
  · exact (case_4_4 k h).elim
  · exact (case_5_1 k h).elim
  · exact (case_5_2 k h).elim
  · exact (case_5_3 k h).elim
  · exact (case_5_4 k h).elim
  · exact (case_5_5 k h).elim
  · exact case_6_1 k h
  · exact (case_6_2 k h).elim
  · exact (case_6_3 k h).elim
  · exact (case_6_4 k h).elim
  · exact (case_6_5 k h).elim
  · exact (case_6_6 k h).elim

end

lemma count_f (k : ℕ → ℕ) {v : ℕ} (hv : v < 7) :
    (∑ i ∈ range (B k 7), if f k i = v then 1 else 0) = k v := by
  have a := sum_lt (B k 7) (B k v) (B_mono k (by omega))
  have b := sum_lt (B k 7) (B k (v + 1)) (B_mono k (by omega))
  have hs : B k (v + 1) = B k v + k v := Finset.sum_range_succ _ _
  have : (∑ i ∈ range (B k 7), if f k i = v then 1 else 0)
      + (∑ i ∈ range (B k 7), if i < B k v then 1 else 0)
      = ∑ i ∈ range (B k 7), if i < B k (v + 1) then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    have h1 := le_f k (a := v) (by omega) hi
    have h2 := le_f k (a := v + 1) (by omega) hi
    split_ifs <;> omega
  omega

/-- Digit counts of `x` in base 7. -/
def cnt (x : ℕ) (v : ℕ) : ℕ := (Nat.digits 7 x).count v

lemma B_count (L : List ℕ) (h : ∀ d ∈ L, d < 7) : B (fun v => L.count v) 7 = L.length := by
  induction L with
  | nil => simp [B]
  | cons d L ih =>
    have ih := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have hd := h d List.mem_cons_self
    simp only [B, List.count_cons, Finset.sum_add_distrib, List.length_cons] at ih ⊢
    rw [ih]
    congr 1
    simp [Finset.mem_range, hd]

lemma B_cnt (x : ℕ) : B (cnt x) 7 = (Nat.digits 7 x).length :=
  B_count _ fun _ hd => Nat.digits_lt_base (by omega) hd

lemma perm_of_count (x : ℕ) (g : ℕ → ℕ) (n : ℕ) (hg : ∀ i, g i < 7)
    (h : ∀ v < 7, (∑ i ∈ range n, if g i = v then 1 else 0) = cnt x v) :
    ((List.range n).map g).Perm (Nat.digits 7 x) := by
  rw [List.perm_iff_count]
  intro v
  rcases lt_or_ge v 7 with hv | hv
  · rw [count_range, h v hv, cnt]
  · rw [List.count_eq_zero_of_not_mem, List.count_eq_zero_of_not_mem]
    · intro hm
      have := Nat.digits_lt_base (b := 7) (by omega) hm
      omega
    · intro hm
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hm
      have := hg i
      omega

lemma sort_asc (x : ℕ) : (Nat.digits 7 x).mergeSort (fun a b => decide (a ≤ b))
    = (List.range (B (cnt x) 7)).map (f (cnt x)) := by
  refine List.Perm.eq_of_pairwise (le := fun a b => a ≤ b) (fun a b _ _ h1 h2 => by omega) ?_ ?_ ?_
  · have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (by intro a b c; simp; omega) (by intro a b; simp; omega) (Nat.digits 7 x)
    simpa using this
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => f_mono _ (by omega)
  · refine (List.mergeSort_perm _ _).trans (perm_of_count x _ _ (fun i => ?_) fun v hv => ?_).symm
    · have := f_le (cnt x) i
      omega
    · exact count_f _ hv

lemma sort_desc (x : ℕ) : (Nat.digits 7 x).mergeSort (fun a b => decide (b ≤ a))
    = (List.range (B (cnt x) 7)).map (fun i => f (cnt x) (B (cnt x) 7 - 1 - i)) := by
  refine List.Perm.eq_of_pairwise (le := fun a b => b ≤ a) (fun a b _ _ h1 h2 => by omega) ?_ ?_ ?_
  · have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (b ≤ a))
      (by intro a b c; simp; omega) (by intro a b; simp; omega) (Nat.digits 7 x)
    simpa using this
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => f_mono _ (by omega)
  · refine (List.mergeSort_perm _ _).trans (perm_of_count x _ _ (fun i => ?_) fun v hv => ?_).symm
    · have := f_le (cnt x) (B (cnt x) 7 - 1 - i)
      omega
    · rw [Finset.sum_range_reflect (fun i => if f (cnt x) i = v then 1 else 0)]
      exact count_f _ hv

lemma kap_eq (x : ℕ) : kap x = ∑ i ∈ range (B (cnt x) 7), f (cnt x) i * 7 ^ i
    - ∑ i ∈ range (B (cnt x) 7), f (cnt x) (B (cnt x) 7 - 1 - i) * 7 ^ i := by
  rw [kap, sort_asc, sort_desc, ofDigits_range, ofDigits_range]

lemma kap_zero (x : ℕ) (h : M (cnt x) 1 = 0) : kap x = 0 := by
  rw [kap_eq, Nat.sub_eq_zero_iff_le]
  refine le_of_eq (Finset.sum_congr rfl fun i hi => ?_)
  rw [f_mid _ (by omega) (by have := Finset.mem_range.1 hi; omega)]

lemma kap_pos (x : ℕ) (h : 0 < M (cnt x) 1) :
    kap x = Nat.ofDigits 7 ((List.range (B (cnt x) 7)).map (Y (cnt x))) := by
  have := subtraction (cnt x) h
  rw [kap_eq, ofDigits_range]
  omega

/-- A fixed point has the digits forced by its own digit counts. -/
lemma digits_of_fixed {x : ℕ} (hx : 0 < x) (h : kap x = x) :
    0 < M (cnt x) 1 ∧ Nat.digits 7 x = (List.range (B (cnt x) 7)).map (Y (cnt x)) := by
  have h0 : 0 < M (cnt x) 1 := by
    by_contra hc
    have := kap_zero x (by omega)
    omega
  refine ⟨h0, Nat.ofDigits_inj_of_len_eq (b := 7) (by omega) ?_ ?_ ?_ ?_⟩
  · simp [B_cnt]
  · exact fun _ hd => Nat.digits_lt_base (by omega) hd
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hd
    exact Y_lt _ h0 (List.mem_range.1 hi)
  · rw [Nat.ofDigits_digits, ← kap_pos x h0, h]

/-- A008722: the expansion of `1/((1-x^2)^2*(1-x^9))`. -/
noncomputable def A008722 (n : ℕ) : ℚ :=
  PowerSeries.coeff n (((1 - PowerSeries.X ^ 2) ^ 2 * (1 - PowerSeries.X ^ 9))⁻¹ : PowerSeries ℚ)

/-- Solutions of `2a + 2b + 9c = n`. -/
def T (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter
    fun p => 2 * p.1 + 2 * p.2.1 + 9 * p.2.2 = n

lemma mem_T (n a b c : ℕ) : (a, b, c) ∈ T n ↔ 2 * a + 2 * b + 9 * c = n := by
  simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- The geometric series in `x^d`. -/
noncomputable def G (d : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => if d ∣ n then 1 else 0

lemma G_mul (d : ℕ) (hd : 0 < d) : (1 - PowerSeries.X ^ d) * G d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [G, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hd.ne']
  rcases lt_or_ge n d with h | h
  · have : ¬ d ∣ n := Nat.not_dvd_of_pos_of_lt hn h
    simp [this, hn.ne', h]
  · have : d ∣ n - d ↔ d ∣ n := by
      rw [Nat.dvd_sub_iff_left h dvd_rfl]
    simp [this, hn.ne', h]

lemma A008722_eq (n : ℕ) : A008722 n = ((T n).card : ℚ) := by
  have h1 : ((1 - PowerSeries.X ^ 2) ^ 2 * (1 - PowerSeries.X ^ 9) : PowerSeries ℚ)⁻¹
      = G 2 * (G 2 * G 9) := by
    symm
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
    linear_combination ((1 - PowerSeries.X ^ 2) * G 2 + 1) * (1 - PowerSeries.X ^ 9) * G 9
      * G_mul 2 (by omega) + G_mul 9 (by omega)
  rw [A008722, h1, PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mul, G, PowerSeries.coeff_mk, Finset.mul_sum]
  rw [Finset.sum_sigma']
  have h2 : ∀ x : (_ : ℕ × ℕ) × ℕ × ℕ,
      ((if 2 ∣ x.1.1 then (1 : ℚ) else 0) * ((if 2 ∣ x.2.1 then 1 else 0) * if 9 ∣ x.2.2 then 1 else 0))
      = if 2 ∣ x.1.1 ∧ 2 ∣ x.2.1 ∧ 9 ∣ x.2.2 then 1 else 0 := by
    intro x
    split_ifs <;> simp_all
  simp only [h2]
  rw [Finset.sum_boole]
  congr 1
  refine Finset.card_bij' (fun x _ => (x.1.1 / 2, x.2.1 / 2, x.2.2 / 9))
    (fun p _ => ⟨(2 * p.1, 2 * p.2.1 + 9 * p.2.2), (2 * p.2.1, 9 * p.2.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, c, d⟩ h
    obtain ⟨h, h3, h4, h5⟩ := Finset.mem_filter.1 h
    have h1 : a + b = n := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_sigma.1 h).1
    have h2 : c + d = b := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_sigma.1 h).2
    refine (mem_T _ _ _ _).2 ?_
    dsimp only at h3 h4 h5 ⊢
    omega
  · rintro ⟨a, b, c⟩ h
    have h := (mem_T _ _ _ _).1 h
    refine Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨Finset.HasAntidiagonal.mem_antidiagonal.2 ?_,
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl⟩, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩
    change 2 * a + (2 * b + 9 * c) = n
    omega
  · rintro ⟨⟨a, b⟩, c, d⟩ h
    obtain ⟨h, h3, h4, h5⟩ := Finset.mem_filter.1 h
    have h2 : c + d = b := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_sigma.1 h).2
    have e1 : 2 * (a / 2) = a := Nat.mul_div_cancel' h3
    have e2 : 2 * (c / 2) = c := Nat.mul_div_cancel' h4
    have e3 : 9 * (d / 9) = d := Nat.mul_div_cancel' h5
    simp only [e1, e2, e3, h2]
  · rintro ⟨a, b, c⟩ h
    simp

/-- The digit counts of the fixed point with parameters `(a, b, c)`. -/
def K (a b c : ℕ) : ℕ → ℕ
  | 0 => a + 1
  | 1 => 2 * c + 2
  | 2 => b + c + 1
  | 3 => 2 * c + 2
  | 4 => b + c + 1
  | 5 => 2 * c + 2
  | 6 => a + c + 2
  | _ => 0

lemma B_K (a b c : ℕ) : B (K a b c) 7 = 2 * a + 2 * b + 9 * c + 11 := by
  simp only [B, Finset.sum_range_succ, Finset.sum_range_zero, K]
  omega

section
attribute [local irreducible] B M S

set_option maxHeartbeats 1000000 in
/-- The pair counts of `K a b c`. -/
lemma M_K (a b c : ℕ) : M (K a b c) 1 = a + b + 4 * c + 5 ∧
    M (K a b c) 2 = a + b + 3 * c + 4 ∧
    M (K a b c) 3 = a + 3 * c + 4 ∧
    M (K a b c) 4 = a + 2 * c + 3 ∧
    M (K a b c) 5 = a + c + 2 ∧
    M (K a b c) 6 = a + 1 := by
  have k0 : K a b c 0 = a + 1 := rfl
  have k1 : K a b c 1 = 2 * c + 2 := rfl
  have k2 : K a b c 2 = b + c + 1 := rfl
  have k3 : K a b c 3 = 2 * c + 2 := rfl
  have k4 : K a b c 4 = b + c + 1 := rfl
  have k5 : K a b c 5 = 2 * c + 2 := rfl
  have k6 : K a b c 6 = a + c + 2 := rfl
  generalize K a b c = k at *
  have B0 : B k 0 = 0 := B_zero k
  have B1 : B k 1 = B k 0 + k 0 := B_succ k 0
  have B2 : B k 2 = B k 1 + k 1 := B_succ k 1
  have B3 : B k 3 = B k 2 + k 2 := B_succ k 2
  have B4 : B k 4 = B k 3 + k 3 := B_succ k 3
  have B5 : B k 5 = B k 4 + k 4 := B_succ k 4
  have B6 : B k 6 = B k 5 + k 5 := B_succ k 5
  have B7 : B k 7 = B k 6 + k 6 := B_succ k 6
  have b1 : B k 1 = a + 1 := by omega
  have b2 : B k 2 = a + 2 * c + 3 := by omega
  have b3 : B k 3 = a + b + 3 * c + 4 := by omega
  have b4 : B k 4 = a + b + 5 * c + 6 := by omega
  have b5 : B k 5 = a + 2 * b + 6 * c + 7 := by omega
  have b6 : B k 6 = a + 2 * b + 8 * c + 9 := by omega
  have b7 : B k 7 = 2 * a + 2 * b + 9 * c + 11 := by omega
  clear B0 B1 B2 B3 B4 B5 B6 B7
  have M1 : M k 1 = a + b + 4 * c + 5 := by
    have h : B k 7 - B k 4 ≤ M k 1 ∨ B k 4 ≤ M k 1 := lo k 1 4 (by omega) (by omega)
    clear k0 k1 k2 k3 k4 k5 k6
    rcases h with h | h <;> rcases up1 k with h1 | h1 | h1 | h1 | h1 | h1 <;> omega
  have M2 : M k 2 = a + b + 3 * c + 4 := by
    have h : B k 7 - B k 4 ≤ M k 2 ∨ B k 3 ≤ M k 2 := lo k 2 4 (by omega) (by omega)
    clear k0 k1 k2 k3 k4 k5 k6
    rcases h with h | h <;> rcases up2 k with h1 | h1 | h1 | h1 | h1 <;> omega
  have M3 : M k 3 = a + 3 * c + 4 := by
    have h : B k 7 - B k 5 ≤ M k 3 ∨ B k 3 ≤ M k 3 := lo k 3 5 (by omega) (by omega)
    clear k0 k1 k2 k3 k4 k5 k6
    rcases h with h | h <;> rcases up3 k with h1 | h1 | h1 | h1 <;> omega
  have M4 : M k 4 = a + 2 * c + 3 := by
    have h : B k 7 - B k 5 ≤ M k 4 ∨ B k 2 ≤ M k 4 := lo k 4 5 (by omega) (by omega)
    clear k0 k1 k2 k3 k4 k5 k6
    rcases h with h | h <;> rcases up4 k with h1 | h1 | h1 <;> omega
  have M5 : M k 5 = a + c + 2 := by
    have h : B k 7 - B k 6 ≤ M k 5 ∨ B k 2 ≤ M k 5 := lo k 5 6 (by omega) (by omega)
    clear k0 k1 k2 k3 k4 k5 k6
    rcases h with h | h <;> rcases up5 k with h1 | h1 <;> omega
  have M6 : M k 6 = a + 1 := by
    have h : B k 7 - B k 6 ≤ M k 6 ∨ B k 1 ≤ M k 6 := lo k 6 6 (by omega) (by omega)
    clear k0 k1 k2 k3 k4 k5 k6
    rcases h with h | h <;> rcases up6 k with h1 <;> omega
  exact ⟨M1, M2, M3, M4, M5, M6⟩

/-- Largest and smallest positive pair difference of `K a b c`. -/
lemma e_K (a b c : ℕ) : 0 < M (K a b c) 1 ∧ e (K a b c) 0 = 6 ∧
    e (K a b c) (M (K a b c) 1 - 1) = 1 := by
  obtain ⟨M1, M2, -, -, -, M6⟩ := M_K a b c
  have hB := B_K a b c
  generalize K a b c = k at *
  have h0 : 0 < M k 1 := by omega
  refine ⟨h0, ?_, ?_⟩
  · have h1 := (Y_low k h0).2.2
    have h2 := (le_e k (v := 6) (by omega) (j := 0) (by omega)).2 (by omega)
    omega
  · have h1 := (Y_low k (show M k 1 - 1 < M k 1 by omega)).2.1
    have h2 := (le_e k (v := 2) (by omega) (j := M k 1 - 1) (by omega)).not.2 (by omega)
    omega

lemma S_K (a b c : ℕ) : S (K a b c) 1 = c + 1 ∧ S (K a b c) 2 = b ∧ S (K a b c) 3 = c + 1 ∧
    S (K a b c) 4 = c + 1 ∧ S (K a b c) 5 = c + 1 ∧ S (K a b c) 6 = a + 1 := by
  obtain ⟨M1, M2, M3, M4, M5, M6⟩ := M_K a b c
  have M7 := M_seven (K a b c)
  have S1 := S_succ (K a b c) 1 (by omega)
  have S2 := S_succ (K a b c) 2 (by omega)
  have S3 := S_succ (K a b c) 3 (by omega)
  have S4 := S_succ (K a b c) 4 (by omega)
  have S5 := S_succ (K a b c) 5 (by omega)
  have S6 := S_succ (K a b c) 6 (by omega)
  simp only [Nat.reduceAdd, M1, M2, M3, M4, M5, M6, M7] at S1 S2 S3 S4 S5 S6
  clear M1 M2 M3 M4 M5 M6 M7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The digit counts `K a b c` reproduce themselves. -/
lemma K_works (a b c : ℕ) : 0 < M (K a b c) 1 ∧ e (K a b c) 0 = 6 ∧
    ∀ v < 7, (∑ i ∈ range (B (K a b c) 7), if Y (K a b c) i = v then 1 else 0) = K a b c v := by
  obtain ⟨h0, hu, hw⟩ := e_K a b c
  refine ⟨h0, hu, fun v hv => ?_⟩
  have E := count_Y (K a b c) h0 v hv
  rw [← S_def, ← S_def, hu, hw, (M_K a b c).1, B_K] at E
  obtain ⟨S1, S2, S3, S4, S5, S6⟩ := S_K a b c
  have S0 := S_zero (K a b c)
  rw [B_K]
  generalize (∑ i ∈ range (2 * a + 2 * b + 9 * c + 11), if Y (K a b c) i = v then 1 else 0) = q at *
  clear h0 hu hw
  interval_cases v <;> simp only [Nat.reduceSub, S0, S1, S2, S3, S4, S5, S6] at E <;>
    norm_num at E <;> simp only [K] <;> omega

end

/-- The fixed point with parameters `(a, b, c)`. -/
def fix (p : ℕ × ℕ × ℕ) : ℕ :=
  Nat.ofDigits 7 ((List.range (B (K p.1 p.2.1 p.2.2) 7)).map (Y (K p.1 p.2.1 p.2.2)))

lemma digits_fix (p : ℕ × ℕ × ℕ) : Nat.digits 7 (fix p)
    = (List.range (B (K p.1 p.2.1 p.2.2) 7)).map (Y (K p.1 p.2.1 p.2.2)) := by
  obtain ⟨h0, hu, -⟩ := K_works p.1 p.2.1 p.2.2
  have hB := B_K p.1 p.2.1 p.2.2
  refine Nat.digits_ofDigits 7 (by omega) _ (fun d hd => ?_) fun h => ?_
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hd
    exact Y_lt _ h0 (List.mem_range.1 hi)
  · have h1 := Y_high _ h0
    rw [Nat.sub_zero, hu] at h1
    rw [List.getLast_eq_getElem]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [h1]
    split_ifs <;> omega

lemma cnt_fix (p : ℕ × ℕ × ℕ) : cnt (fix p) = K p.1 p.2.1 p.2.2 := by
  funext v
  rcases lt_or_ge v 7 with hv | hv
  · rw [cnt, digits_fix, count_range]
    exact (K_works p.1 p.2.1 p.2.2).2.2 v hv
  · rw [cnt, List.count_eq_zero_of_not_mem]
    · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' hv
      rfl
    · intro hm
      have := Nat.digits_lt_base (b := 7) (by omega) hm
      omega

lemma kap_fix (p : ℕ × ℕ × ℕ) : kap (fix p) = fix p := by
  have h := kap_pos (fix p) (by rw [cnt_fix]; exact (K_works _ _ _).1)
  rw [cnt_fix] at h
  exact h

lemma fix_inj {p q : ℕ × ℕ × ℕ} (h : fix p = fix q) : p = q := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨a', b', c'⟩ := q
  have hc : K a b c = K a' b' c' := by rw [← cnt_fix (a, b, c), h, cnt_fix]
  have h0 : a + 1 = a' + 1 := congrFun hc 0
  have h1 : 2 * c + 2 = 2 * c' + 2 := congrFun hc 1
  have h2 : b + c + 1 = b' + c' + 1 := congrFun hc 2
  simp only [Prod.mk.injEq]
  omega

/-- Completeness: every positive fixed point is `fix p` for some `p`. -/
lemma exists_fix {x : ℕ} (hx : 0 < x) (h : kap x = x) : ∃ p, x = fix p := by
  obtain ⟨h0, hd⟩ := digits_of_fixed hx h
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := shape (cnt x) h0 fun v _ => by
    rw [← count_range, ← hd, cnt]
  have hc : cnt x = K (cnt x 0 - 1) (cnt x 2 - cnt x 1 / 2) (cnt x 1 / 2 - 1) := by
    funext v
    rcases lt_or_ge v 7 with hv | hv
    · interval_cases v <;> simp only [K] <;> omega
    · rw [cnt, List.count_eq_zero_of_not_mem]
      · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' hv
        rfl
      · intro hm
        have := Nat.digits_lt_base (b := 7) (by omega) hm
        omega
  refine ⟨(cnt x 0 - 1, cnt x 2 - cnt x 1 / 2, cnt x 1 / 2 - 1), ?_⟩
  rw [fix, ← hc, ← hd, Nat.ofDigits_digits]

lemma fixed_set (n : ℕ) :
    {x : ℕ | (Nat.digits 7 x).length = n + 11 ∧ kap x = x} = ((T n).image fix : Finset ℕ) := by
  have hl : ∀ a b c, (Nat.digits 7 (fix (a, b, c))).length = 2 * a + 2 * b + 9 * c + 11 := by
    intro a b c
    rw [← B_cnt, cnt_fix, B_K]
  ext x
  simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨h1, h2⟩
    have hx : 0 < x := by
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · simp at h1
      · exact hx
    obtain ⟨⟨a, b, c⟩, rfl⟩ := exists_fix hx h2
    rw [hl] at h1
    exact ⟨(a, b, c), (mem_T _ _ _ _).2 (by omega), rfl⟩
  · rintro ⟨⟨a, b, c⟩, hp, rfl⟩
    rw [mem_T] at hp
    exact ⟨by rw [hl]; omega, kap_fix _⟩

/-- Myers's 2009 conjecture in A008722: for every `n`, the `(n+11)`-digit fixed points of the base-7
Kaprekar map form a finite set with exactly `A008722 n` elements. -/
theorem main (n : ℕ) :
    {x : ℕ | (Nat.digits 7 x).length = n + 11 ∧ kap x = x}.Finite ∧
      A008722 n = ({x : ℕ | (Nat.digits 7 x).length = n + 11 ∧ kap x = x}.ncard : ℚ) := by
  rw [fixed_set, Set.ncard_coe_finset, Finset.card_image_of_injective _ fun _ _ => fix_inj,
    A008722_eq]
  exact ⟨Finset.finite_toSet _, rfl⟩

example : kap 11 = 18 := by simp [kap, Nat.ofDigits]
example : (T 0).card = 1 ∧ (T 1).card = 0 ∧ (T 2).card = 2 ∧ (T 4).card = 3 := by decide

end KaprekarBase7

#print axioms KaprekarBase7.main
