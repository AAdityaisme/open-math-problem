-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# OEIS A377980 (Sigrist): `|a(n) - n|` is always a Jacobsthal number

`neg n` is A184616(n), the negated negative part of the nonadjacent form (NAF) of `n`
(`neg_spec` proves that the recursion computes exactly that). `a` is A377980, the greedy sequence;
`lexEarliest_iff` proves it is the lexicographically earliest sequence of the OEIS name.
-/

namespace NafJacobsthal

/-- `p - q = n` where the 1 bits of `p` and of `q` are the digits `+1` and `-1` of a signed binary
expansion in which no two adjacent digits are nonzero. -/
def IsNAF (p q n : ℕ) : Prop :=
  p = n + q ∧ (∀ i, ¬(p.testBit i = true ∧ q.testBit i = true)) ∧
    ∀ i, (p.testBit i = true ∨ q.testBit i = true) →
      ¬(p.testBit (i + 1) = true ∨ q.testBit (i + 1) = true)

/-- A184616: negated negative part of the nonadjacent form. -/
def neg (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n % 4 = 3 then 2 * neg ((n + 1) / 2) + 1
  else 2 * neg (n / 2)
termination_by n
decreasing_by all_goals omega

/-- A001045: Jacobsthal numbers. -/
def jacobsthal : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => jacobsthal (n + 1) + 2 * jacobsthal n

/-- A377980: `a n` is the least number not used before whose negative part shares no binary 1
with the negative part of `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m | (∀ i : Fin n, a i ≠ m) ∧ neg n &&& neg m = 0}
termination_by n
decreasing_by exact i.2

/-- The sequences the OEIS name ranges over. -/
def Admissible (b : ℕ → ℕ) : Prop :=
  Function.Injective b ∧ ∀ n, neg n &&& neg (b n) = 0

/-- Lexicographically earliest admissible sequence. -/
def LexEarliest (b : ℕ → ℕ) : Prop :=
  Admissible b ∧ ∀ c, Admissible c → c = b ∨ ∃ n, (∀ i < n, b i = c i) ∧ b n < c n

/-! ### The recursion computes the NAF -/

lemma isNAF_step (p q n : ℕ) : IsNAF p q n ↔
    p = n + q ∧ ¬(p % 2 = 1 ∧ q % 2 = 1) ∧
    ((p % 2 = 1 ∨ q % 2 = 1) → ¬(p / 2 % 2 = 1 ∨ q / 2 % 2 = 1)) ∧
    (∀ i, ¬((p / 2).testBit i = true ∧ (q / 2).testBit i = true)) ∧
    ∀ i, ((p / 2).testBit i = true ∨ (q / 2).testBit i = true) →
      ¬((p / 2).testBit (i + 1) = true ∨ (q / 2).testBit (i + 1) = true) := by
  unfold IsNAF
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_, fun i => ?_, fun i => ?_⟩
    · simpa [Nat.testBit_zero] using h2 0
    · simpa [Nat.testBit_zero, Nat.testBit_succ] using h3 0
    · simpa [Nat.testBit_succ] using h2 (i + 1)
    · simpa [Nat.testBit_succ] using h3 (i + 1)
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, fun i => ?_, fun i => ?_⟩
    · cases i with
      | zero => simpa [Nat.testBit_zero] using h2
      | succ i => simpa [Nat.testBit_succ] using h4 i
    · cases i with
      | zero => simpa [Nat.testBit_zero, Nat.testBit_succ] using h3
      | succ i => simpa [Nat.testBit_succ] using h5 i

/-- `neg n` is the negative part of the NAF of `n`, and the NAF is unique. -/
theorem neg_spec (n : ℕ) : ∀ q, (∃ p, IsNAF p q n) ↔ q = neg n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [neg]
      simp only [ite_true]
      constructor
      · rintro ⟨p, h1, h2, -⟩
        have hp : p = q := by omega
        subst hp
        apply Nat.eq_of_testBit_eq
        intro i
        have := h2 i
        simpa using this
      · rintro rfl
        exact ⟨0, by simp [IsNAF]⟩
    · rw [neg, ite_eq_right (by omega)]
      split_ifs with h
      · have := ih ((n + 1) / 2) (by omega) (q / 2)
        constructor
        · rintro ⟨p, hp⟩
          rw [isNAF_step] at hp
          obtain ⟨h1, h2, h3, h4, h5⟩ := hp
          have := this.1 ⟨p / 2, by omega, h4, h5⟩
          omega
        · intro hq
          obtain ⟨p, h1, h2, h3⟩ := this.2 (by omega)
          have e : (n + 1) / 2 % 2 = 0 := by omega
          have h0 := h2 0
          simp only [Nat.testBit_zero, decide_eq_true_eq] at h0
          refine ⟨2 * p, (isNAF_step _ _ _).2 ⟨by omega, by omega, by omega, ?_, ?_⟩⟩
          · simpa using h2
          · simpa using h3
      · have := ih (n / 2) (by omega) (q / 2)
        constructor
        · rintro ⟨p, hp⟩
          rw [isNAF_step] at hp
          obtain ⟨h1, h2, h3, h4, h5⟩ := hp
          have := this.1 ⟨p / 2, by omega, h4, h5⟩
          omega
        · intro hq
          obtain ⟨p, h1, h2, h3⟩ := this.2 (by omega)
          have h0 := h2 0
          simp only [Nat.testBit_zero, decide_eq_true_eq] at h0
          have e : (2 * p + n % 2) / 2 = p := by omega
          refine ⟨2 * p + n % 2, (isNAF_step _ _ _).2 ⟨by omega, by omega, by omega, ?_, ?_⟩⟩
          · simpa [e] using h2
          · simpa [e] using h3

/-! ### Digit `j` is `-1` exactly on an interval modulo `2^(j+2)` -/

/-- Largest number with a NAF on the bits below `j - 1`. -/
def M (j : ℕ) : ℕ := (2 ^ j - 1) / 3

lemma M_cases (j : ℕ) : 3 * M j + 1 = 2 ^ j ∨ 3 * M j + 2 = 2 ^ j := by
  have h : 2 ^ j % 3 = 1 ∨ 2 ^ j % 3 = 2 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ]; omega
  have := Nat.two_pow_pos j
  unfold M
  omega

/-- `n` is within `M j` of `3 * 2^j` modulo `2^(j+2)`. -/
def D (j n : ℕ) : Prop :=
  ∃ q, 4 * (2 ^ j * q) + 3 * 2 ^ j ≤ n + M j ∧ n ≤ 4 * (2 ^ j * q) + 3 * 2 ^ j + M j

lemma testBit_neg (j : ℕ) : ∀ n, (neg n).testBit j = true ↔ D j n := by
  induction j with
  | zero =>
    intro n
    have hM : M 0 = 0 := by simp [M]
    have : (neg n).testBit 0 = true ↔ n % 4 = 3 := by
      rw [neg]
      split_ifs <;> simp [Nat.testBit_zero] <;> omega
    rw [this]
    simp only [D, hM, pow_zero, one_mul]
    exact ⟨fun h => ⟨n / 4, by omega, by omega⟩, fun ⟨q, h1, h2⟩ => by omega⟩
  | succ j ih =>
    intro n
    have hM := M_cases j
    have hM' := M_cases (j + 1)
    rw [pow_succ] at hM'
    have key : (neg n).testBit (j + 1) = true ↔
        D j (if n % 4 = 3 then (n + 1) / 2 else n / 2) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [← ih]
        simp [neg]
      · rw [← ih, neg, ite_eq_right (by omega), Nat.testBit_succ]
        split_ifs
        · rw [show (2 * neg ((n + 1) / 2) + 1) / 2 = neg ((n + 1) / 2) by omega]
        · rw [show 2 * neg (n / 2) / 2 = neg (n / 2) by omega]
    rw [key]
    unfold D
    apply exists_congr
    intro q
    rw [show 2 ^ (j + 1) * q = 2 * (2 ^ j * q) by ring, pow_succ]
    have hP : 2 ^ j = 1 ∨ 2 ^ j % 2 = 0 := by
      cases j with
      | zero => simp
      | succ j => right; rw [pow_succ]; omega
    generalize 2 ^ j * q = X at *
    generalize 2 ^ j = P at *
    split_ifs <;> omega

lemma and_eq_zero_iff (m n : ℕ) : neg m &&& neg n = 0 ↔ ∀ j, ¬(D j m ∧ D j n) := by
  simp only [← testBit_neg]
  constructor
  · intro h j ⟨h1, h2⟩
    have := congrArg (fun x => x.testBit j) h
    simp [h1, h2] at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    have := h j
    simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
    by_contra hc
    push Not at hc
    exact this ⟨by simpa using hc.1, by simpa using hc.2⟩

lemma neg_eq_zero_iff (n : ℕ) : neg n = 0 ↔ ∀ j, ¬D j n := by
  have := and_eq_zero_iff n n
  simpa using this

/-- Shifting by `J = 2 M k + 1` never keeps a digit `-1` at a place `j ≤ k`. -/
lemma shift_disjoint {j k n : ℕ} (hjk : j ≤ k) (h : D j n) : ¬D j (n + (2 * M k + 1)) := by
  rintro ⟨q', h1', h2'⟩
  obtain ⟨q, h1, h2⟩ := h
  have hj := M_cases j
  have hk := M_cases k
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [pow_add] at hk
  have hd : 2 ^ d = 1 ∨ ∃ w, 2 ^ d = 2 * w := by
    cases d with
    | zero => simp
    | succ d => right; exact ⟨2 ^ d, by rw [pow_succ]; ring⟩
  have hP : 0 < 2 ^ j := by positivity
  generalize M (j + d) = K at *
  generalize M j = m at *
  generalize 2 ^ j = P at *
  have key : ∀ t : ℤ, (P : ℤ) * t < 2 * P → -(2 * P : ℤ) < P * t → t = -1 ∨ t = 0 ∨ t = 1 := by
    intro t ht1 ht2
    have hP' : (0 : ℤ) < P := by exact_mod_cast hP
    have : t < 2 := by nlinarith
    have : -2 < t := by nlinarith
    omega
  rcases hd with hd | ⟨w, hd⟩
  · rw [hd, mul_one] at hk
    have e : (P : ℤ) * (2 * (q' : ℤ) - 2 * q) = 2 * ((P * q' : ℕ) : ℤ) - 2 * ((P * q : ℕ) : ℤ) := by
      push_cast; ring
    have := key (2 * q' - 2 * q) (by rw [e]; omega) (by rw [e]; omega)
    have : q' = q := by omega
    subst this
    omega
  · rw [hd] at hk
    have e : (P : ℤ) * (4 * w - 12 * ((q' : ℤ) - q)) =
        4 * ((P * w : ℕ) : ℤ) - 12 * ((P * q' : ℕ) : ℤ) + 12 * ((P * q : ℕ) : ℤ) := by
      push_cast; ring
    have e2 : P * (2 * w) = 2 * (P * w) := by ring
    rw [e2] at hk
    have := key (4 * w - 12 * ((q' : ℤ) - q)) (by rw [e]; omega) (by rw [e]; omega)
    have h0 : 4 * (w : ℤ) - 12 * ((q' : ℤ) - q) = 0 := by omega
    rw [h0, mul_zero] at e
    omega

/-- Digits above `k + 1` do not change within `M (k+2)` of a multiple of `2^(k+2)`. -/
lemma high_digit {j k t x y : ℕ} (hjk : k < j)
    (hx1 : 4 * (2 ^ k * t) ≤ x + M (k + 2)) (hx2 : x ≤ 4 * (2 ^ k * t) + M (k + 2))
    (hy1 : 4 * (2 ^ k * t) ≤ y + M (k + 2)) (hy2 : y ≤ 4 * (2 ^ k * t) + M (k + 2))
    (h : D j x) : D j y := by
  obtain ⟨q, h1, h2⟩ := h
  refine ⟨q, ?_⟩
  have hj := M_cases j
  have hk := M_cases (k + 2)
  have hP : 0 < 2 ^ k := by positivity
  have hP' : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hP
  rw [pow_add] at hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
  rcases d with _ | d
  · exfalso
    rw [show k + 0 + 1 = k + 1 by ring] at *
    rw [pow_succ] at *
    rw [show 2 ^ k * 2 * q = 2 * (2 ^ k * q) by ring] at *
    generalize M (k + 2) = K at *
    generalize M (k + 1) = m at *
    generalize 2 ^ k = P at *
    have e : (P : ℤ) * (4 * t - 8 * q - 6) =
        4 * ((P * t : ℕ) : ℤ) - 8 * ((P * q : ℕ) : ℤ) - 6 * P := by push_cast; ring
    have l1 : (P : ℤ) * (4 * t - 8 * q - 6) < P * 2 := by rw [e]; omega
    have l2 : (P : ℤ) * (-2) < P * (4 * t - 8 * q - 6) := by rw [e]; omega
    have := lt_of_mul_lt_mul_left l1 hP'.le
    have := lt_of_mul_lt_mul_left l2 hP'.le
    omega
  · have hw : 2 ^ (k + (d + 1) + 1) = 4 * (2 ^ k * 2 ^ d) := by
      rw [show k + (d + 1) + 1 = k + d + 2 by ring, pow_add, pow_add]; ring
    have hw3 : 2 ^ d % 3 ≠ 0 := by have := M_cases d; omega
    have hq : 2 ^ (k + (d + 1) + 1) * q = 4 * (2 ^ k * (2 ^ d * q)) := by rw [hw]; ring
    rw [hq, hw] at h1 h2 ⊢
    rw [hw] at hj
    clear hq hw
    generalize M (k + 2) = K at *
    generalize M (k + (d + 1) + 1) = m at *
    generalize 2 ^ k = P at *
    generalize hr : 2 ^ d * q = r at *
    generalize 2 ^ d = w at *
    have e1 : (P : ℤ) * (3 * (t - 4 * r - 3 * w)) =
        3 * ((P * t : ℕ) : ℤ) - 12 * ((P * r : ℕ) : ℤ) - 9 * ((P * w : ℕ) : ℤ) := by
      push_cast; ring
    have ew : (P : ℤ) * (w + 1) = ((P * w : ℕ) : ℤ) + P := by push_cast; ring
    have l1 : (P : ℤ) * (3 * (t - 4 * r - 3 * w)) < P * (w + 1) := by rw [e1, ew]; omega
    have l2 : (P : ℤ) * (-(w + 1)) < P * (3 * (t - 4 * r - 3 * w)) := by
      rw [e1, mul_neg, ew]; omega
    have b1 := lt_of_mul_lt_mul_left l1 hP'.le
    have b2 := lt_of_mul_lt_mul_left l2 hP'.le
    have c1 : 3 * ((t : ℤ) - 4 * r - 3 * w) + 1 ≤ w := by omega
    have c2 : -(w : ℤ) + 1 ≤ 3 * ((t : ℤ) - 4 * r - 3 * w) := by omega
    have m1 := mul_le_mul_of_nonneg_left c1 hP'.le
    have m2 := mul_le_mul_of_nonneg_left c2 hP'.le
    rw [mul_add, e1] at m1
    rw [e1, mul_add, mul_neg] at m2
    have ew' : (P : ℤ) * w = ((P * w : ℕ) : ℤ) := by push_cast; ring
    rw [ew'] at m1 m2
    constructor <;> omega

/-! ### The greedy sequence -/

lemma set_nonempty (n : ℕ) : {m | (∀ i : Fin n, a i ≠ m) ∧ neg n &&& neg m = 0}.Nonempty := by
  have hpow : ∀ e, neg (2 ^ e) = 0 := by
    intro e
    induction e with
    | zero => rw [neg]; simp [neg]
    | succ e ih =>
      have h : 0 < 2 ^ e := by positivity
      have h2 : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
      rw [neg, ite_eq_right (by omega), ite_eq_right (by omega), show 2 ^ (e + 1) / 2 = 2 ^ e by omega, ih]
  obtain ⟨B, hB⟩ : ∃ B, ∀ i : Fin n, a i ≤ B :=
    ⟨∑ i : Fin n, a i, fun i => Finset.single_le_sum (f := fun i : Fin n => a i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩
  refine ⟨2 ^ B, fun i h => ?_, by simp [hpow]⟩
  have := hB i
  have : B < 2 ^ B := Nat.lt_two_pow_self
  omega

lemma a_spec (n : ℕ) : (∀ i < n, a i ≠ a n) ∧ neg n &&& neg (a n) = 0 := by
  have h := Nat.sInf_mem (set_nonempty n)
  rw [← a] at h
  exact ⟨fun i hi => h.1 ⟨i, hi⟩, h.2⟩

lemma a_le {n m : ℕ} (h1 : ∀ i < n, a i ≠ m) (h2 : neg n &&& neg m = 0) : a n ≤ m := by
  rw [a]
  exact Nat.sInf_le ⟨fun i => h1 i i.2, h2⟩

lemma a_eq {n m : ℕ} (h1 : ∀ i < n, a i ≠ m) (h2 : neg n &&& neg m = 0)
    (h3 : ∀ m' < m, neg n &&& neg m' = 0 → ∃ i < n, a i = m') : a n = m := by
  rcases Nat.lt_or_ge (a n) m with h | h
  · obtain ⟨i, hi, he⟩ := h3 _ h (a_spec n).2
    exact absurd he ((a_spec n).1 i hi)
  · exact le_antisymm (a_le h1 h2) h

lemma a_admissible : Admissible a := by
  refine ⟨fun x y h => ?_, fun n => (a_spec n).2⟩
  rcases lt_trichotomy x y with h' | h' | h'
  · exact absurd h ((a_spec y).1 x h')
  · exact h'
  · exact absurd h.symm ((a_spec x).1 y h')

lemma a_lexEarliest : LexEarliest a := by
  refine ⟨a_admissible, fun c hc => ?_⟩
  by_cases h : c = a
  · exact Or.inl h
  · right
    have hex : ∃ n, a n ≠ c n := by
      by_contra hn
      push Not at hn
      exact h (funext fun n => (hn n).symm)
    classical
    refine ⟨Nat.find hex, fun i hi => not_not.1 (Nat.find_min hex hi), ?_⟩
    refine lt_of_le_of_ne (a_le (fun i hi he => ?_) (hc.2 _)) (Nat.find_spec hex)
    rw [not_not.1 (Nat.find_min hex hi)] at he
    exact absurd (hc.1 he) hi.ne

/-- `a` is the one and only sequence described by the OEIS name. -/
theorem lexEarliest_iff (b : ℕ → ℕ) : LexEarliest b ↔ b = a := by
  constructor
  · intro hb
    rcases a_lexEarliest.2 b hb.1 with h | ⟨n, h1, h2⟩
    · exact h
    · rcases hb.2 a a_admissible with h | ⟨m, h3, h4⟩
      · exact h.symm
      · exfalso
        rcases lt_trichotomy n m with h | h | h
        · have := h3 n h; omega
        · subst h; omega
        · have := h1 m h; omega
  · rintro rfl
    exact a_lexEarliest

/-! ### Block induction -/

lemma jacobsthal_cases (k : ℕ) :
    (3 * jacobsthal k + 1 = 2 ^ k ∧ 3 * jacobsthal (k + 1) = 2 * 2 ^ k + 1) ∨
    (3 * jacobsthal k = 2 ^ k + 1 ∧ 3 * jacobsthal (k + 1) + 1 = 2 * 2 ^ k) := by
  induction k with
  | zero => simp [jacobsthal]
  | succ k ih =>
    rw [show jacobsthal (k + 1 + 1) = jacobsthal (k + 1) + 2 * jacobsthal k from rfl, pow_succ]
    omega

lemma jacobsthal_eq (k : ℕ) : jacobsthal (k + 1) = 2 * M k + 1 := by
  have := jacobsthal_cases k
  have := M_cases k
  omega

/-- `a` permutes `[0, s)` by an involution with Jacobsthal displacements, and `s` or `s - 1` has
no negative digit. -/
def Good (s : ℕ) : Prop :=
  (∀ i < s, a i < s ∧ a (a i) = i ∧ ∃ k, ((a i : ℤ) - i).natAbs = jacobsthal k) ∧
    (neg s = 0 ∨ neg (s - 1) = 0)

lemma good_step {s : ℕ} (h : Good s) : ∃ s' > s, Good s' := by
  obtain ⟨hs, hb⟩ := h
  have used : ∀ m < s, ∃ i < s, a i = m := fun m hm => ⟨a m, (hs m hm).1, (hs m hm).2.1⟩
  by_cases h0 : neg s = 0
  · have e : a s = s := by
      refine a_eq (fun i hi he => ?_) (by simp [h0]) (fun m hm _ => used m hm)
      have := (hs i hi).1
      omega
    refine ⟨s + 1, by omega, fun i hi => ?_, Or.inr (by simpa using h0)⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · obtain ⟨h1, h2, h3⟩ := hs i h
      exact ⟨by omega, h2, h3⟩
    · exact ⟨by omega, by rw [e, e], 0, by simp [e, jacobsthal]⟩
  have hb : neg (s - 1) = 0 := hb.resolve_left h0
  obtain ⟨k, hk, htop⟩ : ∃ k, D k s ∧ ∀ j, k < j → ¬D j s := by
    refine ⟨Nat.log2 (neg s), (testBit_neg _ _).1 (Nat.testBit_log2 h0), fun j hj hD => ?_⟩
    have h1 := Nat.ge_two_pow_of_testBit ((testBit_neg _ _).2 hD)
    have h2 := (Nat.log2_lt h0).1 hj
    omega
  have hb' := (neg_eq_zero_iff _).1 hb k
  obtain ⟨q, h1, h2⟩ := hk
  have hMk := M_cases k
  have hMk2 := M_cases (k + 2)
  rw [pow_add] at hMk2
  have hsq : s + M k = 4 * (2 ^ k * q) + 3 * 2 ^ k := by
    by_contra hne
    exact hb' ⟨q, by omega, by omega⟩
  have hT : 2 ^ k * (q + 1) = 2 ^ k * q + 2 ^ k := by ring
  have hhigh : ∀ x, 4 * (2 ^ k * (q + 1)) ≤ x + M (k + 2) →
      x ≤ 4 * (2 ^ k * (q + 1)) + M (k + 2) → ∀ j, k < j → ¬D j x := fun x hx1 hx2 j hj hD =>
    htop j hj (high_digit hj hx1 hx2 (by omega) (by omega) hD)
  have hTneg : neg (4 * (2 ^ k * (q + 1))) = 0 := by
    rw [neg_eq_zero_iff]
    intro j hD
    rcases Nat.lt_or_ge k j with hj | hj
    · exact hhigh _ (by omega) (by omega) j hj hD
    · obtain ⟨r, h3, h4⟩ := hD
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      have hMj := M_cases j
      have hP : (0 : ℤ) < ((2 ^ j : ℕ) : ℤ) := by positivity
      rw [show 2 ^ (j + d) * (q + 1) = 2 ^ j * (2 ^ d * (q + 1)) by ring] at h3 h4
      generalize 2 ^ d * (q + 1) = u at *
      generalize 2 ^ j = P at *
      have e : (P : ℤ) * (4 * u - 4 * r - 3) =
          4 * ((P * u : ℕ) : ℤ) - 4 * ((P * r : ℕ) : ℤ) - 3 * P := by push_cast; ring
      have l1 : (P : ℤ) * (4 * u - 4 * r - 3) < P * 1 := by rw [e]; omega
      have l2 : (P : ℤ) * (-1) < P * (4 * u - 4 * r - 3) := by rw [e]; omega
      have := lt_of_mul_lt_mul_left l1 hP.le
      have := lt_of_mul_lt_mul_left l2 hP.le
      omega
  have hJ := jacobsthal_eq k
  set J := 2 * M k + 1 with hJdef
  have low : ∀ i < J, D k (s + i) := fun i hi => ⟨q, by omega, by omega⟩
  have compat : ∀ i < J, neg (s + i) &&& neg (s + J + i) = 0 := by
    intro i hi
    rw [and_eq_zero_iff]
    rintro j ⟨d1, d2⟩
    rcases Nat.lt_or_ge k j with hj | hj
    · exact hhigh _ (by omega) (by omega) j hj d1
    · rw [show s + J + i = s + i + J by ring] at d2
      exact shift_disjoint hj d1 d2
  have up : ∀ i, i < J → a (s + i) = s + J + i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      refine a_eq (fun x hx he => ?_) (compat i hi) (fun m hm hc => ?_)
      · rcases Nat.lt_or_ge x s with h | h
        · have := (hs x h).1; omega
        · have := ih (x - s) (by omega) (by omega)
          rw [show s + (x - s) = x by omega] at this
          omega
      · rcases Nat.lt_or_ge m s with h | h
        · obtain ⟨x, hx, he⟩ := used m h
          exact ⟨x, by omega, he⟩
        · rcases Nat.lt_or_ge m (s + J) with h' | h'
          · refine absurd ⟨low i hi, ?_⟩ ((and_eq_zero_iff _ _).1 hc k)
            have := low (m - s) (by omega)
            rwa [show s + (m - s) = m by omega] at this
          · refine ⟨s + (m - (s + J)), by omega, ?_⟩
            rw [ih _ (by omega) (by omega)]
            omega
  have down : ∀ i, i < J → a (s + J + i) = s + i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      refine a_eq (fun x hx he => ?_) (by rw [Nat.and_comm]; exact compat i hi)
        (fun m hm hc => ?_)
      · rcases Nat.lt_or_ge x s with h | h
        · have := (hs x h).1; omega
        · rcases Nat.lt_or_ge x (s + J) with h' | h'
          · have := up (x - s) (by omega)
            rw [show s + (x - s) = x by omega] at this
            omega
          · have := ih (x - (s + J)) (by omega) (by omega)
            rw [show s + J + (x - (s + J)) = x by omega] at this
            omega
      · rcases Nat.lt_or_ge m s with h | h
        · obtain ⟨x, hx, he⟩ := used m h
          exact ⟨x, by omega, he⟩
        · refine ⟨s + J + (m - s), by omega, ?_⟩
          rw [ih _ (by omega) (by omega)]
          omega
  refine ⟨s + 2 * J, by omega, fun i hi => ?_, ?_⟩
  · rcases Nat.lt_or_ge i s with h | h
    · obtain ⟨h1, h2, h3⟩ := hs i h
      exact ⟨by omega, h2, h3⟩
    · rcases Nat.lt_or_ge i (s + J) with h' | h'
      · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [up x (by omega), down x (by omega)]
        exact ⟨by omega, rfl, k + 1, by omega⟩
      · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h'
        rw [down x (by omega), up x (by omega)]
        exact ⟨by omega, rfl, k + 1, by omega⟩
  · rcases hMk with h | h
    · right
      rw [show s + 2 * J - 1 = 4 * (2 ^ k * (q + 1)) by omega]
      exact hTneg
    · left
      rw [show s + 2 * J = 4 * (2 ^ k * (q + 1)) by omega]
      exact hTneg

lemma good_unbounded (N : ℕ) : ∃ s, N < s ∧ Good s := by
  induction N with
  | zero =>
    obtain ⟨s, h1, h2⟩ := good_step (s := 0) ⟨by simp, Or.inl (by simp [neg])⟩
    exact ⟨s, h1, h2⟩
  | succ N ih =>
    obtain ⟨s, h1, h2⟩ := ih
    obtain ⟨s', h3, h4⟩ := good_step h2
    exact ⟨s', by omega, h4⟩

/-- The entry's comment "A self-inverse permutation". -/
theorem a_involutive : Function.Involutive a := fun n => by
  obtain ⟨s, h1, h2⟩ := good_unbounded n
  exact (h2.1 n h1).2.1

/-- Sigrist's conjecture for the greedy sequence. -/
theorem a_displacement (n : ℕ) : ∃ k, |(a n : ℤ) - n| = jacobsthal k := by
  obtain ⟨s, h1, h2⟩ := good_unbounded n
  obtain ⟨k, hk⟩ := (h2.1 n h1).2.2
  exact ⟨k, by rw [Int.abs_eq_natAbs, hk]⟩

/-- **Sigrist's conjecture on A377980**, for the sequence as named in the OEIS. -/
theorem sigrist_A377980 (b : ℕ → ℕ) (hb : LexEarliest b) (n : ℕ) :
    ∃ k, |(b n : ℤ) - n| = jacobsthal k := by
  rw [(lexEarliest_iff b).1 hb]
  exact a_displacement n

end NafJacobsthal

#print axioms NafJacobsthal.neg_spec
#print axioms NafJacobsthal.lexEarliest_iff
#print axioms NafJacobsthal.a_involutive
#print axioms NafJacobsthal.sigrist_A377980
