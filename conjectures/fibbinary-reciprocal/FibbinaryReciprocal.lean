-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
OEIS A300630 (Rémy Sigrist, 2018): positive `k` such that the binary representation of `1/k` has
no two consecutive ones. Conjecture on the entry: the only Fibbinary numbers (A003714) in the
sequence are the powers of 2 (A000079).
-/

namespace FibbinaryReciprocal

/-- The binary digit of `1/k` with weight `2^(-i)`; `i = 0` is the units digit. -/
noncomputable def recipDigit (k i : ℕ) : ℕ := ⌊(2 : ℝ) ^ i * (1 / (k : ℝ))⌋₊ % 2

/-- A300630: `k` is positive and `1/k` has no two consecutive ones in binary. -/
def InA300630 (k : ℕ) : Prop :=
  0 < k ∧ ∀ i, ¬ (recipDigit k i = 1 ∧ recipDigit k (i + 1) = 1)

/-- A003714: `k` has no two consecutive ones in binary. -/
def Fibbinary (k : ℕ) : Prop := ∀ i, ¬ (k.testBit i = true ∧ k.testBit (i + 1) = true)

theorem recipDigit_eq (k i : ℕ) : recipDigit k i = 2 ^ i / k % 2 := by
  have h : (2 : ℝ) ^ i * (1 / (k : ℝ)) = ((2 ^ i : ℕ) : ℝ) / (k : ℝ) := by
    push_cast; ring
  rw [recipDigit, h, Nat.floor_div_eq_div]

theorem Fibbinary.half {k : ℕ} (h : Fibbinary k) : Fibbinary (k / 2) := by
  intro i
  simpa only [Nat.testBit_succ] using h (i + 1)

theorem Fibbinary.three_mul_lt : ∀ (n k : ℕ), Fibbinary k → k < 2 ^ n → 3 * k < 2 ^ (n + 1)
  | 0, k, _, hk => by simp at hk; subst hk; norm_num
  | 1, k, _, hk => by norm_num at hk ⊢; omega
  | n + 2, k, h, hk => by
    have h0 := h 0
    simp only [Nat.testBit_succ, Nat.testBit_zero, decide_eq_true_eq] at h0
    have ih1 := Fibbinary.three_mul_lt (n + 1) (k / 2) h.half (by rw [pow_succ] at hk; omega)
    have ih2 := Fibbinary.three_mul_lt n (k / 2 / 2) h.half.half
      (by rw [pow_succ, pow_succ] at hk; omega)
    simp only [pow_succ] at *
    omega

/-- Any `k` strictly between `2^m` and `(4/3) * 2^m` has the digits `11` in `1/k`. -/
theorem not_mem_of_between {k m : ℕ} (h1 : 2 ^ m < k) (h2 : 3 * k < 4 * 2 ^ m) :
    ¬ InA300630 k := by
  rintro ⟨hk, h⟩
  apply h (m + 1)
  have e1 : 2 ^ (m + 1) / k = 1 :=
    Nat.div_eq_of_lt_le (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
  have e2 : 2 ^ (m + 1 + 1) / k = 3 :=
    Nat.div_eq_of_lt_le (by rw [pow_succ, pow_succ]; omega) (by rw [pow_succ, pow_succ]; omega)
  simp [recipDigit_eq, e1, e2]

theorem two_pow_mem (m : ℕ) : InA300630 (2 ^ m) := by
  have key : ∀ i, recipDigit (2 ^ m) i = 1 → i = m := by
    intro i hi
    rw [recipDigit_eq] at hi
    rcases lt_trichotomy i m with h | h | h
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)] at hi
      simp at hi
    · exact h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [show m + d + 1 = m + (d + 1) by ring, pow_add,
        Nat.mul_div_cancel_left _ (by positivity), pow_succ] at hi
      omega
  refine ⟨by positivity, fun i ⟨h1, h2⟩ => ?_⟩
  have := key i h1
  have := key (i + 1) h2
  omega

theorem two_pow_fibbinary (m : ℕ) : Fibbinary (2 ^ m) := by
  intro i
  simp only [Nat.testBit_two_pow, decide_eq_true_eq]
  omega

/-- Sigrist's conjecture: the Fibbinary numbers in A300630 are exactly the powers of 2. -/
theorem fibbinary_mem_iff (k : ℕ) : (Fibbinary k ∧ InA300630 k) ↔ ∃ m, k = 2 ^ m := by
  constructor
  · rintro ⟨hf, hk⟩
    have hpos := hk.1
    refine ⟨Nat.log 2 k, ?_⟩
    by_contra hne
    have hle : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hlt : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
    have h3 := Fibbinary.three_mul_lt _ k hf hlt
    exact not_mem_of_between (m := Nat.log 2 k) (by omega) (by rw [pow_succ, pow_succ] at h3; omega) hk
  · rintro ⟨m, rfl⟩
    exact ⟨two_pow_fibbinary m, two_pow_mem m⟩

/-- The same statement as an equality of sets. -/
theorem fibbinary_inter_A300630 :
    {k | Fibbinary k} ∩ {k | InA300630 k} = Set.range (fun m : ℕ => 2 ^ m) := by
  ext k
  simpa [eq_comm] using fibbinary_mem_iff k

end FibbinaryReciprocal

#print axioms FibbinaryReciprocal.fibbinary_mem_iff
#print axioms FibbinaryReciprocal.fibbinary_inter_A300630
