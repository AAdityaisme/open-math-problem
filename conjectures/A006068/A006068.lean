-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# OEIS A006068: Kurkov's conjecture (2023-09-09)

A006068 is "a(n) is Gray-coded into n": a(n) is the number whose Gray code
A003188(a(n)) = a(n) XOR floor(a(n)/2) equals n.

Kurkov's conjecture: a(n) = a(A053645(A063946(n))) + A053644(n) for n > 0, a(0) = 0.

The main theorem `kurkov` quantifies over every function `f` with
`A003188 (f n) = n` for all `n`; `A003188_invGray` shows such a function exists
and `eq_invGray` shows it is unique, so the statement is about A006068 itself.
-/

namespace A006068

/-- A003188: the Gray code of `n`, `n XOR floor(n/2)`. -/
def A003188 (n : ℕ) : ℕ := n ^^^ n / 2

/-- A053644: the largest power of 2 that is `≤ n` (0 for `n = 0`). -/
def A053644 (n : ℕ) : ℕ := if n = 0 then 0 else 2 ^ Nat.log 2 n

/-- A053645: `n` minus the largest power of 2 that is `≤ n`. -/
def A053645 (n : ℕ) : ℕ := n - 2 ^ Nat.log 2 n

/-- A063946: complement the second bit of `n` from the left; `a(0) = 0`, `a(1) = 1`. -/
def A063946 (n : ℕ) : ℕ := if n < 2 then n else n ^^^ 2 ^ (Nat.log 2 n - 1)

/-- The first 70 terms of A006068 as listed in the entry's data. -/
def data : List ℕ :=
  [0,1,3,2,7,6,4,5,15,14,12,13,8,9,11,10,31,30,28,29,24,25,27,26,16,17,
   19,18,23,22,20,21,63,62,60,61,56,57,59,58,48,49,51,50,55,54,52,53,32,
   33,35,34,39,38,36,37,47,46,44,45,40,41,43,42,127,126,124,125,120,121]

/-- Each listed term is Gray-coded into its index. -/
example : ∀ i : Fin 70, A003188 (data.getD i 0) = i := by decide

/-- The helper definitions match the first terms listed in their own entries
(A053645 has offset 1). -/
example : (List.range 60).map A053644 = [0,1,2,2,4,4,4,4,8,8,8,8,8,8,8,8,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,64,64,64,64,64,64,64,64,64,64,64].take 60 := by decide
example : (List.range' 1 60).map A053645 = [0,0,1,0,1,2,3,0,1,2,3,4,5,6,7,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20].take 60 := by decide
example : (List.range 60).map A063946 = [0,1,3,2,6,7,4,5,12,13,14,15,8,9,10,11,24,25,26,27,28,29,30,31,16,17,18,19,20,21,22,23,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,96,97,98,99,100,101,102].take 60 := by decide

/-- A witness: the inverse Gray code, `g(n) = n XOR g(floor(n/2))`. -/
def invGray (n : ℕ) : ℕ := if n = 0 then 0 else n ^^^ invGray (n / 2)
decreasing_by omega

lemma invGray_zero : invGray 0 = 0 := by rw [invGray]; simp

lemma invGray_eq (n : ℕ) : invGray n = n ^^^ invGray (n / 2) := by
  by_cases h : n = 0
  · subst h; simp [invGray_zero]
  · rw [invGray]; simp [h]

lemma invGray_div_two (n : ℕ) : invGray n / 2 = invGray (n / 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [invGray_zero]
    · have h := ih (n / 2) (by omega)
      rw [invGray_eq n, Nat.xor_div_two, h, ← invGray_eq]

theorem A003188_invGray (n : ℕ) : A003188 (invGray n) = n := by
  rw [A003188, invGray_div_two, invGray_eq n, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem invGray_A003188 (m : ℕ) : invGray (A003188 m) = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [A003188, invGray_zero]
    · have hd : A003188 m / 2 = A003188 (m / 2) := by simp [A003188, Nat.xor_div_two]
      rw [invGray_eq, hd, ih _ (by omega), A003188, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem eq_invGray (f : ℕ → ℕ) (hf : ∀ n, A003188 (f n) = n) (n : ℕ) : f n = invGray n := by
  rw [← invGray_A003188 (f n), hf]

lemma two_pow_xor {x k : ℕ} (h : x < 2 ^ k) : 2 ^ k ^^^ x = 2 ^ k + x := by
  have hor : 2 ^ k + x = 2 ^ k ||| x := by simpa using Nat.two_pow_add_eq_or_of_lt h 1
  rw [hor]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hj : k = j
  · subst hj; simp [Nat.testBit_lt_two_pow h]
  · simp [hj]

lemma invGray_xor (a b : ℕ) : invGray (a ^^^ b) = invGray a ^^^ invGray b := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [invGray_zero]
    · rw [invGray_eq (a ^^^ b), Nat.xor_div_two, ih _ (by omega), invGray_eq a, invGray_eq b]
      ac_rfl

lemma invGray_lt {x k : ℕ} (h : x < 2 ^ k) : invGray x < 2 ^ k := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [invGray_zero]
    · rw [invGray_eq]; exact Nat.xor_lt_two_pow h (ih _ (by omega) (by omega))

/-- Kurkov's conjecture, for every `f` that inverts the Gray code. -/
theorem kurkov (f : ℕ → ℕ) (hf : ∀ n, A003188 (f n) = n) (n : ℕ) (hn : 0 < n) :
    f n = f (A053645 (A063946 n)) + A053644 n := by
  rw [eq_invGray f hf, eq_invGray f hf]
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    simp [A053645, A063946, A053644, invGray_eq 1, invGray_zero]
  set k := Nat.log 2 n with hk
  have hlo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hhi : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hk1 : 1 ≤ k := by
    by_contra h0; have : k = 0 := by omega
    rw [this] at hhi; omega
  set r := n - 2 ^ k
  set h := 2 ^ (k - 1)
  have hr : r < 2 ^ k := by rw [pow_succ] at hhi; omega
  have hpk : 2 ^ k = 2 * h := by
    rw [← pow_succ']; congr 1; omega
  have hh : h < 2 ^ k := by omega
  have hn' : n = 2 ^ k ^^^ r := by rw [two_pow_xor hr]; omega
  set m := r ^^^ h
  have hm : m < 2 ^ k := Nat.xor_lt_two_pow hr hh
  have h63 : A063946 n = 2 ^ k + m := by
    simp only [A063946, show ¬ n < 2 by omega, ↓reduceIte]
    rw [← hk, hn', Nat.xor_assoc, two_pow_xor hm]
  have hlog : Nat.log 2 (2 ^ k + m) = k :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  have h45 : A053645 (A063946 n) = m := by rw [A053645, h63, hlog]; omega
  have h44 : A053644 n = 2 ^ k := by simp [A053644, show n ≠ 0 by omega, hk]
  have hgk : invGray (2 ^ k) = 2 ^ k ^^^ invGray h := by
    rw [invGray_eq, hpk, Nat.mul_div_cancel_left _ (by norm_num)]
  have hgm : invGray r ^^^ invGray h < 2 ^ k := invGray_xor r h ▸ invGray_lt hm
  rw [h45, h44, hn', invGray_xor, hgk, invGray_xor r h, Nat.add_comm, ← two_pow_xor hgm]
  ac_rfl

/-- The same statement for the inverse Gray code itself. -/
theorem kurkov_invGray (n : ℕ) (hn : 0 < n) :
    invGray n = invGray (A053645 (A063946 n)) + A053644 n :=
  kurkov invGray A003188_invGray n hn

end A006068

#print axioms A006068.kurkov
