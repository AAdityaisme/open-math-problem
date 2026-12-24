-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
OEIS A309252: "a(n) is the least number not in the sequence so far and whose absolute difference
from a(n-1) is not in the sequence so far, with a(1) = 1 and a(2) = 2."
Conjecture (Robert Israel, Dec 31 2025): "It appears that a(n+1) = a(n) + 3 unless n = 1 or
7 * 2^k - 3 for some k >= 0."  Main theorem: `A309252.conjecture`.
-/
import Mathlib

namespace A309252

/-- Literal greedy definition with offset 1; `a 0 = 0` is a placeholder that is never consulted.
The absolute difference is taken in `ℤ`. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 => sInf {k : ℕ |
      (∀ i : Fin (n + 3), 1 ≤ i.1 → a i.1 ≠ k) ∧
      (∀ i : Fin (n + 3), 1 ≤ i.1 → (a i.1 : ℤ) ≠ |(k : ℤ) - (a (n + 2) : ℤ)|)}
decreasing_by all_goals omega

/-- `Seen n x`: the number `x` is one of `a 1, …, a n`. -/
def Seen (n x : ℕ) : Prop := ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = x

/-- The numbers allowed as `a (n + 1)`. -/
def Allowed (n : ℕ) : Set ℕ :=
  {k | (∀ i, 1 ≤ i → i ≤ n → a i ≠ k) ∧
       (∀ i, 1 ≤ i → i ≤ n → (a i : ℤ) ≠ |(k : ℤ) - (a n : ℤ)|)}

theorem a_one : a 1 = 1 := by simp [a]

theorem a_two : a 2 = 2 := by simp [a]

theorem a_succ (n : ℕ) (hn : 2 ≤ n) : a (n + 1) = sInf (Allowed n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 + 1 = m + 3 from rfl, a]
  congr 1
  ext k
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i hi hin => h1 ⟨i, by omega⟩ hi, fun i hi hin => h2 ⟨i, by omega⟩ hi⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i hi => h1 i.1 hi (by omega), fun i hi => h2 i.1 hi (by omega)⟩

theorem mem_allowed (n k : ℕ) :
    k ∈ Allowed n ↔ ¬ Seen n k ∧ ¬ Seen n ((k : ℤ) - (a n : ℤ)).natAbs := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun ⟨i, hi, hin, h⟩ => h1 i hi hin h, fun ⟨i, hi, hin, h⟩ => h2 i hi hin ?_⟩
    rw [h, Int.natCast_natAbs]
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi hin h => h1 ⟨i, hi, hin, h⟩, fun i hi hin h => h2 ⟨i, hi, hin, ?_⟩⟩
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h

theorem seen_succ (n x : ℕ) : Seen (n + 1) x ↔ Seen n x ∨ x = a (n + 1) := by
  constructor
  · rintro ⟨i, hi, hin, h⟩
    rcases Nat.lt_or_ge n i with h' | h'
    · right; rw [← h]; congr 1; omega
    · exact Or.inl ⟨i, hi, h', h⟩
  · rintro (⟨i, hi, hin, h⟩ | h)
    · exact ⟨i, hi, by omega, h⟩
    · exact ⟨n + 1, by omega, le_rfl, h.symm⟩

/-- State after `n` terms, in the block ending at index `M - 3`. The terms so far are exactly the
numbers `≡ 2M (mod 3)` up to `a n` and the numbers `≡ M (mod 3)` up to `M - 6`. -/
structure Inv (M n : ℕ) : Prop where
  mod : M % 3 ≠ 0
  seven : 7 ≤ M
  lo : M ≤ 2 * n + 4
  hi : n + 3 ≤ M
  val : a n + M = 3 * n + 3
  seen : ∀ x, Seen n x ↔ (x ≤ a n ∧ x % 3 = 2 * M % 3) ∨ (x + 6 ≤ M ∧ x % 3 = M % 3)

theorem inv_two : Inv 7 2 := by
  refine ⟨by decide, le_rfl, by omega, by omega, by rw [a_two], fun x => ?_⟩
  rw [seen_succ 1, seen_succ 0, a_one, a_two]
  have : ¬ Seen 0 x := by rintro ⟨i, h1, h2, -⟩; omega
  simp only [this, false_or]
  omega

theorem next_eq {n v : ℕ} (hn : 2 ≤ n) (hv : v ∈ Allowed n) (hmin : ∀ k < v, k ∉ Allowed n) :
    a (n + 1) = v := by
  rw [a_succ n hn]
  refine le_antisymm (Nat.sInf_le hv) ?_
  by_contra h
  exact hmin _ (by omega) (Nat.sInf_mem ⟨v, hv⟩)

/-- Inside a block the next term is `a n + 3`. -/
theorem step_inside {M n : ℕ} (h : Inv M n) (hn : n + 3 < M) :
    a (n + 1) = a n + 3 ∧ Inv M (n + 1) := by
  obtain ⟨h0, h7, hlo, hhi, hval, hseen⟩ := h
  have key : a (n + 1) = a n + 3 := by
    refine next_eq (by omega) ?_ ?_
    · rw [mem_allowed, hseen, hseen]; omega
    · intro k hk
      rw [mem_allowed, hseen, hseen]
      rintro ⟨h1, h2⟩
      generalize hd : ((k : ℤ) - (a n : ℤ)).natAbs = d at h2
      have hd' : (k ≤ a n ∧ d + k = a n) ∨ (a n < k ∧ d + a n = k) := by omega
      clear hd hseen
      have hM : M % 3 = 1 ∨ M % 3 = 2 := by omega
      have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      have hd3 : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases hM with hM | hM
      · have h2M : 2 * M % 3 = 2 := by omega
        have ht : a n % 3 = 2 := by omega
        rw [h2M, hM] at h1 h2
        rcases hk3 with hk3 | hk3 | hk3 <;> rcases hd3 with hd3 | hd3 | hd3 <;>
          simp [hk3, hd3] at h1 h2 <;> omega
      · have h2M : 2 * M % 3 = 1 := by omega
        have ht : a n % 3 = 1 := by omega
        rw [h2M, hM] at h1 h2
        rcases hk3 with hk3 | hk3 | hk3 <;> rcases hd3 with hd3 | hd3 | hd3 <;>
          simp [hk3, hd3] at h1 h2 <;> omega
  refine ⟨key, h0, h7, by omega, by omega, by omega, fun x => ?_⟩
  rw [seen_succ, hseen, key]; omega

/-- At the end of a block the next term is `M - 3`, half of `a n`, and a block twice as long starts. -/
theorem step_end {M n : ℕ} (h : Inv M n) (hn : n + 3 = M) :
    a (n + 1) + 3 = M ∧ Inv (2 * M) (n + 1) := by
  obtain ⟨h0, h7, hlo, hhi, hval, hseen⟩ := h
  have key : a (n + 1) = M - 3 := by
    refine next_eq (by omega) ?_ ?_
    · rw [mem_allowed, hseen, hseen]; omega
    · intro k hk
      rw [mem_allowed, hseen, hseen]
      rintro ⟨h1, h2⟩
      generalize hd : ((k : ℤ) - (a n : ℤ)).natAbs = d at h2
      have hd' : (k ≤ a n ∧ d + k = a n) ∨ (a n < k ∧ d + a n = k) := by omega
      clear hd hseen
      have hM : M % 3 = 1 ∨ M % 3 = 2 := by omega
      have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      have hd3 : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases hM with hM | hM
      · have h2M : 2 * M % 3 = 2 := by omega
        have ht : a n % 3 = 2 := by omega
        rw [h2M, hM] at h1 h2
        rcases hk3 with hk3 | hk3 | hk3 <;> rcases hd3 with hd3 | hd3 | hd3 <;>
          simp [hk3, hd3] at h1 h2 <;> omega
      · have h2M : 2 * M % 3 = 1 := by omega
        have ht : a n % 3 = 1 := by omega
        rw [h2M, hM] at h1 h2
        rcases hk3 with hk3 | hk3 | hk3 <;> rcases hd3 with hd3 | hd3 | hd3 <;>
          simp [hk3, hd3] at h1 h2 <;> omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun x => ?_⟩
  rw [seen_succ, hseen, key]; omega

theorem inv_all (n : ℕ) (hn : 2 ≤ n) : ∃ k, Inv (7 * 2 ^ k) n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, inv_two⟩
  | succ n hn ih =>
    obtain ⟨k, h⟩ := ih
    rcases Nat.lt_or_ge (n + 3) (7 * 2 ^ k) with h' | h'
    · exact ⟨k, (step_inside h h').2⟩
    · refine ⟨k + 1, ?_⟩
      have := (step_end h (le_antisymm h.hi h')).2
      rwa [show 7 * 2 ^ (k + 1) = 2 * (7 * 2 ^ k) by ring]

/-- The value `M = 7 * 2^k` with `M / 2 - 2 ≤ n ≤ M - 3` is unique. -/
theorem block_unique {j k n : ℕ} (h : Inv (7 * 2 ^ k) n) (hj : n + 3 = 7 * 2 ^ j) :
    n + 3 = 7 * 2 ^ k := by
  have h1 := h.lo
  have h2 := h.hi
  rcases Nat.lt_or_ge j k with hjk | hjk
  · have : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hjk
    rw [pow_succ] at this
    omega
  · have : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hjk
    omega

/-- Sanity check on the definition: for `n ≥ 3`, `a n` really is the least allowed number
(the set is nonempty, so `sInf` is not a junk value). -/
theorem a_isLeast (n : ℕ) (hn : 2 ≤ n) : IsLeast (Allowed n) (a (n + 1)) := by
  obtain ⟨k, h⟩ := inv_all n hn
  have hne : (Allowed n).Nonempty := by
    refine ⟨a n + 7 * 2 ^ k * 3, ?_⟩
    have h1 := h.seven
    have h2 := h.val
    have h3 := h.hi
    rw [mem_allowed, h.seen, h.seen]
    omega
  rw [a_succ n hn]
  exact ⟨Nat.sInf_mem hne, fun x hx => Nat.sInf_le hx⟩

/-- **Robert Israel's conjecture on A309252**, for every `n ≥ 1`: `a (n + 1) = a n + 3` unless
`n = 1` or `n = 7 * 2^k - 3` for some `k ≥ 0`, and at those `n` it does fail. -/
theorem conjecture (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = a n + 3 ↔ ¬ (n = 1 ∨ ∃ k : ℕ, n = 7 * 2 ^ k - 3) := by
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    rw [a_one, a_two]; simp
  obtain ⟨k, h⟩ := inv_all n h2
  constructor
  · rintro hstep (h1 | ⟨j, hj⟩)
    · omega
    · have hpos : 0 < 2 ^ j := by positivity
      have hend := block_unique h (j := j) (by omega)
      have := (step_end h hend).1
      have := h.val
      have := h.hi
      have := h.seven
      omega
  · intro hne
    refine (step_inside h (lt_of_le_of_ne h.hi fun he => hne (Or.inr ⟨k, by omega⟩))).1

/-- Closed form on each block: `a n = 3n + 3 - 7 * 2^k` for `7 * 2^k / 2 - 2 ≤ n ≤ 7 * 2^k - 3`. -/
theorem closed_form (n : ℕ) (hn : 2 ≤ n) :
    ∃ k, 7 * 2 ^ k ≤ 2 * n + 4 ∧ n + 3 ≤ 7 * 2 ^ k ∧ a n + 7 * 2 ^ k = 3 * n + 3 := by
  obtain ⟨k, h⟩ := inv_all n hn
  exact ⟨k, h.lo, h.hi, h.val⟩

/-- First comment line of the entry: no term is divisible by 3. -/
theorem not_three_dvd (n : ℕ) (hn : 1 ≤ n) : a n % 3 ≠ 0 := by
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    rw [a_one]; decide
  obtain ⟨k, h⟩ := inv_all n h2
  have := h.val
  have := h.mod
  omega

end A309252

#print axioms A309252.conjecture
#print axioms A309252.a_isLeast
#print axioms A309252.closed_form
#print axioms A309252.not_three_dvd
