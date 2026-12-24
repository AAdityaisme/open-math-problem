-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
OEIS A307433 (Rémy Sigrist, 2019): Pascal's triangle in which a sum that is not a power of 2 is
replaced by 1. The entry says: "Apparently, for any k > 0, the value 2^k first occurs on row
A206332(k)." This file proves it for every k > 0 (`Pow2Pascal.conjecture`).
-/
import Mathlib

namespace Pow2Pascal

open Classical in
/-- The triangle A307433: `T n k` for `0 ≤ k ≤ n`. The edges are 1; an inner entry is the sum of the
two entries above it if that sum is a power of 2, and 1 otherwise. Values with `k > n` are junk. -/
noncomputable def T : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | n + 1, k + 1 =>
    if k = n then 1
    else if ∃ e, T n k + T n (k + 1) = 2 ^ e then T n k + T n (k + 1) else 1

/-- A092754 by its defining recursion: a(1) = 1, a(2n) = 2a(n) + 1, a(2n+1) = 2a(n) + 2.
The value at 0 is a placeholder. -/
def A092754 (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else 2 * A092754 (n / 2) + 1 + n % 2
termination_by n
decreasing_by omega

/-- A206332, "Complement of A092754": the `k`-th (from `k = 1`) positive integer that is not a term
of A092754. -/
noncomputable def A206332 (k : ℕ) : ℕ :=
  Nat.nth (fun m => 1 ≤ m ∧ ∀ n, 1 ≤ n → A092754 n ≠ m) (k - 1)

/-! ### The block structure of the triangle -/

theorem T_left (n : ℕ) : T n 0 = 1 := by cases n <;> simp [T]

theorem T_diag (n : ℕ) : T n n = 1 := by cases n <;> simp [T]

theorem T_same {n k v : ℕ} (hk : k < n) (h1 : T n k = 2 ^ v) (h2 : T n (k + 1) = 2 ^ v) :
    T (n + 1) (k + 1) = 2 ^ (v + 1) := by
  have hs : (2 : ℕ) ^ v + 2 ^ v = 2 ^ (v + 1) := by ring
  rw [T, ite_eq_right hk.ne, h1, h2, hs, ite_eq_left ⟨_, rfl⟩]

theorem one_add_not_pow (r e : ℕ) : 1 + 2 ^ (r + 1) ≠ 2 ^ e := by
  intro h
  cases e with
  | zero => simp at h
  | succ e => rw [pow_succ, pow_succ] at h; omega

theorem T_reset {n k r : ℕ} (h : T n k + T n (k + 1) = 1 + 2 ^ (r + 1)) :
    T (n + 1) (k + 1) = 1 := by
  rw [T, h]
  split_ifs with _ h2
  · rfl
  · exact absurd h2.choose_spec (one_add_not_pow r _)
  · rfl

theorem T_congr {n k n' k' : ℕ} (hk : k < n) (hk' : k' < n') (h1 : T n k = T n' k')
    (h2 : T n (k + 1) = T n' (k' + 1)) : T (n + 1) (k + 1) = T (n' + 1) (k' + 1) := by
  rw [T, T, ite_eq_right hk.ne, ite_eq_right hk'.ne, h1, h2]

/-- If row `N - 1` is all ones, then row `N + r` (`r < N`) is a copy of row `r`, then the constant
`2^(r+1)`, then another copy of row `r`. -/
theorem block {N : ℕ} (hN : 0 < N) (ones : ∀ j < N, T (N - 1) j = 1) (r : ℕ) (hr : r < N) :
    (∀ j ≤ r, T (N + r) j = T r j) ∧
    (∀ j, r < j → j < N → T (N + r) j = 2 ^ (r + 1)) ∧
    (∀ j ≤ r, T (N + r) (N + j) = T r j) := by
  induction r with
  | zero =>
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ones
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      obtain rfl : j = 0 := by omega
      simp [T]
    · intro j h0 hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact T_same (v := 0) (by omega) (ones i (by omega)) (ones (i + 1) hj)
    · intro j hj
      obtain rfl : j = 0 := by omega
      simpa [T_left] using T_diag (M + 1)
  | succ r ih =>
    obtain ⟨hL, hM, hR⟩ := ih (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · simp [T_left]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rcases Nat.lt_or_ge i r with hi | hi
      · exact T_congr (n := N + r) (by omega) hi (hL i (by omega)) (hL (i + 1) (by omega))
      · obtain rfl : i = r := by omega
        rw [T_diag]
        apply T_reset (r := i) (n := N + i)
        rw [hL i le_rfl, T_diag, hM (i + 1) (by omega) hr]
    · intro j h0 hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact T_same (n := N + r) (by omega) (hM i (by omega) (by omega)) (hM (i + 1) (by omega) hj)
    · intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · rw [T_left]
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        apply T_reset (r := r) (n := M + 1 + r) (k := M)
        have := hR 0 (by omega)
        rw [add_zero, T_left] at this
        rw [hM M (by omega) (by omega), this, add_comm]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rcases Nat.lt_or_ge i r with hi | hi
      · exact T_congr (n := N + r) (k := N + i) (by omega) hi (hR i (by omega))
          (hR (i + 1) (by omega))
      · obtain rfl : i = r := by omega
        exact (T_diag (N + (i + 1))).trans (T_diag (i + 1)).symm

/-- Row `2^L - 1` is all ones. -/
theorem ones (L : ℕ) : ∀ j < 2 ^ L, T (2 ^ L - 1) j = 1 := by
  induction L with
  | zero => intro j hj; obtain rfl : j = 0 := by simpa using hj
            simp [T]
  | succ L ih =>
    intro j hj
    have hp : 0 < 2 ^ L := by positivity
    obtain ⟨hL, -, hR⟩ := block hp ih (2 ^ L - 1) (by omega)
    have e : 2 ^ (L + 1) - 1 = 2 ^ L + (2 ^ L - 1) := by rw [pow_succ]; omega
    rw [pow_succ] at hj
    rw [e]
    rcases Nat.lt_or_ge j (2 ^ L) with h | h
    · rw [hL j (by omega), ih j h]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hR i (by omega), ih i (by omega)]

/-! ### A206332 in closed form -/

theorem A092754_closed (n : ℕ) (hn : 1 ≤ n) : A092754 n + 1 = n + 2 ^ Nat.log 2 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [A092754]
    split_ifs with h
    · obtain rfl : n = 1 := by omega
      simp
    · have := ih (n / 2) (by omega) (by omega)
      rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega : 2 ≤ n), pow_succ]
      omega

/-- The closed form of A206332 with the index shifted to start at 0. -/
def g (i : ℕ) : ℕ := i + 2 * 2 ^ Nat.log 2 (i + 1)

theorem g_strictMono : StrictMono g := by
  intro a b h
  have : 2 ^ Nat.log 2 (a + 1) ≤ 2 ^ Nat.log 2 (b + 1) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.log_mono_right (by omega))
  simp only [g]; omega

theorem mem_iff (m : ℕ) :
    (1 ≤ m ∧ ∀ n, 1 ≤ n → A092754 n ≠ m) ↔ m ∈ Set.range g := by
  constructor
  · rintro ⟨h1, h⟩
    obtain ⟨L, hL⟩ : ∃ L, Nat.log 2 (m + 1) = L + 1 :=
      ⟨Nat.log 2 (m + 1) - 1, by have := Nat.log_pos (b := 2) (by norm_num) (by omega : 2 ≤ m + 1); omega⟩
    have lo : 2 ^ (L + 1) ≤ m + 1 := hL ▸ Nat.pow_log_le_self 2 (by omega)
    have hi : m + 1 < 2 ^ (L + 1 + 1) := hL ▸ Nat.lt_pow_succ_log_self (by norm_num) _
    rw [pow_succ] at lo hi
    rw [pow_succ] at hi
    by_cases hc : m + 1 < 2 ^ L + 2 * 2 ^ L
    · exfalso
      apply h (m + 1 - 2 ^ L) (by omega)
      have hl : Nat.log 2 (m + 1 - 2 ^ L) = L :=
        Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
      have := A092754_closed (m + 1 - 2 ^ L) (by omega)
      rw [hl] at this
      omega
    · refine ⟨m - 2 * 2 ^ L, ?_⟩
      have hl : Nat.log 2 (m - 2 * 2 ^ L + 1) = L :=
        Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
      simp only [g, hl]
      omega
  · rintro ⟨i, rfl⟩
    have a1 : 2 ^ Nat.log 2 (i + 1) ≤ i + 1 := Nat.pow_log_le_self 2 (by omega)
    have a2 : i + 1 < 2 ^ (Nat.log 2 (i + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    refine ⟨by simp only [g]; omega, fun n hn he => ?_⟩
    have b1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have b2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have c := A092754_closed n hn
    simp only [g] at he
    rcases Nat.lt_trichotomy (Nat.log 2 n) (Nat.log 2 (i + 1) + 1) with h | h | h
    · have : 2 ^ (Nat.log 2 n) ≤ 2 ^ Nat.log 2 (i + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at b2
      omega
    · rw [h, pow_succ] at b1 b2 c
      rw [pow_succ] at a2
      omega
    · have : 2 ^ (Nat.log 2 (i + 1) + 1 + 1) ≤ 2 ^ Nat.log 2 n :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ, pow_succ] at this
      rw [pow_succ] at a2
      omega

/-- A206332(k) = k - 1 + 2·2^⌊log₂ k⌋, derived here from the literal definition. -/
theorem A206332_closed (k : ℕ) (hk : 0 < k) :
    A206332 k = k - 1 + 2 * 2 ^ Nat.log 2 k := by
  have h := Nat.nth_comp_of_strictMono (p := fun m => 1 ≤ m ∧ ∀ n, 1 ≤ n → A092754 n ≠ m)
    (n := k - 1) g_strictMono (fun m hm => (mem_iff m).1 hm) (fun hf => by
      exfalso
      refine Set.infinite_range_of_injective g_strictMono.injective (hf.subset ?_)
      intro m hm
      exact (mem_iff m).2 hm)
  have ht : (fun i => 1 ≤ g i ∧ ∀ n, 1 ≤ n → A092754 n ≠ g i) = fun _ => True := by
    funext i
    exact eq_true ((mem_iff (g i)).2 ⟨i, rfl⟩)
  rw [ht, Nat.nth_true] at h
  rw [A206332, ← h, g, Nat.sub_add_cancel hk]

/-! ### The conjecture -/

theorem occurs (k : ℕ) (hk : 0 < k) : ∃ j ≤ A206332 k, T (A206332 k) j = 2 ^ k := by
  have a1 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have e : A206332 k = 2 ^ (Nat.log 2 k + 1) + (k - 1) := by
    rw [A206332_closed k hk, pow_succ]; ring
  obtain ⟨-, hM, -⟩ := block (by positivity) (ones (Nat.log 2 k + 1)) (k - 1) (by omega)
  refine ⟨k, by omega, ?_⟩
  rw [e, hM k (by omega) a1, Nat.sub_add_cancel hk]

theorem not_before (k : ℕ) (hk : 0 < k) (n : ℕ) :
    ∀ j ≤ n, T n j = 2 ^ k → A206332 k ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj h
    have h1 : (1 : ℕ) ≠ 2 ^ k := (Nat.one_lt_two_pow hk.ne').ne
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd h (by simpa [T] using h1)
    have lo : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
    have hi : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hp : 0 < 2 ^ Nat.log 2 n := by positivity
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le lo
    rw [pow_succ] at hi
    obtain ⟨hL, hM, hR⟩ := block hp (ones (Nat.log 2 n)) r (by omega)
    rw [← hr] at hL hM hR
    rcases Nat.lt_or_ge r j with h2 | h2
    · rcases Nat.lt_or_ge j (2 ^ Nat.log 2 n) with h3 | h3
      · rw [hM j h2 h3] at h
        have hk' : r + 1 = k := Nat.pow_right_injective le_rfl h
        have : 2 ^ (Nat.log 2 k + 1) ≤ 2 ^ Nat.log 2 n :=
          Nat.pow_le_pow_right (by norm_num) (Nat.log_lt_of_lt_pow hk.ne' (by omega))
        rw [pow_succ] at this
        rw [A206332_closed k hk]
        omega
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h3
        rw [hR i (by omega)] at h
        exact (ih r (by omega) i (by omega) h).trans (by omega)
    · rw [hL j h2] at h
      exact (ih r (by omega) j h2 h).trans (by omega)

/-- A307433, Sigrist's comment: for every `k > 0`, the first row of the triangle that contains the
value `2^k` is row A206332(k). -/
theorem conjecture (k : ℕ) (hk : 0 < k) :
    IsLeast {n | ∃ j ≤ n, T n j = 2 ^ k} (A206332 k) :=
  ⟨occurs k hk, fun n ⟨j, hj, h⟩ => not_before k hk n j hj h⟩

end Pow2Pascal

#print axioms Pow2Pascal.conjecture
#print axioms Pow2Pascal.block
#print axioms Pow2Pascal.ones
#print axioms Pow2Pascal.A206332_closed
