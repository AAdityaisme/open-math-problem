-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
OEIS A073720 (Benoit Cloitre, 2002).

  "Let b(1) = 1, b(k+1) = b(k) - k*trunc(k/b(k)+1), where trunc(x) = floor(x) if x >= 0,
   trunc(x) = ceiling(x) otherwise. Sequence a(n) gives the successive absolute values
   taken by b(k)."
  "It appears that for n>1 a(n)=( 47*5^(n-2)-3 )/4 and if 2*a(n-1)+1 < k < 2*a(n)+1, then
   b(k)= -a(n), if k = 2*a(n)+1 b(k)= +a(n)."
  "Empirical g.f.: -x*(3*x^2-5*x-1) / ((x-1)*(5*x-1))." (Colin Barker, 2013)

Index 0 of every sequence is a junk value.
-/
import Mathlib

namespace TruncNestedWalk

/-- Truncation towards zero, exactly as in the entry. -/
def trunc (x : ℚ) : ℤ := if 0 ≤ x then ⌊x⌋ else ⌈x⌉

/-- `b(1) = 1`, `b(k+1) = b(k) - k * trunc(k / b(k) + 1)`. -/
def b : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => b (k + 1) - ((k + 1 : ℕ) : ℤ) * trunc (((k + 1 : ℕ) : ℚ) / (b (k + 1) : ℚ) + 1)

/-- `pos n` is the index at which the `n`-th distinct value of `|b|` first appears. -/
noncomputable def pos : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => sInf {k | pos (n + 1) < k ∧ ∀ j, 1 ≤ j → j < k → |b j| ≠ |b k|}

/-- The successive absolute values taken by `b(k)`, in order of first appearance. -/
noncomputable def a (n : ℕ) : ℤ := |b (pos n)|

/-- Closed form, indexed so that `c n = a (n + 2)`. -/
def c : ℕ → ℕ
  | 0 => 11
  | n + 1 => 5 * c n + 3

lemma c_closed (n : ℕ) : 4 * c n + 3 = 47 * 5 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [c, pow_succ]; omega

lemma c_ge (n : ℕ) : 11 ≤ c n := by
  induction n with
  | zero => simp [c]
  | succ n ih => simp only [c]; omega

lemma c_lt (n : ℕ) : c n < c (n + 1) := by simp only [c]; omega

lemma c_mono : StrictMono c := strictMono_nat_of_lt_succ c_lt

lemma b_succ (k : ℕ) (hk : 1 ≤ k) :
    b (k + 1) = b k - (k : ℤ) * trunc ((k : ℚ) / (b k : ℚ) + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

lemma trunc_flat (m k : ℕ) (hm : 0 < m) (hk1 : 1 ≤ k) (hk : k < 2 * m) :
    trunc ((k : ℚ) / ((-(m : ℤ) : ℤ) : ℚ) + 1) = 0 := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hk1' : (0 : ℚ) < k := by exact_mod_cast hk1
  have hk' : (k : ℚ) < 2 * m := by exact_mod_cast hk
  have e : (k : ℚ) / ((-(m : ℤ) : ℤ) : ℚ) + 1 = 1 - k / m := by
    push_cast; rw [div_neg]; ring
  have h1 : (k : ℚ) / m < 2 := by rw [div_lt_iff₀ hm']; linarith
  have h2 : (0 : ℚ) < k / m := by positivity
  rw [e, trunc]
  split_ifs with h
  · rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
  · rw [Int.ceil_eq_iff]; constructor <;> push_cast <;> linarith

lemma trunc_flip (m : ℕ) (hm : 0 < m) :
    trunc (((2 * m : ℕ) : ℚ) / ((-(m : ℤ) : ℤ) : ℚ) + 1) = -1 := by
  have hm' : (m : ℚ) ≠ 0 := by positivity
  have e : ((2 * m : ℕ) : ℚ) / ((-(m : ℤ) : ℤ) : ℚ) + 1 = ((-1 : ℤ) : ℚ) := by
    push_cast; field_simp; norm_num
  rw [e, trunc]; norm_num

lemma trunc_jump (m : ℕ) (hm : 1 < m) :
    trunc (((2 * m + 1 : ℕ) : ℚ) / ((m : ℤ) : ℚ) + 1) = 3 := by
  have hm' : (1 : ℚ) < m := by exact_mod_cast hm
  have hm0 : (0 : ℚ) < m := by linarith
  have e : ((2 * m + 1 : ℕ) : ℚ) / ((m : ℤ) : ℚ) + 1 = 3 + 1 / m := by
    push_cast; field_simp; ring
  have h1 : (1 : ℚ) / m < 1 := by rw [div_lt_one hm0]; exact hm'
  have h2 : (0 : ℚ) < 1 / m := by positivity
  rw [e, trunc, ite_eq_left (by linarith), Int.floor_eq_iff]
  constructor <;> push_cast <;> linarith

/-- One block: once `b` drops to `-m` at an index at most `2m`, it stays there up to index `2m`
and flips to `+m` at `2m+1`. -/
lemma block (m s : ℕ) (hm : 0 < m) (hs : 1 ≤ s) (hs2 : s ≤ 2 * m) (h : b s = -(m : ℤ)) :
    (∀ k, s ≤ k → k ≤ 2 * m → b k = -(m : ℤ)) ∧ b (2 * m + 1) = m := by
  have flat : ∀ k, s ≤ k → k ≤ 2 * m → b k = -(m : ℤ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; exact h
    | succ k hk ih =>
      intro hk2
      rw [b_succ k (by omega), ih (by omega), trunc_flat m k hm (by omega) (by omega)]
      simp
  refine ⟨flat, ?_⟩
  rw [b_succ (2 * m) (by omega), flat (2 * m) hs2 le_rfl, trunc_flip m hm]
  push_cast; ring

lemma b_small : b 1 = 1 ∧ b 2 = -1 ∧ b 3 = 1 ∧ b 4 = -11 := by
  have h1 : b 1 = 1 := rfl
  have h2 : b 2 = -1 := by
    rw [b_succ 1 le_rfl, h1]; norm_num [trunc]
  have h3 : b 3 = 1 := by
    rw [b_succ 2 (by omega), h2]; norm_num [trunc]
  refine ⟨h1, h2, h3, ?_⟩
  rw [b_succ 3 (by omega), h3]; norm_num [trunc]

/-- First index of the block with value `-c n`. -/
def start : ℕ → ℕ
  | 0 => 4
  | n + 1 => 2 * c n + 2

lemma start_le (n : ℕ) : 1 ≤ start n ∧ start n ≤ 2 * c n := by
  cases n with
  | zero => simp [start, c]
  | succ n => have := c_ge n; simp only [start, c]; omega

lemma b_start (n : ℕ) : b (start n) = -(c n : ℤ) := by
  induction n with
  | zero => simpa [start, c] using b_small.2.2.2
  | succ n ih =>
    have hc := c_ge n
    have h := (block (c n) (start n) (by omega) (start_le n).1 (start_le n).2 ih).2
    change b (2 * c n + 1 + 1) = _
    rw [b_succ _ (by omega), h, trunc_jump (c n) (by omega)]
    simp only [c]; push_cast; ring

lemma b_block (n : ℕ) :
    (∀ k, start n ≤ k → k ≤ 2 * c n → b k = -(c n : ℤ)) ∧ b (2 * c n + 1) = c n :=
  block (c n) (start n) (by have := c_ge n; omega) (start_le n).1 (start_le n).2 (b_start n)

/-- Every absolute value before block `n` is smaller than `c n`. -/
lemma abs_lt_of_lt_start (n : ℕ) : ∀ j, 1 ≤ j → j < start n → |b j| < c n := by
  induction n with
  | zero =>
    intro j h1 h2
    obtain ⟨e1, e2, e3, -⟩ := b_small
    have : j = 1 ∨ j = 2 ∨ j = 3 := by simp only [start] at h2; omega
    rcases this with rfl | rfl | rfl <;> simp [e1, e2, e3, c]
  | succ n ih =>
    intro j h1 h2
    have hlt : (c n : ℤ) < c (n + 1) := by exact_mod_cast c_lt n
    by_cases h : j < start n
    · exact (ih j h1 h).trans hlt
    · simp only [start] at h2
      by_cases h3 : j ≤ 2 * c n
      · rw [(b_block n).1 j (by omega) h3, abs_neg, Nat.abs_cast]; exact hlt
      · obtain rfl : j = 2 * c n + 1 := by omega
        rw [(b_block n).2, Nat.abs_cast]; exact hlt

lemma start_lt (n : ℕ) : start n < start (n + 1) := by
  have := (start_le n).2
  change start n < 2 * c n + 2
  omega

lemma pos_eq (n : ℕ) : pos (n + 2) = start n := by
  have key : ∀ n p, 1 ≤ p → p < start n →
      (∀ k, p < k → k < start n → ∃ j, 1 ≤ j ∧ j < k ∧ |b j| = |b k|) →
      sInf {k | p < k ∧ ∀ j, 1 ≤ j → j < k → |b j| ≠ |b k|} = start n := by
    intro n p hp hps hrep
    have hmem : start n ∈ {k | p < k ∧ ∀ j, 1 ≤ j → j < k → |b j| ≠ |b k|} := by
      refine ⟨hps, fun j h1 h2 => ?_⟩
      rw [b_start n, abs_neg, Nat.abs_cast]
      exact (abs_lt_of_lt_start n j h1 h2).ne
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
    rintro k ⟨hk1, hk2⟩
    by_contra hlt
    obtain ⟨j, h1, h2, h3⟩ := hrep k hk1 (by omega)
    exact hk2 j h1 h2 h3
  induction n with
  | zero =>
    refine key 0 1 le_rfl (by simp [start]) ?_
    intro k h1 h2
    obtain ⟨e1, e2, e3, -⟩ := b_small
    have : k = 2 ∨ k = 3 := by simp only [start] at h2; omega
    refine ⟨1, le_rfl, h1, ?_⟩
    rcases this with rfl | rfl <;> simp [e1, e2, e3]
  | succ n ih =>
    change sInf {k | pos (n + 2) < k ∧ _} = _
    rw [ih]
    refine key (n + 1) (start n) (start_le n).1 (start_lt n) ?_
    intro k h1 h2
    refine ⟨start n, (start_le n).1, h1, ?_⟩
    simp only [start] at h2
    rw [b_start n]
    by_cases h3 : k ≤ 2 * c n
    · rw [(b_block n).1 k (by omega) h3]
    · obtain rfl : k = 2 * c n + 1 := by omega
      rw [(b_block n).2, abs_neg]

lemma a_one : a 1 = 1 := by
  change |b 1| = 1
  rw [b_small.1]; rfl

lemma a_eq (n : ℕ) : a (n + 2) = c n := by
  rw [a, pos_eq, b_start, abs_neg, Nat.abs_cast]

/-- Cloitre, first half: `a(n) = (47*5^(n-2) - 3)/4` for `n > 1` (an exact quotient). -/
theorem a_closed_form (n : ℕ) (hn : 1 < n) :
    a n = (47 * 5 ^ (n - 2) - 3) / 4 ∧ (4 : ℤ) ∣ 47 * 5 ^ (n - 2) - 3 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : (4 * c n + 3 : ℤ) = 47 * 5 ^ n := by exact_mod_cast c_closed n
  rw [show n + (1 + 1) = n + 2 from rfl, a_eq, Nat.add_sub_cancel]
  omega

/-- Cloitre, second half: the full description of `b(k)`. -/
theorem b_description (n : ℕ) (hn : 1 < n) (k : ℕ) :
    (2 * a (n - 1) + 1 < k → (k : ℤ) < 2 * a n + 1 → b k = -a n) ∧
    ((k : ℤ) = 2 * a n + 1 → b k = a n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show n + (1 + 1) = n + 2 from rfl, a_eq]
  refine ⟨fun h1 h2 => (b_block n).1 k ?_ (by omega), fun h => ?_⟩
  · cases n with
    | zero =>
      rw [show 0 + 2 - 1 = 1 from rfl, a_one] at h1
      simp only [start]; omega
    | succ n =>
      rw [show n + 1 + 2 - 1 = n + 2 from rfl, a_eq] at h1
      simp only [start]; omega
  · obtain rfl : k = 2 * c n + 1 := by omega
    exact (b_block n).2

/-- Nothing is missed: every `|b(k)|`, `k ≥ 1`, is some `a(n)`, and `a` is strictly increasing. -/
theorem a_enumerates :
    (∀ k, 1 ≤ k → ∃ n, 1 ≤ n ∧ |b k| = a n) ∧ ∀ n, 1 ≤ n → a n < a (n + 1) := by
  constructor
  · have H : ∀ n k, 1 ≤ k → k < start n → ∃ n, 1 ≤ n ∧ |b k| = a n := by
      intro n
      induction n with
      | zero =>
        intro k h1 h2
        obtain ⟨e1, e2, e3, -⟩ := b_small
        have : k = 1 ∨ k = 2 ∨ k = 3 := by simp only [start] at h2; omega
        refine ⟨1, le_rfl, ?_⟩
        rw [a_one]
        rcases this with rfl | rfl | rfl <;> simp [e1, e2, e3]
      | succ n ih =>
        intro k h1 h2
        by_cases h : k < start n
        · exact ih k h1 h
        · refine ⟨n + 2, by omega, ?_⟩
          rw [a_eq]
          simp only [start] at h2
          by_cases h3 : k ≤ 2 * c n
          · rw [(b_block n).1 k (by omega) h3, abs_neg, Nat.abs_cast]
          · obtain rfl : k = 2 * c n + 1 := by omega
            rw [(b_block n).2, Nat.abs_cast]
    intro k hk
    have hs : StrictMono start := strictMono_nat_of_lt_succ start_lt
    exact H (k + 1) k hk (lt_of_lt_of_le (Nat.lt_succ_self k) (hs.id_le _))
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    cases n with
    | zero => rw [show 0 + 1 + 1 = 0 + 2 from rfl, a_eq, a_one]; simp [c]
    | succ n =>
      rw [show n + 1 + 1 + 1 = (n + 1) + 2 from rfl, show n + 1 + 1 = n + 2 from rfl, a_eq, a_eq]
      exact_mod_cast c_lt n

open PowerSeries in
/-- Barker's empirical generating function, with offset 1 and denominators cleared. -/
theorem barker_gf :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else a n) * ((X - 1) * (5 * X - 1)) =
      -X * (3 * X ^ 2 - 5 * X - 1) := by
  set A : PowerSeries ℤ := PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else a n with hA
  have e1 : A * ((X - 1) * (5 * X - 1)) = A - (6 : ℤ) • (A * X) + (5 : ℤ) • (A * X * X) := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have e2 : (-X * (3 * X ^ 2 - 5 * X - 1) : PowerSeries ℤ) =
      X ^ 1 + (5 : ℤ) • X ^ 2 - (3 : ℤ) • X ^ 3 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [e1, e2]
  ext n
  match n with
  | 0 => simp [hA]
  | 1 => simp [hA, coeff_X_pow, coeff_X, coeff_succ_mul_X, a_one]
  | 2 =>
    have : a 2 = 11 := by rw [show 2 = 0 + 2 from rfl, a_eq]; rfl
    simp [hA, coeff_X_pow, coeff_X, coeff_succ_mul_X, a_one, this]
  | 3 =>
    have h2 : a 2 = 11 := by rw [show 2 = 0 + 2 from rfl, a_eq]; rfl
    have h3 : a 3 = 58 := by rw [show 3 = 1 + 2 from rfl, a_eq]; rfl
    simp [hA, coeff_X_pow, coeff_X, coeff_succ_mul_X, a_one, h2, h3]
  | n + 4 =>
    have h2 : a (n + 2) = c n := a_eq n
    have h3 : a (n + 3) = c (n + 1) := a_eq (n + 1)
    have h4 : a (n + 4) = c (n + 2) := a_eq (n + 2)
    simp [hA, coeff_X_pow, coeff_X, coeff_succ_mul_X, h2, h3, h4]
    simp only [c]; push_cast; ring

end TruncNestedWalk

#print axioms TruncNestedWalk.a_closed_form
#print axioms TruncNestedWalk.b_description
#print axioms TruncNestedWalk.a_enumerates
#print axioms TruncNestedWalk.barker_gf
