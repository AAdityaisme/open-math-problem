-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
A268811: the greedy sequence of positive integers with no three terms a(j), a(j+k), a(j+2k)
in geometric progression. Settles Rémy Sigrist's 2021 comment on its first occurrences.
-/
import Mathlib

namespace GpFreeAlongAp

/-- OEIS A268811 (offset 1): each term is the least positive integer such that no three terms
`a(j), a(j+k), a(j+2k)` form a geometric progression. The value at `0` is unused. -/
noncomputable def A268811 (n : ℕ) : ℕ :=
  sInf {v | 1 ≤ v ∧ ∀ k, (_ : 1 ≤ k) → (_ : 2 * k < n) →
    A268811 (n - k) ^ 2 ≠ A268811 (n - 2 * k) * v}
termination_by n
decreasing_by all_goals omega

/-- OEIS A000452 (offset 1): `a(n)` is the least integer greater than `a(n-1)` which does not form
a 3-term geometric progression with two earlier terms. The value at `0` is a sentinel. -/
noncomputable def A000452 (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else
  sInf {v | A000452 (n - 1) < v ∧ ∀ i j, (_ : 1 ≤ i) → (_ : i < j) → (_ : j < n) →
    A000452 j ^ 2 ≠ A000452 i * v}
termination_by n
decreasing_by all_goals omega

/-- OEIS A006997 (offset 0): `n` goes to the first class (numbered from `0`) in which it completes
no 3-term arithmetic progression. -/
noncomputable def A006997 (n : ℕ) : ℕ :=
  sInf {m | ∀ k, (_ : 1 ≤ k) → (_ : 2 * k ≤ n) → ¬(A006997 (n - k) = m ∧ A006997 (n - 2 * k) = m)}
termination_by n
decreasing_by all_goals omega

/-- OEIS A265316 (offset 1): the first member of the `k`-th class of the greedy partition of the
nonnegative integers into sequences without 3-term arithmetic progressions. -/
noncomputable def A265316 (k : ℕ) : ℕ := sInf {n | A006997 n + 1 = k}

/-- Closed recursion for the greedy partition (Gerver, Propp, Simpson); proved equal to `A006997` below. -/
def c : ℕ → ℕ
  | 0 => 0
  | n + 1 => (3 * c ((n + 1) / 3) + (n + 1) % 3) / 2
decreasing_by omega

theorem c_zero : c 0 = 0 := by simp [c]

theorem c_rec (n r : ℕ) (hr : r < 3) : c (3 * n + r) = (3 * c n + r) / 2 := by
  rcases Nat.eq_zero_or_pos (3 * n + r) with h | h
  · obtain ⟨rfl, rfl⟩ : n = 0 ∧ r = 0 := by omega
    simp [c]
  · obtain ⟨m, hm⟩ : ∃ m, 3 * n + r = m + 1 := ⟨3 * n + r - 1, by omega⟩
    rw [hm, c, ← hm, show (3 * n + r) / 3 = n by omega, show (3 * n + r) % 3 = r by omega]

theorem c_lift {m j p : ℕ} (hj : j < 3) (h : 3 * c m + j = 2 * p ∨ 3 * c m + j = 2 * p + 1) :
    c (3 * m + j) = p := by
  rw [c_rec m j hj]; omega

def KeyZ (n : ℕ) : Prop := ∀ p q, q ≤ p → 2 * p ≤ c n + q →
  ∃ m t, 2 * m = t + n ∧ c m = p ∧ c t = q ∧ t ≤ m ∧ (t < m ∨ c n ≤ p)

def KeyM (n : ℕ) : Prop := ∀ p q, q ≤ p → p < c n → 2 * p ≤ c n + q →
  ∃ m t, 2 * m + 1 = t + n ∧ c m = p ∧ c t = q ∧ t ≤ m ∧ (t < m ∨ p ≤ q)

def KeyP (n : ℕ) : Prop := ∀ p q, q < p → 2 * p ≤ c n + q + 1 →
  ∃ m t, 2 * m = t + n + 1 ∧ c m = p ∧ c t = q ∧ t ≤ m ∧ t < m

macro "tryKey" h:ident p:ident q:ident e:num f:num : tactic => `(tactic| (
  obtain ⟨m, t, h1, h2, h3, h4, h5⟩ := $h ((2 * $p + $e) / 3) ((2 * $q + $f) / 3)
    (by omega) (by omega)
  exact ⟨3 * m + (2 * $p + $e) % 3, 3 * t + (2 * $q + $f) % 3, by omega,
    c_lift (by omega) (by omega), c_lift (by omega) (by omega), by omega, by omega⟩))

macro "tryKeyM" h:ident p:ident q:ident e:num f:num : tactic => `(tactic| (
  obtain ⟨m, t, h1, h2, h3, h4, h5⟩ := $h ((2 * $p + $e) / 3) ((2 * $q + $f) / 3)
    (by omega) (by omega) (by omega)
  exact ⟨3 * m + (2 * $p + $e) % 3, 3 * t + (2 * $q + $f) % 3, by omega,
    c_lift (by omega) (by omega), c_lift (by omega) (by omega), by omega, by omega⟩))

macro "mod3" p:ident q:ident : tactic => `(tactic|
  rcases (by omega : $p % 3 = 0 ∨ $p % 3 = 1 ∨ $p % 3 = 2) with hp | hp | hp <;>
  rcases (by omega : $q % 3 = 0 ∨ $q % 3 = 1 ∨ $q % 3 = 2) with hq | hq | hq)

theorem step_z0 (k : ℕ) (H0 : KeyZ k) (H1 : KeyM k) (H2 : KeyP k) (p q : ℕ) :
    q ≤ p → p < c (3 * k + 0) → 2 * p ≤ c (3 * k + 0) + q →
    ∃ m t, 2 * m = t + (3 * k + 0) ∧ c m = p ∧ c t = q ∧ t ≤ m ∧ t < m := by
  have E := c_rec k 0 (by omega)
  intro h1 h2 h3
  rcases Nat.lt_or_ge q p with hqp | hqp
  · mod3 p q
    · tryKey H0 p q 0 0
    · tryKey H0 p q 0 1
    · tryKey H0 p q 1 1
    · tryKeyM H1 p q 0 1
    · tryKey H0 p q 1 1
    · tryKeyM H1 p q 0 0
    · tryKeyM H1 p q 1 1
    · tryKey H0 p q 0 0
    · tryKeyM H1 p q 1 0
  · mod3 p q
    · tryKey H0 p q 0 0
    · omega
    · omega
    · omega
    · tryKey H0 p q 1 1
    · omega
    · omega
    · omega
    · tryKeyM H1 p q 1 0

theorem step_z1 (k : ℕ) (H0 : KeyZ k) (H1 : KeyM k) (H2 : KeyP k) (p q : ℕ) :
    q ≤ p → p < c (3 * k + 1) → 2 * p ≤ c (3 * k + 1) + q →
    ∃ m t, 2 * m = t + (3 * k + 1) ∧ c m = p ∧ c t = q ∧ t ≤ m ∧ t < m := by
  have E := c_rec k 1 (by omega)
  intro h1 h2 h3
  rcases Nat.lt_or_ge q p with hqp | hqp
  · mod3 p q
    · tryKey H0 p q 1 1
    · tryKey H2 p q 0 0
    · tryKey H0 p q 1 0
    · tryKeyM H1 p q 0 0
    · tryKeyM H1 p q 0 1
    · tryKey H2 p q 1 1
    · tryKeyM H1 p q 1 0
    · tryKeyM H1 p q 1 1
    · tryKey H0 p q 0 0
  · mod3 p q
    · tryKey H0 p q 1 1
    · omega
    · omega
    · omega
    · tryKey H2 p q 1 0
    · omega
    · omega
    · omega
    · tryKey H0 p q 0 0

theorem step_z2 (k : ℕ) (H0 : KeyZ k) (H1 : KeyM k) (H2 : KeyP k) (p q : ℕ) :
    q ≤ p → p < c (3 * k + 2) → 2 * p ≤ c (3 * k + 2) + q →
    ∃ m t, 2 * m = t + (3 * k + 2) ∧ c m = p ∧ c t = q ∧ t ≤ m ∧ t < m := by
  have E := c_rec k 2 (by omega)
  intro h1 h2 h3
  rcases Nat.lt_or_ge q p with hqp | hqp
  · mod3 p q
    · tryKey H0 p q 1 0
    · tryKey H0 p q 1 1
    · tryKey H2 p q 0 0
    · tryKey H2 p q 1 1
    · tryKey H0 p q 0 0
    · tryKey H0 p q 0 1
    · tryKey H0 p q 0 0
    · tryKey H0 p q 0 1
    · tryKey H0 p q 1 1
  · mod3 p q
    · tryKey H0 p q 1 0
    · omega
    · omega
    · omega
    · tryKey H0 p q 0 0
    · omega
    · omega
    · omega
    · tryKey H0 p q 1 1

theorem step_m0 (k : ℕ) (H0 : KeyZ k) (H1 : KeyM k) (H2 : KeyP k) (p q : ℕ) :
    q ≤ p → p < c (3 * k + 0) → 2 * p ≤ c (3 * k + 0) + q →
    ∃ m t, 2 * m + 1 = t + (3 * k + 0) ∧ c m = p ∧ c t = q ∧ t ≤ m ∧ (t < m ∨ p ≤ q) := by
  have E := c_rec k 0 (by omega)
  intro h1 h2 h3
  rcases Nat.lt_or_ge q p with hqp | hqp
  · mod3 p q
    · tryKeyM H1 p q 1 0
    · tryKeyM H1 p q 1 1
    · tryKey H0 p q 0 0
    · tryKey H0 p q 1 1
    · tryKeyM H1 p q 0 0
    · tryKeyM H1 p q 0 1
    · tryKeyM H1 p q 0 0
    · tryKeyM H1 p q 0 1
    · tryKeyM H1 p q 1 1
  · mod3 p q
    · tryKeyM H1 p q 1 0
    · omega
    · omega
    · omega
    · tryKeyM H1 p q 0 0
    · omega
    · omega
    · omega
    · tryKeyM H1 p q 1 1

theorem step_m1 (k : ℕ) (H0 : KeyZ k) (H1 : KeyM k) (H2 : KeyP k) (p q : ℕ) :
    q ≤ p → p < c (3 * k + 1) → 2 * p ≤ c (3 * k + 1) + q →
    ∃ m t, 2 * m + 1 = t + (3 * k + 1) ∧ c m = p ∧ c t = q ∧ t ≤ m ∧ (t < m ∨ p ≤ q) := by
  have E := c_rec k 1 (by omega)
  intro h1 h2 h3
  rcases Nat.lt_or_ge q p with hqp | hqp
  · mod3 p q
    · tryKey H0 p q 0 0
    · tryKey H0 p q 0 1
    · tryKey H0 p q 1 1
    · tryKeyM H1 p q 0 1
    · tryKey H0 p q 1 1
    · tryKeyM H1 p q 0 0
    · tryKeyM H1 p q 1 1
    · tryKey H0 p q 0 0
    · tryKeyM H1 p q 1 0
  · mod3 p q
    · tryKey H0 p q 0 0
    · omega
    · omega
    · omega
    · tryKey H0 p q 1 1
    · omega
    · omega
    · omega
    · tryKeyM H1 p q 1 0

theorem step_m2 (k : ℕ) (H0 : KeyZ k) (H1 : KeyM k) (H2 : KeyP k) (p q : ℕ) :
    q ≤ p → p < c (3 * k + 2) → 2 * p ≤ c (3 * k + 2) + q →
    ∃ m t, 2 * m + 1 = t + (3 * k + 2) ∧ c m = p ∧ c t = q ∧ t ≤ m ∧ (t < m ∨ p ≤ q) := by
  have E := c_rec k 2 (by omega)
  intro h1 h2 h3
  rcases Nat.lt_or_ge q p with hqp | hqp
  · mod3 p q
    · tryKey H0 p q 1 1
    · tryKey H2 p q 0 0
    · tryKey H2 p q 0 1
    · tryKeyM H1 p q 0 0
    · tryKeyM H1 p q 0 1
    · tryKey H2 p q 1 1
    · tryKeyM H1 p q 1 0
    · tryKeyM H1 p q 1 1
    · tryKey H0 p q 0 0
  · mod3 p q
    · tryKey H0 p q 1 1
    · omega
    · omega
    · omega
    · tryKey H2 p q 1 0
    · omega
    · omega
    · omega
    · tryKey H0 p q 0 0

theorem step_p0 (k : ℕ) (H0 : KeyZ k) (H1 : KeyM k) (H2 : KeyP k) (p q : ℕ) :
    q < p → 2 * p ≤ c (3 * k + 0) + q + 1 →
    ∃ m t, 2 * m = t + (3 * k + 0) + 1 ∧ c m = p ∧ c t = q ∧ t ≤ m ∧ t < m := by
  have E := c_rec k 0 (by omega)
  intro h1 h2
  mod3 p q
  · tryKey H0 p q 1 1
  · tryKey H2 p q 0 0
  · tryKey H2 p q 0 1
  · tryKeyM H1 p q 0 0
  · tryKeyM H1 p q 0 1
  · tryKey H2 p q 1 1
  · tryKeyM H1 p q 1 0
  · tryKeyM H1 p q 1 1
  · tryKey H0 p q 0 0

theorem step_p1 (k : ℕ) (H0 : KeyZ k) (H1 : KeyM k) (H2 : KeyP k) (p q : ℕ) :
    q < p → 2 * p ≤ c (3 * k + 1) + q + 1 →
    ∃ m t, 2 * m = t + (3 * k + 1) + 1 ∧ c m = p ∧ c t = q ∧ t ≤ m ∧ t < m := by
  have E := c_rec k 1 (by omega)
  intro h1 h2
  mod3 p q
  · tryKey H2 p q 0 1
  · tryKey H0 p q 1 1
  · tryKey H2 p q 0 0
  · tryKey H2 p q 1 1
  · tryKey H0 p q 0 0
  · tryKey H0 p q 0 1
  · tryKey H0 p q 0 0
  · tryKey H0 p q 0 1
  · tryKey H0 p q 1 1

theorem step_p2 (k : ℕ) (H0 : KeyZ k) (H1 : KeyM k) (H2 : KeyP k) (p q : ℕ) :
    q < p → 2 * p ≤ c (3 * k + 2) + q + 1 →
    ∃ m t, 2 * m = t + (3 * k + 2) + 1 ∧ c m = p ∧ c t = q ∧ t ≤ m ∧ t < m := by
  have E := c_rec k 2 (by omega)
  intro h1 h2
  mod3 p q
  · tryKey H2 p q 0 0
  · tryKey H2 p q 0 1
  · tryKey H2 p q 1 1
  · tryKey H0 p q 0 1
  · tryKey H2 p q 1 1
  · tryKey H0 p q 0 0
  · tryKey H0 p q 1 1
  · tryKey H2 p q 0 0
  · tryKey H2 p q 0 1


theorem key (n : ℕ) : KeyZ n ∧ KeyM n ∧ KeyP n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 := c_zero
    refine ⟨fun p q h1 h2 => ⟨0, 0, ?_⟩, fun p q h1 h2 h3 => ?_, fun p q h1 h2 => ?_⟩ <;> omega
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ n = 3 * k + r := ⟨n / 3, n % 3, by omega, by omega⟩
  obtain ⟨H0, H1, H2⟩ := ih k (by omega)
  have B0 : ∀ p q, q ≤ p → p < c (3 * k + r) → 2 * p ≤ c (3 * k + r) + q →
      ∃ m t, 2 * m = t + (3 * k + r) ∧ c m = p ∧ c t = q ∧ t ≤ m ∧ t < m := by
    intro p q
    interval_cases r
    · exact step_z0 k H0 H1 H2 p q
    · exact step_z1 k H0 H1 H2 p q
    · exact step_z2 k H0 H1 H2 p q
  refine ⟨fun p q h1 h2 => ?_, fun p q => ?_, fun p q => ?_⟩
  · rcases Nat.lt_or_ge p (c (3 * k + r)) with h | h
    · obtain ⟨m, t, a, b, d, e, f⟩ := B0 p q h1 h h2
      exact ⟨m, t, a, b, d, e, Or.inl f⟩
    · exact ⟨3 * k + r, 3 * k + r, by omega, by omega, by omega, le_rfl, Or.inr h⟩
  · interval_cases r
    · exact step_m0 k H0 H1 H2 p q
    · exact step_m1 k H0 H1 H2 p q
    · exact step_m2 k H0 H1 H2 p q
  · interval_cases r
    · exact step_p0 k H0 H1 H2 p q
    · exact step_p1 k H0 H1 H2 p q
    · exact step_p2 k H0 H1 H2 p q

theorem c_apfree : ∀ y x n : ℕ, x + n = 2 * y → c x = c y → c n = c y → x = y := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
  intro x n h1 h2 h3
  rcases Nat.eq_zero_or_pos y with h0 | h0
  · omega
  have hx := c_rec (x / 3) (x % 3) (by omega)
  have hy := c_rec (y / 3) (y % 3) (by omega)
  have hn := c_rec (n / 3) (n % 3) (by omega)
  rw [show 3 * (x / 3) + x % 3 = x by omega] at hx
  rw [show 3 * (y / 3) + y % 3 = y by omega] at hy
  rw [show 3 * (n / 3) + n % 3 = n by omega] at hn
  have e : x % 3 = y % 3 ∧ n % 3 = y % 3 := by
    have fib : ∀ A r p, r < 3 → p = (3 * A + r) / 2 → (p % 3 = 0 ∧ r ≠ 2) ∨ (p % 3 = 1 ∧ r ≠ 1) ∨
        (p % 3 = 2 ∧ r ≠ 0) := by
      intro A r p hr hp
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> omega
    have fx := fib _ _ _ (by omega) hx
    have fy := fib _ _ _ (by omega) hy
    have fn := fib _ _ _ (by omega) hn
    rw [h2] at fx
    rw [h3] at fn
    have hs : (x % 3 + n % 3) % 3 = 2 * (y % 3) % 3 := by omega
    have lx : x % 3 < 3 := by omega
    have ly : y % 3 < 3 := by omega
    have ln : n % 3 < 3 := by omega
    clear hx hy hn ih h1 h2 h3 h0 fib
    generalize x % 3 = a at *
    generalize y % 3 = b at *
    generalize n % 3 = d at *
    generalize c y % 3 = e at *
    interval_cases a <;> interval_cases b <;> interval_cases d <;> omega
  have := ih (y / 3) (by omega) (x / 3) (n / 3) (by omega) (by omega) (by omega)
  omega

theorem c_surj : ∀ C, ∃ n, c n = C := by
  intro C
  induction C using Nat.strong_induction_on with
  | _ C ih =>
  rcases Nat.eq_zero_or_pos C with rfl | h
  · exact ⟨0, c_zero⟩
  obtain ⟨m, hm⟩ := ih (2 * C / 3) (by omega)
  exact ⟨3 * m + 2 * C % 3, c_lift (by omega) (by omega)⟩

theorem A006997_eq (n : ℕ) : A006997 n = c n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [A006997]
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · intro k hk h ⟨h1, h2⟩
    rw [ih _ (by omega)] at h1 h2
    have := c_apfree (n - k) (n - 2 * k) n (by omega) (by omega) (by omega)
    omega
  · intro p hp
    by_contra hlt
    obtain ⟨m, t, h1, h2, h3, h4, h5⟩ := (key n).1 p p le_rfl (by omega)
    refine hp (n - m) (by omega) (by omega) ⟨?_, ?_⟩
    · rw [ih _ (by omega), show n - (n - m) = m by omega, h2]
    · rw [ih _ (by omega), show n - 2 * (n - m) = t by omega, h3]

def T : ℕ → Prop
  | 0 => True
  | n + 1 => (n + 1) % 3 ≠ 2 ∧ T ((n + 1) / 3)
decreasing_by omega

theorem T_zero : T 0 := by simp [T]

theorem T_rec (n r : ℕ) (hr : r < 3) : T (3 * n + r) ↔ r ≠ 2 ∧ T n := by
  rcases Nat.eq_zero_or_pos (3 * n + r) with h | h
  · obtain ⟨rfl, rfl⟩ : n = 0 ∧ r = 0 := by omega
    simp [T]
  · obtain ⟨m, hm⟩ : ∃ m, 3 * n + r = m + 1 := ⟨3 * n + r - 1, by omega⟩
    rw [hm, T, ← hm, show (3 * n + r) / 3 = n by omega, show (3 * n + r) % 3 = r by omega]

theorem T_div {n : ℕ} (h : T n) : n % 3 ≠ 2 ∧ T (n / 3) := by
  have := T_rec (n / 3) (n % 3) (by omega)
  rw [show 3 * (n / 3) + n % 3 = n by omega] at this
  exact this.1 h

theorem T_apfree : ∀ b a e : ℕ, a + e = 2 * b → T a → T b → T e → a = b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro a e h ha hb he
  rcases Nat.eq_zero_or_pos b with h0 | h0
  · omega
  obtain ⟨a1, a2⟩ := T_div ha
  obtain ⟨b1, b2⟩ := T_div hb
  obtain ⟨e1, e2⟩ := T_div he
  have := ih (b / 3) (by omega) (a / 3) (e / 3) (by omega) a2 b2 e2
  omega

theorem T_decomp : ∀ e : ℕ, ∃ a s, T a ∧ T (a + s) ∧ e = a + 2 * s := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  rcases Nat.eq_zero_or_pos e with rfl | h
  · exact ⟨0, 0, T_zero, T_zero, rfl⟩
  obtain ⟨a, s, h1, h2, h3⟩ := ih (e / 3) (by omega)
  rcases (by omega : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2) with hr | hr | hr
  · refine ⟨3 * a + 0, 3 * s, (T_rec _ _ (by omega)).2 ⟨by omega, h1⟩, ?_, by omega⟩
    rw [show 3 * a + 0 + 3 * s = 3 * (a + s) + 0 by ring]
    exact (T_rec _ _ (by omega)).2 ⟨by omega, h2⟩
  · refine ⟨3 * a + 1, 3 * s, (T_rec _ _ (by omega)).2 ⟨by omega, h1⟩, ?_, by omega⟩
    rw [show 3 * a + 1 + 3 * s = 3 * (a + s) + 1 by ring]
    exact (T_rec _ _ (by omega)).2 ⟨by omega, h2⟩
  · refine ⟨3 * a + 0, 3 * s + 1, (T_rec _ _ (by omega)).2 ⟨by omega, h1⟩, ?_, by omega⟩
    rw [show 3 * a + 0 + (3 * s + 1) = 3 * (a + s) + 1 by ring]
    exact (T_rec _ _ (by omega)).2 ⟨by omega, h2⟩

def Good (v : ℕ) : Prop := v ≠ 0 ∧ ∀ p, T (v.factorization p)

theorem good_one : Good 1 := ⟨one_ne_zero, fun p => by simpa using T_zero⟩

theorem good_prime_pow {p e : ℕ} (hp : p.Prime) (he : T e) : Good (p ^ e) := by
  refine ⟨(pow_pos hp.pos e).ne', fun q => ?_⟩
  rw [hp.factorization_pow]
  by_cases h : p = q
  · subst h; simpa using he
  · rw [Finsupp.single_eq_of_ne (Ne.symm h)]; exact T_zero

theorem good_mul {a b : ℕ} (hab : a.Coprime b) (ha : Good a) (hb : Good b) : Good (a * b) := by
  refine ⟨mul_ne_zero ha.1 hb.1, fun p => ?_⟩
  rw [Nat.factorization_mul ha.1 hb.1, Finsupp.add_apply]
  by_cases h : p ∣ a ∧ p.Prime
  · have : ¬ p ∣ b := fun h' => by
      have := Nat.dvd_gcd h.1 h'
      rw [hab] at this
      exact h.2.one_lt.ne' (Nat.dvd_one.1 this)
    rw [Nat.factorization_eq_zero_of_not_dvd this]
    exact ha.2 p
  · have : a.factorization p = 0 := by
      by_cases hp : p.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd fun h' => h ⟨h', hp⟩
      · exact Nat.factorization_eq_zero_of_not_prime _ hp
    rw [this, zero_add]
    exact hb.2 p

theorem good_decomp : ∀ v : ℕ, v ≠ 0 → ∃ u s, v = u * s ^ 2 ∧ Good u ∧ Good (u * s) := by
  intro v
  induction v using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro _
    obtain ⟨a, s, h1, h2, h3⟩ := T_decomp n
    refine ⟨p ^ a, p ^ s, by rw [h3]; ring, good_prime_pow hp h1, ?_⟩
    rw [← pow_add]; exact good_prime_pow hp h2
  | zero => intro h; exact absurd rfl h
  | one => intro _; exact ⟨1, 1, rfl, good_one, good_one⟩
  | coprime a b ha hb hab iha ihb =>
    intro _
    obtain ⟨u, s, h1, h2, h3⟩ := iha (by omega)
    obtain ⟨u', s', h1', h2', h3'⟩ := ihb (by omega)
    have d1 : u * s ∣ a := ⟨s, by rw [h1]; ring⟩
    have d2 : u' * s' ∣ b := ⟨s', by rw [h1']; ring⟩
    have hc : (u * s).Coprime (u' * s') := Nat.Coprime.of_dvd d1 d2 hab
    refine ⟨u * u', s * s', by rw [h1, h1']; ring, good_mul ?_ h2 h2', ?_⟩
    · exact Nat.Coprime.of_dvd (Dvd.intro _ rfl) (Dvd.intro _ rfl) hc
    · rw [show u * u' * (s * s') = u * s * (u' * s') by ring]
      exact good_mul hc h3 h3'

theorem good_gpfree {u w v : ℕ} (hu : Good u) (hw : Good w) (hv : Good v) (h : w ^ 2 = u * v) :
    u = w := by
  refine Nat.eq_of_factorization_eq hu.1 hw.1 fun p => ?_
  have := congrArg (fun x => x.factorization p) h
  simp only [Nat.factorization_pow, Nat.factorization_mul hu.1 hv.1, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul] at this
  exact T_apfree _ _ _ this.symm (hu.2 p) (hw.2 p) (hv.2 p)

theorem not_good_decomp {v : ℕ} (h0 : v ≠ 0) (hv : ¬ Good v) :
    ∃ u s, v = u * s ^ 2 ∧ 1 ≤ u ∧ 2 ≤ s ∧ Good u ∧ Good (u * s) := by
  obtain ⟨u, s, h1, h2, h3⟩ := good_decomp v h0
  have hu := h2.1
  rcases (by omega : s = 0 ∨ s = 1 ∨ 2 ≤ s) with rfl | rfl | hs
  · simp at h1; omega
  · rw [one_pow, mul_one] at h1; rw [h1] at hv; exact absurd h2 hv
  · exact ⟨u, s, h1, by omega, hs, h2, h3⟩

theorem good_infinite : (Set.ofPred Good).Infinite := by
  refine Nat.infinite_setOfPred_prime.mono fun p hp => ?_
  have := good_prime_pow (e := 1) hp ((T_rec 0 1 (by omega)).2 ⟨by omega, T_zero⟩)
  rwa [pow_one] at this

theorem good_mod8 {v : ℕ} (hv : Good v) : v % 8 ≠ 4 := by
  intro h
  have h2 : v.factorization 2 = 2 := by
    have h1 : 2 ^ 2 ∣ v := by omega
    have h3 : ¬ 2 ^ 3 ∣ v := by omega
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hv.1] at h1 h3
    omega
  have := hv.2 2
  rw [h2] at this
  exact (T_div this).1 rfl

theorem good_of {v : ℕ} (h0 : v ≠ 0) (h1 : v % 8 ≠ 4) (h2 : ¬ 32 ∣ v) (h3 : ¬ 9 ∣ v)
    (h4 : ∀ j, ¬ (2 * j + 5) ^ 2 ∣ v) : Good v := by
  refine ⟨h0, fun p => ?_⟩
  by_cases hp : p.Prime
  swap
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact T_zero
  have t1 : T 1 := (T_rec 0 1 (by omega)).2 ⟨by omega, T_zero⟩
  have t3 : T 3 := (T_rec 1 0 (by omega)).2 ⟨by omega, t1⟩
  have t4 : T 4 := (T_rec 1 1 (by omega)).2 ⟨by omega, t1⟩
  have small : ¬ p ^ 2 ∣ v → T (v.factorization p) := by
    intro h
    rw [hp.pow_dvd_iff_le_factorization h0] at h
    rcases (by omega : v.factorization p = 0 ∨ v.factorization p = 1) with e | e <;> rw [e]
    exacts [T_zero, t1]
  by_cases p2 : p = 2
  · subst p2
    have a : ¬ 2 ^ 5 ∣ v := by simpa using h2
    have b : v.factorization 2 ≠ 2 := by
      intro e
      have x : 2 ^ 2 ∣ v := (hp.pow_dvd_iff_le_factorization h0).2 (by omega)
      have y : ¬ 2 ^ 3 ∣ v := by rw [hp.pow_dvd_iff_le_factorization h0]; omega
      omega
    rw [hp.pow_dvd_iff_le_factorization h0] at a
    rcases (by omega : v.factorization 2 = 0 ∨ v.factorization 2 = 1 ∨ v.factorization 2 = 3 ∨
      v.factorization 2 = 4) with e | e | e | e <;> rw [e]
    exacts [T_zero, t1, t3, t4]
  by_cases p3 : p = 3
  · subst p3; exact small (by simpa using h3)
  · have := hp.two_le
    have hodd := hp.eq_two_or_odd
    have := h4 ((p - 5) / 2)
    rw [show 2 * ((p - 5) / 2) + 5 = p by omega] at this
    exact small this

noncomputable instance : DecidablePred Good := Classical.decPred _

theorem A000452_eq (n : ℕ) : A000452 (n + 1) = Nat.nth Good n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hinf := good_infinite
  have hidx : ∀ i, 1 ≤ i → i ≤ n → A000452 i = Nat.nth Good (i - 1) := by
    intro i h1 h2
    have := ih (i - 1) (by omega)
    rwa [Nat.sub_add_cancel h1] at this
  rw [A000452, dite_eq_right (Nat.succ_ne_zero n)]
  refine IsLeast.csInf_eq ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [A000452, dite_eq_left rfl]
      exact Nat.pos_of_ne_zero (Nat.nth_mem_of_infinite hinf 0).1
    · rw [hidx n hn le_rfl]
      exact Nat.nth_strictMono hinf (by omega)
  · intro i j hi hij hj
    rw [hidx i hi (by omega), hidx j (by omega) (by omega)]
    intro h
    have := good_gpfree (Nat.nth_mem_of_infinite hinf _) (Nat.nth_mem_of_infinite hinf _)
      (Nat.nth_mem_of_infinite hinf _) h
    exact absurd this (Nat.nth_strictMono hinf (by omega)).ne
  · rintro v ⟨h1, h2⟩
    rw [Nat.add_sub_cancel] at h1
    by_contra hlt
    rw [not_le] at hlt
    have hv : ¬ Good v := by
      intro hv
      have a := Nat.nth_count hv
      have b : Nat.count Good v < n := by
        rw [← Nat.nth_lt_nth hinf, a]; exact hlt
      rw [hidx n (by omega) le_rfl, ← a, Nat.nth_lt_nth hinf] at h1
      omega
    obtain ⟨u, s, e, hu, hs, gu, gw⟩ := not_good_decomp (by omega) hv
    have l1 : u < u * s := by nlinarith
    have l2 : u * s < v := by rw [e]; nlinarith
    have a := Nat.nth_count gu
    have b := Nat.nth_count gw
    have b' : Nat.count Good (u * s) < n := by
      rw [← Nat.nth_lt_nth hinf, b]; omega
    have a' : Nat.count Good u < Nat.count Good (u * s) := Nat.count_strict_mono gu l1
    refine h2 (Nat.count Good u + 1) (Nat.count Good (u * s) + 1) (by omega) (by omega) (by omega) ?_
    rw [hidx _ (by omega) (by omega), hidx _ (by omega) (by omega), Nat.add_sub_cancel,
      Nat.add_sub_cancel, a, b, e]
    ring

theorem count_Ico {a b : ℕ} (h : a ≤ b) :
    Nat.count Good b = Nat.count Good a + ((Finset.Ico a b).filter Good).card := by
  simp only [Nat.count_eq_card_filter_range, Finset.card_filter, Finset.range_eq_Ico]
  exact (Finset.sum_Ico_consecutive _ (Nat.zero_le a) h).symm

theorem ceil_bounds (x y : ℚ) (h : y ≤ x) :
    x - y - 1 ≤ ((max (⌈x⌉ - ⌈y⌉) 0 : ℤ) : ℚ) ∧ ((max (⌈x⌉ - ⌈y⌉) 0 : ℤ) : ℚ) ≤ x - y + 1 := by
  rw [max_eq_left (sub_nonneg.2 (Int.ceil_mono h)), Int.cast_sub]
  have := Int.le_ceil x
  have := Int.ceil_lt_add_one x
  have := Int.le_ceil y
  have := Int.ceil_lt_add_one y
  constructor <;> linarith

theorem card_mod_bounds {a b : ℕ} (h : a ≤ b) (r t : ℕ) (hr : 0 < r) :
    ((b : ℚ) - a) / r - 1 ≤ (((Finset.Ico a b).filter (fun x => x ≡ t [MOD r])).card : ℚ) ∧
    (((Finset.Ico a b).filter (fun x => x ≡ t [MOD r])).card : ℚ) ≤ ((b : ℚ) - a) / r + 1 := by
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have hab : (a : ℚ) ≤ b := by exact_mod_cast h
  have e := Nat.Ico_filter_modEq_card a b hr t
  have e' : (((Finset.Ico a b).filter (fun x => x ≡ t [MOD r])).card : ℚ) =
      ((max (⌈((b : ℚ) - t) / r⌉ - ⌈((a : ℚ) - t) / r⌉) 0 : ℤ) : ℚ) := by
    rw [← e]; norm_cast
  rw [e']
  have := ceil_bounds (((b : ℚ) - t) / r) (((a : ℚ) - t) / r)
    (div_le_div_of_nonneg_right (by linarith) hr'.le)
  have e2 : ((b : ℚ) - t) / r - ((a : ℚ) - t) / r = ((b : ℚ) - a) / r := by ring
  rw [e2] at this
  exact this

theorem upper {a b : ℕ} (h : a ≤ b) :
    (((Finset.Ico a b).filter Good).card : ℚ) ≤ 7 / 8 * ((b : ℚ) - a) + 1 := by
  have h1 := (card_mod_bounds h 8 4 (by norm_num)).1
  have h2 : ((Finset.Ico a b).filter Good).card +
      ((Finset.Ico a b).filter (fun x => x ≡ 4 [MOD 8])).card ≤ (Finset.Ico a b).card := by
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    · rw [Finset.disjoint_filter]
      intro x _ hg hx
      exact good_mod8 hg hx
  rw [Nat.card_Ico] at h2
  have h3 : (((Finset.Ico a b).filter Good).card : ℚ) +
      ((Finset.Ico a b).filter (fun x => x ≡ 4 [MOD 8])).card ≤ (b : ℚ) - a := by
    rw [← Nat.cast_sub h]; exact_mod_cast h2
  push_cast at h1
  linarith

theorem sum_sq (J : ℕ) :
    (∑ j ∈ Finset.range J, (1 : ℚ) / (2 * (j : ℚ) + 5) ^ 2 : ℚ) ≤ 1 / 8 - 1 / (4 * ((J : ℚ) + 2)) := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hJ : (0 : ℚ) ≤ J := Nat.cast_nonneg J
    have : (1 : ℚ) / (2 * J + 5) ^ 2 ≤ 1 / (4 * (J + 2)) - 1 / (4 * ((J : ℚ) + 1 + 2)) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    push_cast
    linarith

theorem lower {a b J : ℕ} (ha : 0 < a) (h : a ≤ b) (hJ : ∀ j, J ≤ j → b ≤ (2 * j + 5) ^ 2) :
    175 / 288 * ((b : ℚ) - a) - 3 - J ≤ (((Finset.Ico a b).filter Good).card : ℚ) := by
  have hab : (0 : ℚ) ≤ (b : ℚ) - a := sub_nonneg.2 (by exact_mod_cast h)
  let F : ℕ → ℕ → Finset ℕ := fun r t => (Finset.Ico a b).filter (fun x => x ≡ t [MOD r])
  have hsub : Finset.Ico a b ⊆ (Finset.Ico a b).filter Good ∪ (F 8 4 ∪ (F 32 0 ∪ (F 9 0 ∪
      (Finset.range J).biUnion (fun j => F ((2 * j + 5) ^ 2) 0)))) := by
    intro x hx
    have hx' := Finset.mem_Ico.1 hx
    simp only [F, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, hx,
      true_and, Nat.modEq_zero_iff_dvd]
    by_contra hcon
    push Not at hcon
    obtain ⟨c0, c1, c2, c3, c4⟩ := hcon
    refine c0 (good_of (by omega) c1 c2 c3 fun j hj => ?_)
    rcases Nat.lt_or_ge j J with hlt | hge
    · exact c4 j hlt hj
    · have := Nat.le_of_dvd (by omega) hj
      have := hJ j hge
      omega
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _)) _)) _)) _))
  rw [Nat.card_Ico] at hc
  have hc' : (b : ℚ) - a ≤ (((Finset.Ico a b).filter Good).card : ℚ) + ((F 8 4).card +
      ((F 32 0).card + ((F 9 0).card + ∑ j ∈ Finset.range J, ((F ((2 * j + 5) ^ 2) 0).card : ℚ)))) := by
    rw [← Nat.cast_sub h]; exact_mod_cast hc
  have b1 := (card_mod_bounds h 8 4 (by norm_num)).2
  have b2 := (card_mod_bounds h 32 0 (by norm_num)).2
  have b3 := (card_mod_bounds h 9 0 (by norm_num)).2
  have b4 : ∑ j ∈ Finset.range J, ((F ((2 * j + 5) ^ 2) 0).card : ℚ) ≤ ((b : ℚ) - a) * (1 / 8) + J := by
    calc _ ≤ ∑ j ∈ Finset.range J, (((b : ℚ) - a) * (1 / (2 * j + 5) ^ 2) + 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have := (card_mod_bounds h ((2 * j + 5) ^ 2) 0 (by positivity)).2
          push_cast at this
          rw [mul_one_div]
          exact this
      _ = ((b : ℚ) - a) * ∑ j ∈ Finset.range J, (1 : ℚ) / (2 * (j : ℚ) + 5) ^ 2 + J := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]; simp
      _ ≤ _ := by
          have h1 := sum_sq J
          have h2 : (0 : ℚ) ≤ 1 / (4 * ((J : ℚ) + 2)) := by positivity
          have := mul_le_mul_of_nonneg_left (h1.trans (sub_le_self _ h2)) hab
          linarith
  push_cast at b1 b2 b3
  change ((F 8 4).card : ℚ) ≤ _ at b1
  change ((F 32 0).card : ℚ) ≤ _ at b2
  change ((F 9 0).card : ℚ) ≤ _ at b3
  linarith

theorem small_good {x : ℕ} (hx : x < 100) (h : x ≠ 0 ∧ x % 8 ≠ 4 ∧ x % 32 ≠ 0 ∧ x % 9 ≠ 0 ∧
    x % 25 ≠ 0 ∧ x % 49 ≠ 0) : Good x := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine good_of h0 h1 (by omega) (by omega) fun j hj => ?_
  have hle := Nat.le_of_dvd (by omega) hj
  have : j < 3 := by nlinarith
  interval_cases j <;> norm_num at hj <;> omega

theorem small_case {a b d : ℕ} (hd : d ≤ 100)
    (h : ((Finset.Ico a b).filter (fun x => x % 8 ≠ 4)).card ≤
      ((Finset.Ico b d).filter (fun x => x ≠ 0 ∧ x % 8 ≠ 4 ∧ x % 32 ≠ 0 ∧ x % 9 ≠ 0 ∧
        x % 25 ≠ 0 ∧ x % 49 ≠ 0)).card) :
    ((Finset.Ico a b).filter Good).card ≤ ((Finset.Ico b d).filter Good).card := by
  refine (Finset.card_le_card ?_).trans (h.trans (Finset.card_le_card ?_))
  · exact Finset.monotone_filter_right _ fun x _ hx => good_mod8 hx
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, small_good (by have := Finset.mem_Ico.1 hx.1; omega) hx.2⟩

theorem large_arith (u s R : ℚ) (hu : 1 ≤ u) (hs : 2 ≤ s) (hR : R ^ 2 ≤ u * s ^ 2)
    (h : (s = 2 ∧ 22 ≤ u) ∨ (s = 3 ∧ 3 ≤ u) ∨ 4 ≤ s) :
    7 / 8 * (u * s - u) + 1 ≤ 175 / 288 * (u * s ^ 2 - u * s) - 3 - (R - 3) / 2 := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | h
  · have : R ≤ 2 * (u / 9 + 9 / 4) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      nlinarith [sq_nonneg (u / 9 - 9 / 4)]
    linarith
  · have : R ≤ 3 * (u / 4 + 1) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      nlinarith [sq_nonneg (u / 4 - 1)]
    linarith
  · have hr : R ≤ s * ((u + 1) / 2) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg (u - 1))]
    obtain ⟨x, rfl⟩ : ∃ x, u = 1 + x := ⟨u - 1, by ring⟩
    obtain ⟨y, rfl⟩ : ∃ y, s = 4 + y := ⟨s - 4, by ring⟩
    have hx : 0 ≤ x := by linarith
    have hy : 0 ≤ y := by linarith
    nlinarith [mul_nonneg hx hy, mul_nonneg hy hy, mul_nonneg hx (mul_nonneg hy hy)]

theorem dens {u s : ℕ} (hu : 1 ≤ u) (hs : 2 ≤ s) :
    2 * Nat.count Good (u * s) ≤ Nat.count Good (u * s ^ 2) + Nat.count Good u := by
  have l1 : u ≤ u * s := Nat.le_mul_of_pos_right _ (by omega)
  have l2 : u * s ≤ u * s ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  rw [count_Ico l2, count_Ico l1]
  suffices ((Finset.Ico u (u * s)).filter Good).card ≤
      ((Finset.Ico (u * s) (u * s ^ 2)).filter Good).card by omega
  by_cases hsmall : (s = 2 ∧ u < 22) ∨ (s = 3 ∧ u < 3)
  · rcases hsmall with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · refine small_case (by omega) ?_
      interval_cases u <;> decide +kernel
    · refine small_case (by omega) ?_
      interval_cases u <;> decide +kernel
  have hcase : (s = 2 ∧ 22 ≤ u) ∨ (s = 3 ∧ 3 ≤ u) ∨ 4 ≤ s := by omega
  have hv : 16 ≤ u * s ^ 2 := by
    rcases hcase with ⟨rfl, h⟩ | ⟨rfl, h⟩ | h
    · omega
    · omega
    · nlinarith
  have r1 : Nat.sqrt (u * s ^ 2) ^ 2 ≤ u * s ^ 2 := Nat.sqrt_le' _
  have r2 : u * s ^ 2 < (Nat.sqrt (u * s ^ 2) + 1) ^ 2 := Nat.lt_succ_sqrt' _
  generalize hr : Nat.sqrt (u * s ^ 2) = r at r1 r2
  have r3 : 4 ≤ r := by
    by_contra h
    have : r + 1 ≤ 4 := by omega
    have := Nat.pow_le_pow_left this 2
    omega
  have hlow := lower (J := (r - 3) / 2) (by nlinarith) l2 (fun j hj => by
    have : r + 1 ≤ 2 * j + 5 := by omega
    exact r2.le.trans (Nat.pow_le_pow_left this 2))
  have hup := upper l1
  have hJ : (((r - 3) / 2 : ℕ) : ℚ) ≤ ((r : ℚ) - 3) / 2 := by
    have : 2 * ((r - 3) / 2) + 3 ≤ r := by omega
    have : (2 * (((r - 3) / 2 : ℕ) : ℚ)) + 3 ≤ r := by exact_mod_cast this
    linarith
  have har := large_arith u s r (by exact_mod_cast hu) (by exact_mod_cast hs)
    (by exact_mod_cast r1) (by exact_mod_cast hcase)
  push_cast at hlow hup
  have : (((Finset.Ico u (u * s)).filter Good).card : ℚ) ≤
      ((Finset.Ico (u * s) (u * s ^ 2)).filter Good).card := by linarith
  exact_mod_cast this

theorem A000452_strictMono : StrictMono A000452 := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [A000452_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [A000452, dite_eq_left rfl]
    exact Nat.pos_of_ne_zero (Nat.nth_mem_of_infinite good_infinite 0).1
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [A000452_eq]
    exact Nat.nth_strictMono good_infinite (by omega)

theorem blocked (n v : ℕ) (h0 : v ≠ 0) (hv : v < Nat.nth Good (c n)) :
    ∃ m t, 2 * m = t + n ∧ t < m ∧ Nat.nth Good (c m) ^ 2 = Nat.nth Good (c t) * v := by
  have hC : Nat.count Good v ≤ c n := by
    have := Nat.count_monotone Good hv.le
    rwa [Nat.count_nth_of_infinite good_infinite] at this
  by_cases hg : Good v
  · have hlt : Nat.count Good v < c n := by
      rw [← Nat.nth_lt_nth good_infinite, Nat.nth_count hg]; exact hv
    obtain ⟨m, t, h1, h2, h3, h4, h5⟩ := (key n).1 _ _ le_rfl (by omega : 2 * Nat.count Good v ≤ _)
    refine ⟨m, t, h1, by omega, ?_⟩
    rw [h2, h3, Nat.nth_count hg, sq]
  · obtain ⟨u, s, e, hu, hs, gu, gw⟩ := not_good_decomp h0 hg
    have l1 : u < u * s := by nlinarith
    have l2 : u * s < v := by rw [e]; nlinarith
    have a := Nat.count_strict_mono gu l1
    have b := Nat.count_strict_mono gw l2
    have d := dens hu hs
    rw [← e] at d
    obtain ⟨m, t, h1, h2, h3, h4, h5⟩ := (key n).1 (Nat.count Good (u * s)) (Nat.count Good u)
      a.le (by omega)
    refine ⟨m, t, h1, by omega, ?_⟩
    rw [h2, h3, Nat.nth_count gu, Nat.nth_count gw, e]
    ring

/-- The whole sequence in closed form: A268811 is A000452 read along A006997. -/
theorem A268811_eq (n : ℕ) : A268811 (n + 1) = A000452 (A006997 n + 1) := by
  rw [A006997_eq, A000452_eq]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hinf := good_infinite
  have hidx : ∀ i, 1 ≤ i → i ≤ n → A268811 i = Nat.nth Good (c (i - 1)) := by
    intro i h1 h2
    have := ih (i - 1) (by omega)
    rwa [Nat.sub_add_cancel h1] at this
  rw [A268811]
  refine IsLeast.csInf_eq ⟨⟨?_, ?_⟩, ?_⟩
  · exact Nat.pos_of_ne_zero (Nat.nth_mem_of_infinite hinf _).1
  · intro k hk h
    rw [hidx _ (by omega) (by omega), hidx _ (by omega) (by omega)]
    intro heq
    have gm := fun i => Nat.nth_mem_of_infinite hinf (c i)
    have e1 := good_gpfree (gm _) (gm _) (gm _) heq
    rw [e1, sq] at heq
    have e2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (gm _).1) heq
    have e1' := (Nat.nth_strictMono hinf).injective e1
    have e2' := (Nat.nth_strictMono hinf).injective e2
    have := c_apfree _ (n + 1 - 2 * k - 1) n (by omega) e1' e2'.symm
    omega
  · rintro v ⟨h1, h2⟩
    by_contra hlt
    obtain ⟨m, t, e1, e2, e3⟩ := blocked n v (by omega) (not_le.1 hlt)
    refine h2 (n - m) (by omega) (by omega) ?_
    rw [hidx _ (by omega) (by omega), hidx _ (by omega) (by omega),
      show n + 1 - (n - m) - 1 = m by omega, show n + 1 - 2 * (n - m) - 1 = t by omega]
    exact e3

theorem A265316_isLeast (k : ℕ) (hk : 0 < k) : IsLeast {n | A006997 n + 1 = k} (A265316 k) := by
  have hne : {n | A006997 n + 1 = k}.Nonempty := by
    obtain ⟨n, hn⟩ := c_surj (k - 1)
    refine ⟨n, ?_⟩
    change A006997 n + 1 = k
    rw [A006997_eq]; omega
  exact ⟨Nat.sInf_mem hne, fun n hn => Nat.sInf_le hn⟩

/-- Sigrist's comment on A268811, with the index corrected: every term lies in A000452, and
`A000452 k` first appears at index `A265316 k + 1`. -/
theorem A268811_conjecture :
    (∀ n, 0 < n → ∃ k, 0 < k ∧ A268811 n = A000452 k) ∧
    (∀ k, 0 < k → IsLeast {n | 0 < n ∧ A268811 n = A000452 k} (A265316 k + 1)) := by
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨_, Nat.succ_pos _, A268811_eq m⟩
  · intro k hk
    obtain ⟨h1, h2⟩ := A265316_isLeast k hk
    refine ⟨⟨Nat.succ_pos _, ?_⟩, ?_⟩
    · rw [A268811_eq, show A006997 (A265316 k) + 1 = k from h1]
    · rintro n ⟨hn, h⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [A268811_eq] at h
      exact Nat.succ_le_succ (h2 (A000452_strictMono.injective h))

/-- The comment as printed says `A265316 (k + 1)`; with the OEIS offsets this fails at `k = 1`. -/
theorem A268811_printed_index_false :
    ¬ ∀ k, 0 < k → IsLeast {n | 0 < n ∧ A268811 n = A000452 k} (A265316 (k + 1)) := by
  intro h
  have e := (h 1 one_pos).unique (A268811_conjecture.2 1 one_pos)
  have c1 : c 1 = 0 := by simp [c]
  have z : A265316 1 = 0 :=
    Nat.le_zero.1 ((A265316_isLeast 1 one_pos).2 (by simp [A006997_eq, c_zero]))
  have : A006997 (A265316 (1 + 1)) + 1 = 2 := (A265316_isLeast 2 two_pos).1
  rw [e, z, A006997_eq, zero_add, c1] at this
  omega

end GpFreeAlongAp

#print axioms GpFreeAlongAp.A268811_eq
#print axioms GpFreeAlongAp.A268811_conjecture
#print axioms GpFreeAlongAp.A268811_printed_index_false
