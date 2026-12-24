-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
Pisot sequences with floor, ceiling and strict rounding (OEIS definitions, A008776 and A018923), and
the linear recurrences conjectured for A010920, A048580, A020736, A019489, A019494, A020745,
A020749, A018923, A022039, A020750.

Each proof compares the sequence with the linear candidate `c`. The error
`c n * c (n+2) - c (n+1)^2` obeys its own linear recurrence, and stays inside the rounding window.
-/

namespace PisotTL

/-- `T(x,y)`: `a(n) = floor(a(n-1)^2 / a(n-2))`. -/
def pisotT (x y : ℤ) : ℕ → ℤ
  | 0 => x
  | 1 => y
  | n + 2 => ⌊(pisotT x y (n + 1) : ℚ) ^ 2 / (pisotT x y n : ℚ)⌋

/-- `L(x,y)`: `a(n) = ceiling(a(n-1)^2 / a(n-2))`. -/
def pisotL (x y : ℤ) : ℕ → ℤ
  | 0 => x
  | 1 => y
  | n + 2 => ⌈(pisotL x y (n + 1) : ℚ) ^ 2 / (pisotL x y n : ℚ)⌉

/-- The generalized `T(x,y)` of A018923, A019489, A019494: `a(n+2)` is the greatest integer such
that `a(n+2)/a(n+1) < a(n+1)/a(n)`. -/
def IsStrictT (x y : ℤ) (a : ℕ → ℤ) : Prop :=
  a 0 = x ∧ a 1 = y ∧
    ∀ n, IsGreatest {m : ℤ | (m : ℚ) / a (n + 1) < (a (n + 1) : ℚ) / a n} (a (n + 2))

lemma floor_step {x y z : ℤ} (hx : 0 < x) (h1 : z * x ≤ y ^ 2) (h2 : y ^ 2 < (z + 1) * x) :
    ⌊(y : ℚ) ^ 2 / (x : ℚ)⌋ = z := by
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hx']; exact_mod_cast h1
  · rw [div_lt_iff₀ hx']; exact_mod_cast h2

lemma ceil_step {x y z : ℤ} (hx : 0 < x) (h1 : (z - 1) * x < y ^ 2) (h2 : y ^ 2 ≤ z * x) :
    ⌈(y : ℚ) ^ 2 / (x : ℚ)⌉ = z := by
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  rw [Int.ceil_eq_iff]
  constructor
  · rw [lt_div_iff₀ hx']; exact_mod_cast h1
  · rw [div_le_iff₀ hx']; exact_mod_cast h2

lemma strict_step {x y z : ℤ} (hx : 0 < x) (hy : 0 < y) (h1 : z * x < y ^ 2)
    (h2 : y ^ 2 ≤ (z + 1) * x) :
    IsGreatest {m : ℤ | (m : ℚ) / y < (y : ℚ) / x} z := by
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  have hy' : (0 : ℚ) < y := by exact_mod_cast hy
  constructor
  · show (z : ℚ) / y < (y : ℚ) / x
    rw [div_lt_div_iff₀ hy' hx']
    have : (z : ℚ) * x < y ^ 2 := by exact_mod_cast h1
    nlinarith
  · intro m hm
    have hm' : (m : ℚ) / y < (y : ℚ) / x := hm
    rw [div_lt_div_iff₀ hy' hx'] at hm'
    have h3 : m * x < y * y := by exact_mod_cast hm'
    have h4 : m * x < (z + 1) * x := by nlinarith
    have := lt_of_mul_lt_mul_right h4 hx.le
    omega

lemma eq_of_floor {x y : ℤ} {c : ℕ → ℤ} (h0 : c 0 = x) (h1 : c 1 = y) (hpos : ∀ n, 0 < c n)
    (h : ∀ n, c (n + 2) * c n ≤ c (n + 1) ^ 2 ∧ c (n + 1) ^ 2 < (c (n + 2) + 1) * c n) :
    ∀ n, pisotT x y n = c n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => rw [pisotT, h0]
  | one => rw [pisotT, h1]
  | more n ih0 ih1 => rw [pisotT, ih0, ih1]; exact floor_step (hpos n) (h n).1 (h n).2

lemma eq_of_ceil {x y : ℤ} {c : ℕ → ℤ} (h0 : c 0 = x) (h1 : c 1 = y) (hpos : ∀ n, 0 < c n)
    (h : ∀ n, (c (n + 2) - 1) * c n < c (n + 1) ^ 2 ∧ c (n + 1) ^ 2 ≤ c (n + 2) * c n) :
    ∀ n, pisotL x y n = c n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => rw [pisotL, h0]
  | one => rw [pisotL, h1]
  | more n ih0 ih1 => rw [pisotL, ih0, ih1]; exact ceil_step (hpos n) (h n).1 (h n).2

lemma strict_iff {x y : ℤ} {c : ℕ → ℤ} (h0 : c 0 = x) (h1 : c 1 = y) (hpos : ∀ n, 0 < c n)
    (h : ∀ n, c (n + 2) * c n < c (n + 1) ^ 2 ∧ c (n + 1) ^ 2 ≤ (c (n + 2) + 1) * c n)
    (a : ℕ → ℤ) : IsStrictT x y a ↔ a = c := by
  constructor
  · rintro ⟨ha0, ha1, ha⟩
    funext n
    induction n using Nat.twoStepInduction with
    | zero => rw [ha0, h0]
    | one => rw [ha1, h1]
    | more n ih0 ih1 =>
      have := ha n
      rw [ih0, ih1] at this
      exact this.unique (strict_step (hpos n) (hpos (n + 1)) (h n).1 (h n).2)
  · rintro rfl
    exact ⟨h0, h1, fun n => strict_step (hpos n) (hpos (n + 1)) (h n).1 (h n).2⟩

/-! ### A010920 = T(3,13) -/

def c13 : ℕ → ℤ
  | 0 => 3
  | 1 => 13
  | n + 2 => 5 * c13 (n + 1) - 3 * c13 n

lemma c13_grow (n : ℕ) : 3 ^ n < c13 n ∧ 3 * c13 n ≤ c13 (n + 1) := by
  induction n with
  | zero => norm_num [c13]
  | succ n ih =>
    have : c13 (n + 1 + 1) = 5 * c13 (n + 1) - 3 * c13 n := by rw [c13]
    rw [pow_succ]; constructor <;> linarith [ih.1, ih.2, pow_pos (show (0:ℤ) < 3 by norm_num) n]

lemma c13_err (n : ℕ) : c13 (n + 1) ^ 2 - c13 (n + 2) * c13 n = 3 ^ n := by
  induction n with
  | zero => norm_num [c13]
  | succ n ih =>
    have h2 : c13 (n + 2) = 5 * c13 (n + 1) - 3 * c13 n := by rw [c13]
    have h3 : c13 (n + 1 + 2) = 5 * c13 (n + 2) - 3 * c13 (n + 1) := by rw [c13]
    rw [h3, pow_succ (3:ℤ), ← ih, show n + 1 + 1 = n + 2 from rfl, h2]; ring

theorem T_3_13_eq : ∀ n, pisotT 3 13 n = c13 n := by
  refine eq_of_floor (by rw [c13]) (by rw [c13]) (fun n => ?_) (fun n => ?_)
  · linarith [(c13_grow n).1, pow_pos (show (0:ℤ) < 3 by norm_num) n]
  · have := c13_err n
    have := c13_grow n
    have := pow_pos (show (0:ℤ) < 3 by norm_num) n
    constructor <;> linarith

/-- A010920: `a(n) = 5*a(n-1) - 3*a(n-2)` for `n > 1`. -/
theorem A010920_recurrence (n : ℕ) :
    pisotT 3 13 (n + 2) = 5 * pisotT 3 13 (n + 1) - 3 * pisotT 3 13 n := by
  simp only [T_3_13_eq]; rw [c13]

/-! ### A048580 = L(3,10) -/

def c10 : ℕ → ℤ
  | 0 => 3
  | 1 => 10
  | n + 2 => 4 * c10 (n + 1) - 2 * c10 n

lemma c10_grow (n : ℕ) : 2 * 2 ^ n < c10 n ∧ 2 * c10 n ≤ c10 (n + 1) := by
  induction n with
  | zero => norm_num [c10]
  | succ n ih =>
    have : c10 (n + 1 + 1) = 4 * c10 (n + 1) - 2 * c10 n := by rw [c10]
    rw [pow_succ]; constructor <;> linarith [ih.1, ih.2, pow_pos (show (0:ℤ) < 2 by norm_num) n]

lemma c10_err (n : ℕ) : c10 (n + 2) * c10 n - c10 (n + 1) ^ 2 = 2 * 2 ^ n := by
  induction n with
  | zero => norm_num [c10]
  | succ n ih =>
    have h2 : c10 (n + 2) = 4 * c10 (n + 1) - 2 * c10 n := by rw [c10]
    have h3 : c10 (n + 1 + 2) = 4 * c10 (n + 2) - 2 * c10 (n + 1) := by rw [c10]
    rw [pow_succ (2:ℤ), ← mul_assoc, ← ih, h3, show n + 1 + 1 = n + 2 from rfl, h2]; ring

theorem L_3_10_eq : ∀ n, pisotL 3 10 n = c10 n := by
  refine eq_of_ceil (by rw [c10]) (by rw [c10]) (fun n => ?_) (fun n => ?_)
  · linarith [(c10_grow n).1, pow_pos (show (0:ℤ) < 2 by norm_num) n]
  · have := c10_err n
    have := c10_grow n
    have := pow_pos (show (0:ℤ) < 2 by norm_num) n
    constructor <;> linarith

/-- A048580: `a(n) = 4*a(n-1) - 2*a(n-2)` for `n > 1`. -/
theorem A048580_recurrence (n : ℕ) :
    pisotL 3 10 (n + 2) = 4 * pisotL 3 10 (n + 1) - 2 * pisotL 3 10 n := by
  simp only [L_3_10_eq]; rw [c10]

/-! ### A020736 = L(5,8) -/

/-- Second-order minor `u n * u (n+2) - u (n+1)^2`. -/
def D (u : ℕ → ℤ) (n : ℕ) : ℤ := u n * u (n + 2) - u (n + 1) ^ 2

lemma D_rec {u : ℕ → ℤ} {p q r : ℤ}
    (h : ∀ n, u (n + 3) = p * u (n + 2) + q * u (n + 1) + r * u n) (n : ℕ) :
    D u (n + 3) = -q * D u (n + 2) - p * r * D u (n + 1) + r ^ 2 * D u n := by
  simp only [D, show n + 3 + 2 = n + 2 + 3 from rfl, show n + 3 + 1 = n + 1 + 3 from rfl,
    show n + 2 + 1 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl, h]
  ring

def w8 : ℕ → ℤ
  | 0 => 4
  | 1 => 7
  | 2 => 12
  | n + 3 => 2 * w8 (n + 2) - w8 (n + 1) + w8 n

lemma w8_rec (n : ℕ) : w8 (n + 3) = 2 * w8 (n + 2) - w8 (n + 1) + w8 n := by rw [w8]

lemma w8_ratio (n : ℕ) : 0 < w8 n ∧ 5 * w8 n ≤ 3 * w8 (n + 1) ∧ w8 (n + 1) ≤ 2 * w8 n ∧
    5 * w8 (n + 1) ≤ 3 * w8 (n + 2) ∧ w8 (n + 2) ≤ 2 * w8 (n + 1) := by
  induction n with
  | zero => norm_num [w8]
  | succ n ih =>
    have := w8_rec n
    simp only [show n + 1 + 1 = n + 2 from rfl, show n + 1 + 2 = n + 3 from rfl]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2]

lemma w8_D (n : ℕ) : 4 * |D w8 (n + 2)| ≤ w8 (n + 2) := by
  have hr := D_rec (u := w8) (p := 2) (q := -1) (r := 1) (fun n => by rw [w8_rec]; ring)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [D, w8]
    | 1 => norm_num [D, w8]
    | 2 => norm_num [D, w8]
    | 3 => norm_num [D, w8]
    | m + 4 =>
      have h0 := abs_le.mp (show |D w8 (m + 2)| ≤ |D w8 (m + 2)| from le_rfl)
      have i0 := ih m (by omega)
      have i1 := ih (m + 1) (by omega)
      have i2 := ih (m + 2) (by omega)
      have r3 := hr (m + 2)
      have r4 := hr (m + 3)
      have a1 := (w8_ratio (m + 2)).2.1
      have a2 := (w8_ratio (m + 3)).2.1
      have a3 := (w8_ratio (m + 4)).2.1
      have a4 := (w8_ratio (m + 5)).2.1
      have p0 := (w8_ratio (m + 2)).1
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      have e : D w8 (m + 6) = D w8 (m + 2) - D w8 (m + 3) - D w8 (m + 4) := by
        linarith
      rw [e]
      have t1 := abs_sub (D w8 (m + 2) - D w8 (m + 3)) (D w8 (m + 4))
      have t2 := abs_sub (D w8 (m + 2)) (D w8 (m + 3))
      linarith

theorem L_5_8_eq : ∀ n, pisotL 5 8 n = w8 n + 1 := by
  refine eq_of_ceil (by norm_num [w8]) (by norm_num [w8]) (fun n => ?_) (fun n => ?_)
  · linarith [(w8_ratio n).1]
  · match n with
    | 0 => norm_num [w8]
    | 1 => norm_num [w8]
    | m + 2 =>
      have hd := w8_D m
      have r := w8_rec (m + 1)
      have b := w8_ratio (m + 1)
      have h1 := neg_abs_le (D w8 (m + 2))
      have h2 := le_abs_self (D w8 (m + 2))
      have hD : D w8 (m + 2) = w8 (m + 2) * w8 (m + 4) - w8 (m + 3) ^ 2 := rfl
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      constructor <;> nlinarith

/-- A020736: `a(n) = 3*a(n-1) - 3*a(n-2) + 2*a(n-3) - a(n-4)` for `n ≥ 4`. -/
theorem A020736_recurrence (n : ℕ) :
    pisotL 5 8 (n + 4) = 3 * pisotL 5 8 (n + 3) - 3 * pisotL 5 8 (n + 2)
      + 2 * pisotL 5 8 (n + 1) - pisotL 5 8 n := by
  simp only [L_5_8_eq]
  linarith [w8_rec n, w8_rec (n + 1)]

/-! ### A019489 = strict T(3,7) -/

def c7 : ℕ → ℤ
  | 0 => 3
  | 1 => 7
  | 2 => 16
  | n + 3 => 2 * c7 (n + 2) + c7 n + 1

lemma c7_rec (n : ℕ) : c7 (n + 3) = 2 * c7 (n + 2) + c7 n + 1 := by rw [c7]

def w7 (n : ℕ) : ℤ := 2 * c7 n + 1

lemma w7_rec (n : ℕ) : w7 (n + 3) = 2 * w7 (n + 2) + 0 * w7 (n + 1) + 1 * w7 n := by
  simp only [w7, c7_rec]; ring

lemma w7_ratio (n : ℕ) : 0 < w7 n ∧ 2 * w7 n ≤ w7 (n + 1) ∧ w7 (n + 1) ≤ 3 * w7 n ∧
    2 * w7 (n + 1) ≤ w7 (n + 2) ∧ w7 (n + 2) ≤ 3 * w7 (n + 1) := by
  induction n with
  | zero => norm_num [w7, c7]
  | succ n ih =>
    have := w7_rec n
    simp only [show n + 1 + 1 = n + 2 from rfl, show n + 1 + 2 = n + 3 from rfl]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2]

lemma w7_D (n : ℕ) : 4 * |D w7 (n + 3)| ≤ w7 (n + 3) := by
  have hr := D_rec w7_rec
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [D, w7, c7]
    | 1 => norm_num [D, w7, c7]
    | 2 => norm_num [D, w7, c7]
    | m + 3 =>
      have i0 := ih m (by omega)
      have i1 := ih (m + 1) (by omega)
      have r3 := hr (m + 3)
      have a1 := (w7_ratio (m + 3)).2.1
      have a2 := (w7_ratio (m + 4)).2.1
      have a3 := (w7_ratio (m + 5)).2.1
      have p0 := (w7_ratio (m + 3)).1
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      have e : D w7 (m + 6) = D w7 (m + 3) - 2 * D w7 (m + 4) := by linarith
      rw [e]
      have t1 := abs_sub (D w7 (m + 3)) (2 * D w7 (m + 4))
      rw [abs_mul, abs_two] at t1
      linarith

lemma c7_window (n : ℕ) : c7 (n + 2) * c7 n < c7 (n + 1) ^ 2 ∧
    c7 (n + 1) ^ 2 ≤ (c7 (n + 2) + 1) * c7 n := by
  match n with
  | 0 => norm_num [c7]
  | 1 => norm_num [c7]
  | 2 => norm_num [c7]
  | m + 3 =>
    have hd := w7_D m
    have r := c7_rec (m + 2)
    have b := w7_ratio (m + 2)
    have h1 := neg_abs_le (D w7 (m + 3))
    have h2 := le_abs_self (D w7 (m + 3))
    have hD : D w7 (m + 3) = w7 (m + 3) * w7 (m + 5) - w7 (m + 4) ^ 2 := rfl
    have p := (w7_ratio (m + 1)).2
    simp only [Nat.add_assoc, Nat.reduceAdd, w7] at *
    have k : 4 * (c7 (m + 3) * c7 (m + 5) - c7 (m + 4) ^ 2) =
        D w7 (m + 3) - 2 * (c7 (m + 5) - 2 * c7 (m + 4) + c7 (m + 3)) := by
      rw [show D w7 (m + 3) = (2 * c7 (m + 3) + 1) * (2 * c7 (m + 5) + 1)
        - (2 * c7 (m + 4) + 1) ^ 2 from hD]; ring
    have q : 6 ≤ c7 (m + 2) := by
      clear * -
      induction m with
      | zero => norm_num [c7]
      | succ j ih =>
        have := c7_rec j
        have := (w7_ratio j).1
        simp only [Nat.add_assoc, Nat.reduceAdd, w7] at *
        linarith
    constructor <;> nlinarith

lemma c7_pos (n : ℕ) : 0 < c7 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [c7]
    | 1 => norm_num [c7]
    | 2 => norm_num [c7]
    | m + 3 => linarith [c7_rec m, ih m (by omega), ih (m + 2) (by omega)]

theorem A019489_iff (a : ℕ → ℤ) : IsStrictT 3 7 a ↔ a = c7 :=
  strict_iff (by rw [c7]) (by rw [c7]) c7_pos c7_window a

/-- A019489: the recurrence encoded by the empirical g.f. -/
theorem A019489_recurrence {a : ℕ → ℤ} (h : IsStrictT 3 7 a) (n : ℕ) :
    a (n + 4) = 3 * a (n + 3) - 2 * a (n + 2) + a (n + 1) - a n := by
  rw [(A019489_iff a).mp h]
  linarith [c7_rec n, c7_rec (n + 1)]

/-! ### A019494 = strict T(4,10) -/

def c4 : ℕ → ℤ
  | 0 => 4
  | 1 => 10
  | 2 => 24
  | n + 3 => 2 * c4 (n + 2) + 2 * c4 n + 1

lemma c4_rec (n : ℕ) : c4 (n + 3) = 2 * c4 (n + 2) + 2 * c4 n + 1 := by rw [c4]

def w4 (n : ℕ) : ℤ := 3 * c4 n + 1

lemma w4_rec (n : ℕ) : w4 (n + 3) = 2 * w4 (n + 2) + 0 * w4 (n + 1) + 2 * w4 n := by
  simp only [w4, c4_rec]; ring

lemma w4_ratio (n : ℕ) : 0 < w4 n ∧ 47 * w4 n ≤ 20 * w4 (n + 1) ∧ 100 * w4 (n + 1) ≤ 239 * w4 n ∧
    47 * w4 (n + 1) ≤ 20 * w4 (n + 2) ∧ 100 * w4 (n + 2) ≤ 239 * w4 (n + 1) := by
  induction n with
  | zero => norm_num [w4, c4]
  | succ n ih =>
    have := w4_rec n
    simp only [show n + 1 + 1 = n + 2 from rfl, show n + 1 + 2 = n + 3 from rfl]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2]

lemma w4_D (n : ℕ) : |D w4 n| ≤ w4 n := by
  have hr := D_rec w4_rec
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [D, w4, c4]
    | 1 => norm_num [D, w4, c4]
    | 2 => norm_num [D, w4, c4]
    | 3 => norm_num [D, w4, c4]
    | 4 => norm_num [D, w4, c4]
    | 5 => norm_num [D, w4, c4]
    | 6 => norm_num [D, w4, c4]
    | m + 7 =>
      have i0 := ih m (by omega)
      have i1 := ih (m + 1) (by omega)
      have i2 := ih (m + 2) (by omega)
      have r0 := hr m
      have r1 := hr (m + 1)
      have r2 := hr (m + 2)
      have r3 := hr (m + 3)
      have r4 := hr (m + 4)
      have a0 := (w4_ratio m).2.1
      have a1 := (w4_ratio (m + 1)).2.1
      have a2 := (w4_ratio (m + 2)).2.1
      have a3 := (w4_ratio (m + 3)).2.1
      have a4 := (w4_ratio (m + 4)).2.1
      have a5 := (w4_ratio (m + 5)).2.1
      have a6 := (w4_ratio (m + 6)).2.1
      have p0 := (w4_ratio m).1
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      have e : D w4 (m + 7) = 64 * D w4 m - 48 * D w4 (m + 1) - 32 * D w4 (m + 2) := by linarith
      rw [e]
      have t1 := abs_sub (64 * D w4 m - 48 * D w4 (m + 1)) (32 * D w4 (m + 2))
      have t2 := abs_sub (64 * D w4 m) (48 * D w4 (m + 1))
      simp only [abs_mul, Nat.abs_ofNat] at t1 t2
      linarith

lemma c4_window (n : ℕ) : c4 (n + 2) * c4 n < c4 (n + 1) ^ 2 ∧
    c4 (n + 1) ^ 2 ≤ (c4 (n + 2) + 1) * c4 n := by
  match n with
  | 0 => norm_num [c4]
  | 1 => norm_num [c4]
  | 2 => norm_num [c4]
  | m + 3 =>
    have hd := w4_D (m + 3)
    have r := w4_rec (m + 2)
    have b := w4_ratio (m + 2)
    have h1 := neg_abs_le (D w4 (m + 3))
    have h2 := le_abs_self (D w4 (m + 3))
    have hD : D w4 (m + 3) = w4 (m + 3) * w4 (m + 5) - w4 (m + 4) ^ 2 := rfl
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    have k : 9 * (c4 (m + 3) * c4 (m + 5) - c4 (m + 4) ^ 2) =
        D w4 (m + 3) - (w4 (m + 5) - 2 * w4 (m + 4) + w4 (m + 3)) := by
      rw [hD]; simp only [w4]; ring
    have q : 60 ≤ w4 (m + 2) := by
      clear * -
      induction m with
      | zero => norm_num [w4, c4]
      | succ j ih =>
        have := (w4_ratio (j + 2)).2.1
        simp only [Nat.add_assoc, Nat.reduceAdd] at *
        linarith
    have s : 3 * c4 (m + 3) = w4 (m + 3) - 1 := by simp only [w4]; ring
    constructor <;> nlinarith

lemma c4_pos (n : ℕ) : 0 < c4 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [c4]
    | 1 => norm_num [c4]
    | 2 => norm_num [c4]
    | m + 3 => linarith [c4_rec m, ih m (by omega), ih (m + 2) (by omega)]

theorem A019494_iff (a : ℕ → ℤ) : IsStrictT 4 10 a ↔ a = c4 :=
  strict_iff (by rw [c4]) (by rw [c4]) c4_pos c4_window a

/-- A019494: the recurrence encoded by the empirical g.f. -/
theorem A019494_recurrence {a : ℕ → ℤ} (h : IsStrictT 4 10 a) (n : ℕ) :
    a (n + 4) = 3 * a (n + 3) - 2 * a (n + 2) + 2 * a (n + 1) - 2 * a n := by
  rw [(A019494_iff a).mp h]
  linarith [c4_rec n, c4_rec (n + 1)]

/-! ### A020745 = T(3,5) and A020749 = T(5,8) -/

def w5 : ℕ → ℤ
  | 0 => 4
  | 1 => 6
  | 2 => 9
  | n + 3 => w5 (n + 2) + w5 n

lemma w5_rec (n : ℕ) : w5 (n + 3) = 1 * w5 (n + 2) + 0 * w5 (n + 1) + 1 * w5 n := by
  rw [w5]; ring

lemma w5_ratio (n : ℕ) : 0 < w5 (n + 5) ∧ 146 * w5 (n + 5) ≤ 100 * w5 (n + 6) ∧
    100 * w5 (n + 6) ≤ 147 * w5 (n + 5) ∧ 146 * w5 (n + 6) ≤ 100 * w5 (n + 7) ∧
    100 * w5 (n + 7) ≤ 147 * w5 (n + 6) := by
  induction n with
  | zero => norm_num [w5]
  | succ n ih =>
    have := w5_rec (n + 5)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2]

lemma w5_D (n : ℕ) : 5 * |D w5 (n + 5)| ≤ w5 (n + 5) := by
  have hr := D_rec w5_rec
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [D, w5]
    | 1 => norm_num [D, w5]
    | 2 => norm_num [D, w5]
    | m + 3 =>
      have i0 := ih m (by omega)
      have i1 := ih (m + 1) (by omega)
      have r3 := hr (m + 5)
      have a1 := (w5_ratio m).2.1
      have a2 := (w5_ratio (m + 1)).2.1
      have a3 := (w5_ratio (m + 2)).2.1
      have p0 := (w5_ratio m).1
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      have e : D w5 (m + 8) = D w5 (m + 5) - D w5 (m + 6) := by linarith
      rw [e]
      have t1 := abs_sub (D w5 (m + 5)) (D w5 (m + 6))
      linarith

theorem T_3_5_eq : ∀ n, pisotT 3 5 n = w5 n - 1 := by
  refine eq_of_floor (by norm_num [w5]) (by norm_num [w5]) (fun n => ?_) (fun n => ?_)
  · match n with
    | 0 => norm_num [w5]
    | 1 => norm_num [w5]
    | 2 => norm_num [w5]
    | 3 => norm_num [w5]
    | 4 => norm_num [w5]
    | m + 5 =>
      have p : 28 ≤ w5 (m + 5) := by
        induction m with
        | zero => norm_num [w5]
        | succ j ih =>
          have := (w5_ratio j).2.1
          simp only [Nat.add_assoc, Nat.reduceAdd] at *
          linarith
      linarith
  · match n with
    | 0 => norm_num [w5]
    | 1 => norm_num [w5]
    | 2 => norm_num [w5]
    | 3 => norm_num [w5]
    | 4 => norm_num [w5]
    | m + 5 =>
      have p : 28 ≤ w5 (m + 5) := by
        clear * -
        induction m with
        | zero => norm_num [w5]
        | succ j ih =>
          have := (w5_ratio j).2.1
          simp only [Nat.add_assoc, Nat.reduceAdd] at *
          linarith
      have hd := w5_D m
      have b := w5_ratio m
      have h1 := neg_abs_le (D w5 (m + 5))
      have h2 := le_abs_self (D w5 (m + 5))
      have k : (w5 (m + 5) - 1) * (w5 (m + 7) - 1) - (w5 (m + 6) - 1) ^ 2 =
          D w5 (m + 5) - (w5 (m + 7) - 2 * w5 (m + 6) + w5 (m + 5)) := by
        simp only [D, Nat.add_assoc, Nat.reduceAdd]; ring
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      constructor <;> linarith

/-- A020745: the recurrence encoded by the empirical g.f. -/
theorem A020745_recurrence (n : ℕ) :
    pisotT 3 5 (n + 4) = 2 * pisotT 3 5 (n + 3) - pisotT 3 5 (n + 2) + pisotT 3 5 (n + 1)
      - pisotT 3 5 n := by
  simp only [T_3_5_eq]
  linarith [w5_rec n, w5_rec (n + 1)]

theorem T_5_8_eq : ∀ n, pisotT 5 8 n = pisotT 3 5 (n + 1) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => rw [T_3_5_eq]; norm_num [pisotT, w5]
  | one => rw [T_3_5_eq]; norm_num [pisotT, w5]
  | more n ih0 ih1 =>
    rw [pisotT, ih0, ih1]
    conv_rhs => rw [show n + 2 + 1 = (n + 1) + 2 from rfl, pisotT]

/-- A020749: `a(n) = 2*a(n-1) - a(n-2) + a(n-3) - a(n-4)`. -/
theorem A020749_recurrence (n : ℕ) :
    pisotT 5 8 (n + 4) = 2 * pisotT 5 8 (n + 3) - pisotT 5 8 (n + 2) + pisotT 5 8 (n + 1)
      - pisotT 5 8 n := by
  simp only [T_5_8_eq]
  exact A020745_recurrence (n + 1)

/-! ### A018923 = strict T(16,32) -/

def c16 : ℕ → ℤ
  | 0 => 16
  | 1 => 32
  | 2 => 63
  | 3 => 124
  | 4 => 244
  | n + 5 => c16 (n + 4) + c16 (n + 3) + c16 (n + 2) + c16 (n + 1) + c16 n + 1

lemma c16_rec (n : ℕ) : c16 (n + 5) =
    c16 (n + 4) + c16 (n + 3) + c16 (n + 2) + c16 (n + 1) + c16 n + 1 := by rw [c16]

def w16 (n : ℕ) : ℤ := 4 * c16 n + 1

lemma w16_rec (n : ℕ) : w16 (n + 5) =
    w16 (n + 4) + w16 (n + 3) + w16 (n + 2) + w16 (n + 1) + w16 n := by
  simp only [w16, c16_rec]; ring

lemma w16_ratio (n : ℕ) : 0 < w16 (n + 1) ∧ 1960 * w16 (n + 1) ≤ 1000 * w16 (n + 2) ∧
    1000 * w16 (n + 2) ≤ 1972 * w16 (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [w16, c16]
    | 1 => norm_num [w16, c16]
    | 2 => norm_num [w16, c16]
    | 3 => norm_num [w16, c16]
    | m + 4 =>
      have i0 := ih m (by omega)
      have i1 := ih (m + 1) (by omega)
      have i2 := ih (m + 2) (by omega)
      have i3 := ih (m + 3) (by omega)
      have r := w16_rec (m + 1)
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      refine ⟨?_, ?_, ?_⟩ <;>
        linarith [i0.1, i0.2.1, i0.2.2, i1.2.1, i1.2.2, i2.2.1, i2.2.2, i3.2.1, i3.2.2]

lemma w16_minor (n : ℕ) : D w16 (n + 11) = D w16 n - 2 * D w16 (n + 1) + D w16 (n + 2) - D w16 (n + 3) + 2 * D w16 (n + 4) - 7 * D w16 (n + 5) + 9 * D w16 (n + 6) - D w16 (n + 8) - D w16 (n + 9) := by
  have h5 : w16 (n + 5) = w16 n + w16 (n + 1) + w16 (n + 2) + w16 (n + 3) + w16 (n + 4) := by linarith [w16_rec n]
  have h6 : w16 (n + 6) = w16 n + 2 * w16 (n + 1) + 2 * w16 (n + 2) + 2 * w16 (n + 3) + 2 * w16 (n + 4) := by
    have r := w16_rec (n + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h7 : w16 (n + 7) = 2 * w16 n + 3 * w16 (n + 1) + 4 * w16 (n + 2) + 4 * w16 (n + 3) + 4 * w16 (n + 4) := by
    have r := w16_rec (n + 2)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h8 : w16 (n + 8) = 4 * w16 n + 6 * w16 (n + 1) + 7 * w16 (n + 2) + 8 * w16 (n + 3) + 8 * w16 (n + 4) := by
    have r := w16_rec (n + 3)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h9 : w16 (n + 9) = 8 * w16 n + 12 * w16 (n + 1) + 14 * w16 (n + 2) + 15 * w16 (n + 3) + 16 * w16 (n + 4) := by
    have r := w16_rec (n + 4)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h10 : w16 (n + 10) = 16 * w16 n + 24 * w16 (n + 1) + 28 * w16 (n + 2) + 30 * w16 (n + 3) + 31 * w16 (n + 4) := by
    have r := w16_rec (n + 5)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h11 : w16 (n + 11) = 31 * w16 n + 47 * w16 (n + 1) + 55 * w16 (n + 2) + 59 * w16 (n + 3) + 61 * w16 (n + 4) := by
    have r := w16_rec (n + 6)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h12 : w16 (n + 12) = 61 * w16 n + 92 * w16 (n + 1) + 108 * w16 (n + 2) + 116 * w16 (n + 3) + 120 * w16 (n + 4) := by
    have r := w16_rec (n + 7)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h13 : w16 (n + 13) = 120 * w16 n + 181 * w16 (n + 1) + 212 * w16 (n + 2) + 228 * w16 (n + 3) + 236 * w16 (n + 4) := by
    have r := w16_rec (n + 8)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  simp only [D, Nat.add_assoc, Nat.reduceAdd]
  rw [h5, h6, h7, h8, h9, h10, h11, h12, h13]
  ring

lemma w16_D (n : ℕ) : 2 * |D w16 (n + 7)| ≤ w16 (n + 7) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [D, w16, c16]
    | 1 => norm_num [D, w16, c16]
    | 2 => norm_num [D, w16, c16]
    | 3 => norm_num [D, w16, c16]
    | 4 => norm_num [D, w16, c16]
    | 5 => norm_num [D, w16, c16]
    | 6 => norm_num [D, w16, c16]
    | 7 => norm_num [D, w16, c16]
    | 8 => norm_num [D, w16, c16]
    | 9 => norm_num [D, w16, c16]
    | 10 => norm_num [D, w16, c16]
    | m + 11 =>
      have p0 := (w16_ratio (m + 6)).1
      have a0 := (w16_ratio (m + 6)).2.1
      have a1 := (w16_ratio (m + 7)).2.1
      have a2 := (w16_ratio (m + 8)).2.1
      have a3 := (w16_ratio (m + 9)).2.1
      have a4 := (w16_ratio (m + 10)).2.1
      have a5 := (w16_ratio (m + 11)).2.1
      have a6 := (w16_ratio (m + 12)).2.1
      have a7 := (w16_ratio (m + 13)).2.1
      have a8 := (w16_ratio (m + 14)).2.1
      have a9 := (w16_ratio (m + 15)).2.1
      have a10 := (w16_ratio (m + 16)).2.1
      have i0 := ih (m + 0) (by omega)
      have i1 := ih (m + 1) (by omega)
      have i2 := ih (m + 2) (by omega)
      have i3 := ih (m + 3) (by omega)
      have i4 := ih (m + 4) (by omega)
      have i5 := ih (m + 5) (by omega)
      have i6 := ih (m + 6) (by omega)
      have i8 := ih (m + 8) (by omega)
      have i9 := ih (m + 9) (by omega)
      have u0 := le_abs_self (D w16 (m + 7 + 0))
      have l0 := neg_abs_le (D w16 (m + 7 + 0))
      have u1 := le_abs_self (D w16 (m + 7 + 1))
      have l1 := neg_abs_le (D w16 (m + 7 + 1))
      have u2 := le_abs_self (D w16 (m + 7 + 2))
      have l2 := neg_abs_le (D w16 (m + 7 + 2))
      have u3 := le_abs_self (D w16 (m + 7 + 3))
      have l3 := neg_abs_le (D w16 (m + 7 + 3))
      have u4 := le_abs_self (D w16 (m + 7 + 4))
      have l4 := neg_abs_le (D w16 (m + 7 + 4))
      have u5 := le_abs_self (D w16 (m + 7 + 5))
      have l5 := neg_abs_le (D w16 (m + 7 + 5))
      have u6 := le_abs_self (D w16 (m + 7 + 6))
      have l6 := neg_abs_le (D w16 (m + 7 + 6))
      have u8 := le_abs_self (D w16 (m + 7 + 8))
      have l8 := neg_abs_le (D w16 (m + 7 + 8))
      have u9 := le_abs_self (D w16 (m + 7 + 9))
      have l9 := neg_abs_le (D w16 (m + 7 + 9))
      have e := w16_minor (m + 7)
      have g : |D w16 (m + 7 + 11)| ≤ 1 * |D w16 (m + 7 + 0)| + 2 * |D w16 (m + 7 + 1)| + 1 * |D w16 (m + 7 + 2)| + 1 * |D w16 (m + 7 + 3)| + 2 * |D w16 (m + 7 + 4)| + 7 * |D w16 (m + 7 + 5)| + 9 * |D w16 (m + 7 + 6)| + 1 * |D w16 (m + 7 + 8)| + 1 * |D w16 (m + 7 + 9)| := by
        rw [abs_le]
        simp only [Nat.add_assoc, Nat.reduceAdd] at *
        constructor <;> linarith
      clear e u0 l0 u1 l1 u2 l2 u3 l3 u4 l4 u5 l5 u6 l6 u8 l8 u9 l9
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      linarith

lemma c16_window (n : ℕ) : c16 (n + 2) * c16 n < c16 (n + 1) ^ 2 ∧
    c16 (n + 1) ^ 2 ≤ (c16 (n + 2) + 1) * c16 n := by
  match n with
  | 0 => norm_num [c16]
  | 1 => norm_num [c16]
  | 2 => norm_num [c16]
  | 3 => norm_num [c16]
  | 4 => norm_num [c16]
  | 5 => norm_num [c16]
  | 6 => norm_num [c16]
  | m + 7 =>
    have hd := w16_D m
    have b := w16_ratio (m + 6)
    have b' := w16_ratio (m + 7)
    have h1 := neg_abs_le (D w16 (m + 7))
    have h2 := le_abs_self (D w16 (m + 7))
    have k : 16 * (c16 (m + 7) * c16 (m + 9) - c16 (m + 8) ^ 2) =
        D w16 (m + 7) - (w16 (m + 9) - 2 * w16 (m + 8) + w16 (m + 7)) := by
      simp only [D, w16, Nat.add_assoc, Nat.reduceAdd]; ring
    have q : 1000 ≤ w16 (m + 7) := by
      clear * -
      induction m with
      | zero => norm_num [w16, c16]
      | succ j ih =>
        have := (w16_ratio (j + 6)).2.1
        simp only [Nat.add_assoc, Nat.reduceAdd] at *
        linarith
    have s : 4 * c16 (m + 7) = w16 (m + 7) - 1 := by simp only [w16]; ring
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    constructor <;> linarith

lemma c16_pos (n : ℕ) : 0 < c16 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [c16]
    | 1 => norm_num [c16]
    | 2 => norm_num [c16]
    | 3 => norm_num [c16]
    | 4 => norm_num [c16]
    | m + 5 =>
      linarith [c16_rec m, ih m (by omega), ih (m + 1) (by omega), ih (m + 2) (by omega),
        ih (m + 3) (by omega), ih (m + 4) (by omega)]

theorem A018923_iff (a : ℕ → ℤ) : IsStrictT 16 32 a ↔ a = c16 :=
  strict_iff (by rw [c16]) (by rw [c16]) c16_pos c16_window a

/-- A018923: the recurrence encoded by the empirical g.f. -/
theorem A018923_recurrence {a : ℕ → ℤ} (h : IsStrictT 16 32 a) (n : ℕ) :
    a (n + 6) = 2 * a (n + 5) - a n := by
  rw [(A018923_iff a).mp h]
  linarith [c16_rec n, c16_rec (n + 1)]

/-! ### A022039 = strict T(8,65) -/

def c65 : ℕ → ℤ
  | 0 => 8
  | 1 => 65
  | 2 => 528
  | 3 => 4288
  | 4 => 34823
  | 5 => 282798
  | 6 => 2296605
  | n + 7 => 8 * c65 (n + 6) + c65 (n + 5) - c65 (n + 3) - c65 (n + 2) - c65 (n + 1) - c65 n

lemma c65_rec (n : ℕ) : c65 (n + 7) =
    8 * c65 (n + 6) + c65 (n + 5) - c65 (n + 3) - c65 (n + 2) - c65 (n + 1) - c65 n := by
  rw [c65]

lemma c65_ratio (n : ℕ) : 0 < c65 n ∧ 8 * c65 n ≤ c65 (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [c65]
    | 1 => norm_num [c65]
    | 2 => norm_num [c65]
    | 3 => norm_num [c65]
    | 4 => norm_num [c65]
    | 5 => norm_num [c65]
    | m + 6 =>
      have i0 := ih m (by omega)
      have i1 := ih (m + 1) (by omega)
      have i2 := ih (m + 2) (by omega)
      have i3 := ih (m + 3) (by omega)
      have i4 := ih (m + 4) (by omega)
      have i5 := ih (m + 5) (by omega)
      have r := c65_rec m
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      constructor <;> linarith [i0.1, i0.2, i1.2, i2.2, i3.2, i4.2, i5.2]

set_option maxHeartbeats 2000000 in
lemma c65_minor (n : ℕ) : D c65 (n + 21) = D c65 n - D c65 (n + 1) + D c65 (n + 2) + 6 * D c65 (n + 3) - 6 * D c65 (n + 4) + 12 * D c65 (n + 5) - 111 * D c65 (n + 6) - 126 * D c65 (n + 7) + 200 * D c65 (n + 8) - 918 * D c65 (n + 9) - 329 * D c65 (n + 10) + 207 * D c65 (n + 11) + 3335 * D c65 (n + 12) + 4812 * D c65 (n + 13) + 1270 * D c65 (n + 14) + 35489 * D c65 (n + 15) + 4905 * D c65 (n + 16) + 611 * D c65 (n + 17) + 75 * D c65 (n + 18) + D c65 (n + 19) - D c65 (n + 20) := by
  have h7 : c65 (n + 7) = -c65 n - c65 (n + 1) - c65 (n + 2) - c65 (n + 3) + c65 (n + 5) + 8 * c65 (n + 6) := by linarith [c65_rec n]
  have h8 : c65 (n + 8) = -8 * c65 n - 9 * c65 (n + 1) - 9 * c65 (n + 2) - 9 * c65 (n + 3) - c65 (n + 4) + 8 * c65 (n + 5) + 65 * c65 (n + 6) := by
    have r := c65_rec (n + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h9 : c65 (n + 9) = -65 * c65 n - 73 * c65 (n + 1) - 74 * c65 (n + 2) - 74 * c65 (n + 3) - 9 * c65 (n + 4) + 64 * c65 (n + 5) + 528 * c65 (n + 6) := by
    have r := c65_rec (n + 2)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h10 : c65 (n + 10) = -528 * c65 n - 593 * c65 (n + 1) - 601 * c65 (n + 2) - 602 * c65 (n + 3) - 74 * c65 (n + 4) + 519 * c65 (n + 5) + 4288 * c65 (n + 6) := by
    have r := c65_rec (n + 3)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h11 : c65 (n + 11) = -4288 * c65 n - 4816 * c65 (n + 1) - 4881 * c65 (n + 2) - 4889 * c65 (n + 3) - 602 * c65 (n + 4) + 4214 * c65 (n + 5) + 34823 * c65 (n + 6) := by
    have r := c65_rec (n + 4)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h12 : c65 (n + 12) = -34823 * c65 n - 39111 * c65 (n + 1) - 39639 * c65 (n + 2) - 39704 * c65 (n + 3) - 4889 * c65 (n + 4) + 34221 * c65 (n + 5) + 282798 * c65 (n + 6) := by
    have r := c65_rec (n + 5)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h13 : c65 (n + 13) = -282798 * c65 n - 317621 * c65 (n + 1) - 321909 * c65 (n + 2) - 322437 * c65 (n + 3) - 39704 * c65 (n + 4) + 277909 * c65 (n + 5) + 2296605 * c65 (n + 6) := by
    have r := c65_rec (n + 6)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h14 : c65 (n + 14) = -2296605 * c65 n - 2579403 * c65 (n + 1) - 2614226 * c65 (n + 2) - 2618514 * c65 (n + 3) - 322437 * c65 (n + 4) + 2256901 * c65 (n + 5) + 18650749 * c65 (n + 6) := by
    have r := c65_rec (n + 7)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h15 : c65 (n + 15) = -18650749 * c65 n - 20947354 * c65 (n + 1) - 21230152 * c65 (n + 2) - 21264975 * c65 (n + 3) - 2618514 * c65 (n + 4) + 18328312 * c65 (n + 5) + 151462893 * c65 (n + 6) := by
    have r := c65_rec (n + 8)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h16 : c65 (n + 16) = -151462893 * c65 n - 170113642 * c65 (n + 1) - 172410247 * c65 (n + 2) - 172693045 * c65 (n + 3) - 21264975 * c65 (n + 4) + 148844379 * c65 (n + 5) + 1230031456 * c65 (n + 6) := by
    have r := c65_rec (n + 9)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h17 : c65 (n + 17) = -1230031456 * c65 n - 1381494349 * c65 (n + 1) - 1400145098 * c65 (n + 2) - 1402441703 * c65 (n + 3) - 172693045 * c65 (n + 4) + 1208766481 * c65 (n + 5) + 9989096027 * c65 (n + 6) := by
    have r := c65_rec (n + 10)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h18 : c65 (n + 18) = -9989096027 * c65 n - 11219127483 * c65 (n + 1) - 11370590376 * c65 (n + 2) - 11389241125 * c65 (n + 3) - 1402441703 * c65 (n + 4) + 9816402982 * c65 (n + 5) + 81121534697 * c65 (n + 6) := by
    have r := c65_rec (n + 11)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h19 : c65 (n + 19) = -81121534697 * c65 n - 91110630724 * c65 (n + 1) - 92340662180 * c65 (n + 2) - 92492125073 * c65 (n + 3) - 11389241125 * c65 (n + 4) + 79719092994 * c65 (n + 5) + 658788680558 * c65 (n + 6) := by
    have r := c65_rec (n + 12)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h20 : c65 (n + 20) = -658788680558 * c65 n - 739910215255 * c65 (n + 1) - 749899311282 * c65 (n + 2) - 751129342738 * c65 (n + 3) - 92492125073 * c65 (n + 4) + 647399439433 * c65 (n + 5) + 5350028537458 * c65 (n + 6) := by
    have r := c65_rec (n + 13)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h21 : c65 (n + 21) = -5350028537458 * c65 n - 6008817218016 * c65 (n + 1) - 6089938752713 * c65 (n + 2) - 6099927848740 * c65 (n + 3) - 751129342738 * c65 (n + 4) + 5257536412385 * c65 (n + 5) + 43447627739097 * c65 (n + 6) := by
    have r := c65_rec (n + 14)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h22 : c65 (n + 22) = -43447627739097 * c65 n - 48797656276555 * c65 (n + 1) - 49456444957113 * c65 (n + 2) - 49537566491810 * c65 (n + 3) - 6099927848740 * c65 (n + 4) + 42696498396359 * c65 (n + 5) + 352838558325161 * c65 (n + 6) := by
    have r := c65_rec (n + 15)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  have h23 : c65 (n + 23) = -352838558325161 * c65 n - 396286186064258 * c65 (n + 1) - 401636214601716 * c65 (n + 2) - 402295003282274 * c65 (n + 3) - 49537566491810 * c65 (n + 4) + 346738630476421 * c65 (n + 5) + 2865404964997647 * c65 (n + 6) := by
    have r := c65_rec (n + 16)
    simp only [Nat.add_assoc, Nat.reduceAdd] at r
    linarith
  simp only [D, Nat.add_assoc, Nat.reduceAdd]
  rw [h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23]
  ring

lemma c65_base : ∀ k < 22, D c65 (k + 12) < 0 ∧ 8 * D c65 (k + 12) ≤ D c65 (k + 13) ∧
    D c65 (k + 13) ≤ 6 * D c65 (k + 12) := by decide +kernel

lemma c65_D (n : ℕ) : D c65 (n + 12) < 0 ∧ 8 * D c65 (n + 12) ≤ D c65 (n + 13) ∧
    D c65 (n + 13) ≤ 6 * D c65 (n + 12) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 22
    · exact c65_base n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 22 := ⟨n - 22, by omega⟩
    obtain ⟨p0, u0, l0⟩ := ih (m + 0) (by omega)
    obtain ⟨p1, u1, l1⟩ := ih (m + 1) (by omega)
    obtain ⟨p2, u2, l2⟩ := ih (m + 2) (by omega)
    obtain ⟨p3, u3, l3⟩ := ih (m + 3) (by omega)
    obtain ⟨p4, u4, l4⟩ := ih (m + 4) (by omega)
    obtain ⟨p5, u5, l5⟩ := ih (m + 5) (by omega)
    obtain ⟨p6, u6, l6⟩ := ih (m + 6) (by omega)
    obtain ⟨p7, u7, l7⟩ := ih (m + 7) (by omega)
    obtain ⟨p8, u8, l8⟩ := ih (m + 8) (by omega)
    obtain ⟨p9, u9, l9⟩ := ih (m + 9) (by omega)
    obtain ⟨p10, u10, l10⟩ := ih (m + 10) (by omega)
    obtain ⟨p11, u11, l11⟩ := ih (m + 11) (by omega)
    obtain ⟨p12, u12, l12⟩ := ih (m + 12) (by omega)
    obtain ⟨p13, u13, l13⟩ := ih (m + 13) (by omega)
    obtain ⟨p14, u14, l14⟩ := ih (m + 14) (by omega)
    obtain ⟨p15, u15, l15⟩ := ih (m + 15) (by omega)
    obtain ⟨p16, u16, l16⟩ := ih (m + 16) (by omega)
    obtain ⟨p17, u17, l17⟩ := ih (m + 17) (by omega)
    obtain ⟨p18, u18, l18⟩ := ih (m + 18) (by omega)
    obtain ⟨p19, u19, l19⟩ := ih (m + 19) (by omega)
    obtain ⟨p20, u20, l20⟩ := ih (m + 20) (by omega)
    obtain ⟨p21, u21, l21⟩ := ih (m + 21) (by omega)
    have r0 := c65_minor (m + 12)
    have r1 := c65_minor (m + 13)
    have r2 := c65_minor (m + 14)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma c65_window (n : ℕ) : c65 (n + 2) * c65 n < c65 (n + 1) ^ 2 ∧
    c65 (n + 1) ^ 2 ≤ (c65 (n + 2) + 1) * c65 n := by
  match n with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | 6 => decide +kernel
  | 7 => decide +kernel
  | 8 => decide +kernel
  | 9 => decide +kernel
  | 10 => decide +kernel
  | 11 => decide +kernel
  | m + 12 =>
    have q : -D c65 (m + 12) ≤ c65 (m + 12) := by
      induction m with
      | zero => decide +kernel
      | succ j ih =>
        have h1 := (c65_D j).2.1
        have h2 := (c65_ratio (j + 12)).2
        simp only [Nat.add_assoc, Nat.reduceAdd] at *
        linarith
    have p := (c65_D m).1
    simp only [D, Nat.add_assoc, Nat.reduceAdd] at *
    constructor <;> linarith

theorem A022039_iff (a : ℕ → ℤ) : IsStrictT 8 65 a ↔ a = c65 :=
  strict_iff (by rw [c65]) (by rw [c65]) (fun n => (c65_ratio n).1) c65_window a

/-- A022039: the recurrence encoded by the empirical g.f. -/
theorem A022039_recurrence {a : ℕ → ℤ} (h : IsStrictT 8 65 a) (n : ℕ) :
    a (n + 7) = 8 * a (n + 6) + a (n + 5) - a (n + 3) - a (n + 2) - a (n + 1) - a n := by
  rw [(A022039_iff a).mp h]
  exact c65_rec n

/-! ### A020750 = T(5,9)

The characteristic polynomial is `(x-1)(x^4-x^3-x^2-x+1)`, whose quartic factor is a Salem
polynomial, so the error does not decay. With `s = (1+√13)/2`, `w = A + e` where
`A (n+2) = s A (n+1) - A n` grows and `e (n+2) = (1-s) e (n+1) - e n` is bounded because
`e (n+1)^2 - (1-s) e n e (n+1) + e n^2` is constant. -/

def w9 : ℕ → ℤ
  | 0 => 6
  | 1 => 10
  | 2 => 17
  | 3 => 29
  | n + 4 => w9 (n + 3) + w9 (n + 2) + w9 (n + 1) - w9 n

lemma w9_rec (n : ℕ) : w9 (n + 4) = w9 (n + 3) + w9 (n + 2) + w9 (n + 1) - w9 n := by rw [w9]

noncomputable def s13 : ℝ := (1 + √13) / 2

lemma s13_sq : s13 ^ 2 = s13 + 3 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)
  unfold s13; linear_combination h / 4

lemma s13_bounds : 230277 / 100000 < s13 ∧ s13 < 230278 / 100000 := by
  have h0 : 0 < s13 := by unfold s13; positivity
  constructor <;> nlinarith [s13_sq]

noncomputable def A9 : ℕ → ℝ
  | 0 => (22 * s13 + 28) / 13
  | 1 => (36 * s13 + 47) / 13
  | n + 2 => s13 * A9 (n + 1) - A9 n

noncomputable def e9 : ℕ → ℝ
  | 0 => (50 - 22 * s13) / 13
  | 1 => (83 - 36 * s13) / 13
  | n + 2 => (1 - s13) * e9 (n + 1) - e9 n

lemma A9_rec (n : ℕ) : A9 (n + 2) = s13 * A9 (n + 1) - A9 n := by rw [A9]

lemma e9_rec (n : ℕ) : e9 (n + 2) = (1 - s13) * e9 (n + 1) - e9 n := by rw [e9]

lemma w9_split (n : ℕ) : (w9 n : ℝ) = A9 n + e9 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp only [w9, A9, e9]; push_cast; ring
    | 1 => simp only [w9, A9, e9]; push_cast; ring
    | 2 => simp only [w9, A9, e9]; push_cast; linear_combination (-72 / 13 : ℝ) * s13_sq
    | 3 =>
      simp only [w9, A9, e9]; push_cast
      linear_combination (-158 / 13 : ℝ) * s13_sq
    | m + 4 =>
      have i0 := ih m (by omega)
      have i1 := ih (m + 1) (by omega)
      have i2 := ih (m + 2) (by omega)
      have i3 := ih (m + 3) (by omega)
      have a2 := A9_rec m
      have a3 := A9_rec (m + 1)
      have a4 := A9_rec (m + 2)
      have b2 := e9_rec m
      have b3 := e9_rec (m + 1)
      have b4 := e9_rec (m + 2)
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      rw [w9_rec]; push_cast
      rw [i0, i1, i2, i3, a4, b4, a3, b3, a2, b2]
      linear_combination (-(s13 * A9 (m + 1)) + A9 m + s13 * e9 (m + 1) + e9 m - e9 (m + 1))
        * s13_sq

lemma e9_inv (n : ℕ) :
    e9 (n + 1) ^ 2 - (1 - s13) * e9 n * e9 (n + 1) + e9 n ^ 2 = (10 * s13 - 23) / 13 := by
  induction n with
  | zero => simp only [e9]; linear_combination ((792 * s13 - 1846) / 169 : ℝ) * s13_sq
  | succ n ih => rw [← ih, show n + 1 + 1 = n + 2 from rfl, e9_rec]; ring

lemma A9_inv (n : ℕ) :
    A9 (n + 1) ^ 2 - s13 * A9 n * A9 (n + 1) + A9 n ^ 2 = -(10 * s13 + 13) / 13 := by
  induction n with
  | zero => simp only [A9]; linear_combination ((-792 * s13 - 1054) / 169 : ℝ) * s13_sq
  | succ n ih => rw [← ih, show n + 1 + 1 = n + 2 from rfl, A9_rec]; ring

lemma e9_bounds (n : ℕ) : |e9 n| ≤ 7 / 100 ∧ |e9 (n + 1)| ≤ 7 / 100 ∧
    |19656 / 10000 * e9 n - 47470 / 10000 * e9 (n + 1)| ≤ 38 / 100 := by
  have h := e9_inv n
  obtain ⟨l, u⟩ := s13_bounds
  set x := e9 n
  set y := e9 (n + 1)
  have hq : y ^ 2 + 13027 / 10000 * x * y + x ^ 2 ≤ 2140 / 1000000 + (x ^ 2 + y ^ 2) / 10000 := by
    nlinarith [sq_nonneg (x + y), sq_nonneg (x - y)]
  refine ⟨?_, ?_, ?_⟩
  · apply abs_le_of_sq_le_sq _ (by norm_num)
    nlinarith [sq_nonneg (y + 13027 / 20000 * x), sq_nonneg y, sq_nonneg x]
  · apply abs_le_of_sq_le_sq _ (by norm_num)
    nlinarith [sq_nonneg (x + 13027 / 20000 * y), sq_nonneg y, sq_nonneg x]
  · apply abs_le_of_sq_le_sq _ (by norm_num)
    have hs : x ^ 2 + y ^ 2 ≤ 1 / 100 := by
      nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
    nlinarith [sq_nonneg (x + 839 / 1000 * y), sq_nonneg y, sq_nonneg x]

lemma A9_ratio (n : ℕ) : 100 ≤ A9 (n + 6) ∧ 17219 / 10000 * A9 (n + 6) ≤ A9 (n + 7) ∧
    A9 (n + 7) ≤ 17222 / 10000 * A9 (n + 6) := by
  obtain ⟨l, u⟩ := s13_bounds
  induction n with
  | zero =>
    have h6 : A9 6 = w9 6 - e9 6 := by rw [w9_split]; ring
    have h7 : A9 7 = w9 7 - e9 7 := by rw [w9_split]; ring
    have k0 : e9 0 = (50 - 22 * s13) / 13 := by rw [e9]
    have k1 : e9 1 = (83 - 36 * s13) / 13 := by rw [e9]
    have k2 : e9 2 = (141 - 61*s13)/13 := by
      rw [e9_rec 0, k1, k0]; linear_combination (36/13 : ℝ) * s13_sq
    have k3 : e9 3 = (241 - 105*s13)/13 := by
      rw [e9_rec 1, k2, k1]; linear_combination (61/13 : ℝ) * s13_sq
    have k4 : e9 4 = 5*(83 - 36*s13)/13 := by
      rw [e9_rec 2, k3, k2]; linear_combination (105/13 : ℝ) * s13_sq
    have k5 : e9 5 = 2*(357 - 155*s13)/13 := by
      rw [e9_rec 3, k4, k3]; linear_combination (180/13 : ℝ) * s13_sq
    have k6 : e9 6 = (1229 - 534*s13)/13 := by
      rw [e9_rec 4, k5, k4]; linear_combination (310/13 : ℝ) * s13_sq
    have k7 : e9 7 = (2117 - 919*s13)/13 := by
      rw [e9_rec 5, k6, k5]; linear_combination (534/13 : ℝ) * s13_sq
    rw [k6] at h6
    rw [k7] at h7
    norm_num [w9] at h6 h7
    simp only [Nat.zero_add]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  | succ n ih =>
    obtain ⟨p, a, b⟩ := ih
    have r := A9_rec (n + 6)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    refine ⟨by linarith, ?_, ?_⟩ <;> rw [r] <;> nlinarith

set_option maxHeartbeats 2000000 in
lemma w9_window (n : ℕ) : (w9 (n + 2) - 1) * (w9 n - 1) ≤ (w9 (n + 1) - 1) ^ 2 ∧
    (w9 (n + 1) - 1) ^ 2 < (w9 (n + 2) - 1 + 1) * (w9 n - 1) := by
  match n with
  | 0 => norm_num [w9]
  | 1 => norm_num [w9]
  | 2 => norm_num [w9]
  | 3 => norm_num [w9]
  | 4 => norm_num [w9]
  | 5 => norm_num [w9]
  | m + 6 =>
    obtain ⟨l, u⟩ := s13_bounds
    obtain ⟨p, a, b⟩ := A9_ratio m
    obtain ⟨hx, hy, hl⟩ := e9_bounds (m + 6)
    have hA := A9_inv (m + 6)
    have hE := e9_inv (m + 6)
    have w0 := w9_split (m + 6)
    have w1 := w9_split (m + 7)
    have w2 := w9_split (m + 8)
    have rA := A9_rec (m + 6)
    have rE := e9_rec (m + 6)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    rw [rA, rE] at w2
    set P := A9 (m + 6)
    set R := A9 (m + 7)
    set x := e9 (m + 6)
    set y := e9 (m + 7)
    rw [abs_le] at hx hy hl
    obtain ⟨x1, x2⟩ := hx
    obtain ⟨y1, y2⟩ := hy
    obtain ⟨l1, l2⟩ := hl
    obtain ⟨d, hd⟩ : ∃ d, R = 17221 / 10000 * P + d := ⟨R - 17221 / 10000 * P, by ring⟩
    have d1 : -(2 / 10000 * P) ≤ d := by linarith
    have d2 : d ≤ 2 / 10000 * P := by linarith
    have key : ((w9 (m + 8) : ℝ) - 1) * (w9 (m + 6) - 1) - (w9 (m + 7) - 1) ^ 2 =
        (x * (s13 * R - 2 * P) + y * ((1 - s13) * P - 2 * R)) + (10 * s13 + 13) / 13
          - (10 * s13 - 23) / 13 - (s13 - 2) * R - (-1 - s13) * y := by
      rw [w0, w1, w2]; linear_combination -hA - hE
    have z1 : |x * (s13 * R - 2 * P) - 19656 / 10000 * x * P| ≤ 1 / 1000 * P := by
      have : x * (s13 * R - 2 * P) - 19656 / 10000 * x * P =
        x * (s13 * R - 39656 / 10000 * P) := by ring
      rw [this, abs_mul]
      have g : |s13 * R - 39656 / 10000 * P| ≤ 1 / 100 * P := by
        rw [abs_le]; constructor <;> nlinarith
      have g' : |x| ≤ 7 / 100 := abs_le.mpr ⟨x1, x2⟩
      nlinarith [abs_nonneg x, abs_nonneg (s13 * R - 39656 / 10000 * P)]
    have z2 : |y * ((1 - s13) * P - 2 * R) + 47470 / 10000 * y * P| ≤ 1 / 1000 * P := by
      have : y * ((1 - s13) * P - 2 * R) + 47470 / 10000 * y * P =
        y * ((1 - s13) * P - 2 * R + 47470 / 10000 * P) := by ring
      rw [this, abs_mul]
      have g : |(1 - s13) * P - 2 * R + 47470 / 10000 * P| ≤ 1 / 100 * P := by
        rw [abs_le]; constructor <;> nlinarith
      have g' : |y| ≤ 7 / 100 := abs_le.mpr ⟨y1, y2⟩
      nlinarith [abs_nonneg y, abs_nonneg ((1 - s13) * P - 2 * R + 47470 / 10000 * P)]
    rw [abs_le] at z1 z2
    have z3 : 19656 / 10000 * x * P - 47470 / 10000 * y * P ≤ 38 / 100 * P := by nlinarith
    have z4 : -(38 / 100 * P) ≤ 19656 / 10000 * x * P - 47470 / 10000 * y * P := by nlinarith
    have z5 : 52 / 100 * P ≤ (s13 - 2) * R := by nlinarith
    have z6 : (s13 - 2) * R ≤ 53 / 100 * P := by nlinarith
    have z7 : -1 ≤ (-1 - s13) * y := by nlinarith
    have z8 : (-1 - s13) * y ≤ 1 := by nlinarith
    constructor
    · have : ((w9 (m + 8) : ℝ) - 1) * (w9 (m + 6) - 1) ≤ (w9 (m + 7) - 1) ^ 2 := by
        linarith [z1.1, z1.2, z2.1, z2.2]
      exact_mod_cast this
    · have : ((w9 (m + 7) : ℝ) - 1) ^ 2 < (w9 (m + 8) - 1 + 1) * (w9 (m + 6) - 1) := by
        linarith [z1.1, z1.2, z2.1, z2.2]
      exact_mod_cast this

lemma w9_ge (n : ℕ) : 6 ≤ w9 n := by
  match n with
  | 0 => norm_num [w9]
  | 1 => norm_num [w9]
  | 2 => norm_num [w9]
  | 3 => norm_num [w9]
  | 4 => norm_num [w9]
  | 5 => norm_num [w9]
  | m + 6 =>
    have h := w9_split (m + 6)
    have a := (A9_ratio m).1
    have b := (abs_le.mp (e9_bounds (m + 6)).1).1
    have : (6 : ℝ) ≤ w9 (m + 6) := by linarith
    exact_mod_cast this

theorem T_5_9_eq : ∀ n, pisotT 5 9 n = w9 n - 1 :=
  eq_of_floor (by norm_num [w9]) (by norm_num [w9]) (fun n => by linarith [w9_ge n]) w9_window

/-- A020750: `a(n) = 2*a(n-1) - 2*a(n-4) + a(n-5)`. -/
theorem A020750_recurrence (n : ℕ) :
    pisotT 5 9 (n + 5) = 2 * pisotT 5 9 (n + 4) - 2 * pisotT 5 9 (n + 1) + pisotT 5 9 n := by
  simp only [T_5_9_eq]
  linarith [w9_rec n, w9_rec (n + 1)]

/-! ### Generating functions, as printed on the entries -/

open PowerSeries in
lemma gf7 {a : ℕ → ℤ} (p1 p2 p3 p4 p5 p6 p7 : ℤ)
    (h : ∀ n, a (n + 7) = p1 * a (n + 6) + p2 * a (n + 5) + p3 * a (n + 4) + p4 * a (n + 3) + p5 * a (n + 2) + p6 * a (n + 1) + p7 * a n) :
    (mk a) * (1 - C p1 * X ^ 1 - C (p2) * X ^ 2 - C (p3) * X ^ 3 - C (p4) * X ^ 4 - C (p5) * X ^ 5 - C (p6) * X ^ 6 - C (p7) * X ^ 7) =
      C (a 0) * X ^ 0 + C (a 1 - p1 * a 0) * X ^ 1 + C (a 2 - p1 * a 1 - p2 * a 0) * X ^ 2 + C (a 3 - p1 * a 2 - p2 * a 1 - p3 * a 0) * X ^ 3 + C (a 4 - p1 * a 3 - p2 * a 2 - p3 * a 1 - p4 * a 0) * X ^ 4 + C (a 5 - p1 * a 4 - p2 * a 3 - p3 * a 2 - p4 * a 1 - p5 * a 0) * X ^ 5 + C (a 6 - p1 * a 5 - p2 * a 4 - p3 * a 3 - p4 * a 2 - p5 * a 1 - p6 * a 0) * X ^ 6 := by
  have e : (mk a) * (1 - C p1 * X ^ 1 - C (p2) * X ^ 2 - C (p3) * X ^ 3 - C (p4) * X ^ 4 - C (p5) * X ^ 5 - C (p6) * X ^ 6 - C (p7) * X ^ 7) =
      mk a - C p1 * (mk a * X ^ 1) - C (p2) * (mk a * X ^ 2) - C (p3) * (mk a * X ^ 3) - C (p4) * (mk a * X ^ 4) - C (p5) * (mk a * X ^ 5) - C (p6) * (mk a * X ^ 6) - C (p7) * (mk a * X ^ 7) := by ring
  rw [e]
  ext n
  match n with
  | 0 => simp [-eq_intCast, coeff_mul_X_pow', coeff_X_pow, coeff_C]
  | 1 => simp [-eq_intCast, coeff_mul_X_pow', coeff_X_pow, coeff_C]
  | 2 => simp [-eq_intCast, coeff_mul_X_pow', coeff_X_pow, coeff_C]
  | 3 => simp [-eq_intCast, coeff_mul_X_pow', coeff_X_pow, coeff_C]
  | 4 => simp [-eq_intCast, coeff_mul_X_pow', coeff_X_pow, coeff_C]
  | 5 => simp [-eq_intCast, coeff_mul_X_pow', coeff_X_pow, coeff_C]
  | 6 => simp [-eq_intCast, coeff_mul_X_pow', coeff_X_pow, coeff_C]
  | m + 7 =>
    simp [-eq_intCast, coeff_mul_X_pow', coeff_X_pow, coeff_C, h m]
    ring

open PowerSeries in
/-- A010920: g.f. `(3-2x)/(1-5x+3x^2)`. -/
theorem A010920_gf :
    (mk (pisotT 3 13)) * (1 - 5 * X + 3 * X ^ 2) = 3 - 2 * X := by
  have h := gf7 (a := (pisotT 3 13)) (5) (-3) (0) (0) (0) (0) (0)
    (fun n => by have r := A010920_recurrence (n + 5); simp only [Nat.add_assoc, Nat.reduceAdd] at r; linarith)
  simp only [T_3_13_eq] at h ⊢
  norm_num [c13] at h ⊢
  linear_combination h

open PowerSeries in
/-- A048580: g.f. `(3-2x)/(1-4x+2x^2)`. -/
theorem A048580_gf :
    (mk (pisotL 3 10)) * (1 - 4 * X + 2 * X ^ 2) = 3 - 2 * X := by
  have h := gf7 (a := (pisotL 3 10)) (4) (-2) (0) (0) (0) (0) (0)
    (fun n => by have r := A048580_recurrence (n + 5); simp only [Nat.add_assoc, Nat.reduceAdd] at r; linarith)
  simp only [L_3_10_eq] at h ⊢
  norm_num [c10] at h ⊢
  linear_combination h

open PowerSeries in
/-- A019489: g.f. `-(x^3-x^2+2x-3)/((x-1)(x^3+2x-1))`. -/
theorem A019489_gf {a : ℕ → ℤ} (ha : IsStrictT 3 7 a) :
    (mk a) * ((X - 1) * (X ^ 3 + 2 * X - 1)) = -(X ^ 3 - X ^ 2 + 2 * X - 3) := by
  have h := gf7 (a := a) (3) (-2) (1) (-1) (0) (0) (0)
    (fun n => by have r := A019489_recurrence ha (n + 3); simp only [Nat.add_assoc, Nat.reduceAdd] at r; linarith)
  rw [(A019489_iff a).mp ha] at h ⊢
  norm_num [c7] at h ⊢
  linear_combination h

open PowerSeries in
/-- A019494: g.f. `(4-2x+2x^2-3x^3)/(1-3x+2x^2-2x^3+2x^4)`. -/
theorem A019494_gf {a : ℕ → ℤ} (ha : IsStrictT 4 10 a) :
    (mk a) * (1 - 3 * X + 2 * X ^ 2 - 2 * X ^ 3 + 2 * X ^ 4) = 4 - 2 * X + 2 * X ^ 2 - 3 * X ^ 3 := by
  have h := gf7 (a := a) (3) (-2) (2) (-2) (0) (0) (0)
    (fun n => by have r := A019494_recurrence ha (n + 3); simp only [Nat.add_assoc, Nat.reduceAdd] at r; linarith)
  rw [(A019494_iff a).mp ha] at h ⊢
  norm_num [c4] at h ⊢
  linear_combination h

open PowerSeries in
/-- A020745: g.f. `(3-x+x^2-2x^3)/(1-x)/(1-x-x^3)`. -/
theorem A020745_gf :
    (mk (pisotT 3 5)) * ((1 - X) * (1 - X - X ^ 3)) = 3 - X + X ^ 2 - 2 * X ^ 3 := by
  have h := gf7 (a := (pisotT 3 5)) (2) (-1) (1) (-1) (0) (0) (0)
    (fun n => by have r := A020745_recurrence (n + 3); simp only [Nat.add_assoc, Nat.reduceAdd] at r; linarith)
  simp only [T_3_5_eq] at h ⊢
  norm_num [w5] at h ⊢
  linear_combination h

open PowerSeries in
/-- A018923: g.f. `-(8x^5+4x^4+2x^3+x^2-16)/((x-1)(x^5+x^4+x^3+x^2+x-1))`. -/
theorem A018923_gf {a : ℕ → ℤ} (ha : IsStrictT 16 32 a) :
    (mk a) * ((X - 1) * (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X - 1)) = -(8 * X ^ 5 + 4 * X ^ 4 + 2 * X ^ 3 + X ^ 2 - 16) := by
  have h := gf7 (a := a) (2) (0) (0) (0) (0) (-1) (0)
    (fun n => by have r := A018923_recurrence ha (n + 1); simp only [Nat.add_assoc, Nat.reduceAdd] at r; linarith)
  rw [(A018923_iff a).mp ha] at h ⊢
  norm_num [c16] at h ⊢
  linear_combination h

open PowerSeries in
/-- A022039: g.f. `-(x^6+x^5+x^4+x^3-x-8)/(x^7+x^6+x^5+x^4-x^2-8x+1)`. -/
theorem A022039_gf {a : ℕ → ℤ} (ha : IsStrictT 8 65 a) :
    (mk a) * (X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 - X ^ 2 - 8 * X + 1) = -(X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 - X - 8) := by
  have h := gf7 (a := a) (8) (1) (0) (-1) (-1) (-1) (-1)
    (fun n => by linarith [A022039_recurrence ha n])
  rw [(A022039_iff a).mp ha] at h ⊢
  norm_num [c65] at h ⊢
  linear_combination h

end PisotTL

#print axioms PisotTL.A010920_recurrence
#print axioms PisotTL.A010920_gf
#print axioms PisotTL.A048580_recurrence
#print axioms PisotTL.A048580_gf
#print axioms PisotTL.A020736_recurrence
#print axioms PisotTL.A019489_recurrence
#print axioms PisotTL.A019489_gf
#print axioms PisotTL.A019494_recurrence
#print axioms PisotTL.A019494_gf
#print axioms PisotTL.A020745_recurrence
#print axioms PisotTL.A020745_gf
#print axioms PisotTL.A020749_recurrence
#print axioms PisotTL.A018923_recurrence
#print axioms PisotTL.A018923_gf
#print axioms PisotTL.A022039_recurrence
#print axioms PisotTL.A022039_gf
#print axioms PisotTL.A020750_recurrence
