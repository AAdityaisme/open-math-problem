-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# The horizontal period of Lengyel transfer games

Danai, Ellis, Thanatipanonda, *Two Dimensional Subtraction -- Transfer Games*, arXiv:2602.14325v2,
main conjecture (label `conjecture - main2`). Positions are `ℕ × ℕ`; from `(x, y)` a player moves to
`(x, y - b)`, `(x - x₁, y + y₁)` or `(x - x₂, y + y₂)`. Main theorem: `horizontal_period`.
-/

namespace LengyelTransferPeriod

/-- Moves of the game `L(b; x₁, y₁; x₂, y₂)`: add `(0,-b)`, `(-x₁,y₁)` or `(-x₂,y₂)`, staying in `ℕ²`. -/
def Move (b x₁ y₁ x₂ y₂ : ℕ) (p q : ℕ × ℕ) : Prop :=
  (b ≤ p.2 ∧ q = (p.1, p.2 - b)) ∨
  (x₁ ≤ p.1 ∧ q = (p.1 - x₁, p.2 + y₁)) ∨
  (x₂ ≤ p.1 ∧ q = (p.1 - x₂, p.2 + y₂))

/-- `g` is the nim-value function: `g p` is the least value not taken by an option of `p`. -/
def IsNimValue (b x₁ y₁ x₂ y₂ : ℕ) (g : ℕ × ℕ → ℕ) : Prop :=
  ∀ p, g p = sInf {n | ∀ q, Move b x₁ y₁ x₂ y₂ p q → g q ≠ n}

/-- `p` is an (eventual) horizontal period of `g`. -/
def IsHorizontalPeriod (g : ℕ × ℕ → ℕ) (p : ℕ) : Prop :=
  0 < p ∧ ∃ X, ∀ x, X ≤ x → ∀ y, g (x + p, y) = g (x, y)

/-- The cases the conjecture excludes, for `L(b; x₁, 0; x₂, y₂)`. -/
def Excluded (b x₁ x₂ y₂ : ℕ) : Prop :=
  ((∃ k, Odd k ∧ x₂ = k * x₁) ∧ y₂ = 0) ∨
  ((∃ k, Even k ∧ x₂ = k * x₁) ∧ y₂ = b) ∨
  (∃ k, Odd k ∧ x₁ = k * x₂ ∧ ∃ m, Even m ∧ k * y₂ = m * b) ∨
  (∃ k, Even k ∧ x₁ = k * x₂ ∧ ∃ m, Odd m ∧ k * y₂ = m * b) ∨
  (Odd b ∧ x₁ = 1 ∧ x₂ = 1 ∧ y₂ + 1 = b) ∨
  (Odd b ∧ x₁ = 1 ∧ x₂ = 1 ∧ y₂ = b + 1) ∨
  (x₁ = 1 ∧ x₂ = 1 ∧ y₂ = b) ∨
  (b = 1 ∧ Odd x₁ ∧ (x₂ = x₁ + 1 ∨ x₂ + 1 = x₁) ∧ y₂ = 1) ∨
  (b = 2 ∧ x₁ = 2 ∧ x₂ = 3 ∧ (y₂ = 1 ∨ y₂ = 3)) ∨
  (b = 3 ∧ x₁ = 3 ∧ x₂ = 2 ∧ (y₂ = 1 ∨ y₂ = 5))

/-! ### The default column -/

def D (b z : ℤ) : ℕ := if z % (2 * b) < b then 0 else 1

lemma D_per (b z k : ℤ) : D b (z + 2 * b * k) = D b z := by
  simp [D, Int.add_mul_emod_self_left]

lemma D_lo {b z : ℤ} (h : 0 ≤ z) (h' : z < b) : D b z = 0 := by
  rw [D, Int.emod_eq_of_lt h (by omega), ite_eq_left h']

lemma D_hi {b z : ℤ} (h : b ≤ z) (h' : z < 2 * b) (hb : 0 < b) : D b z = 1 := by
  rw [D, Int.emod_eq_of_lt (by omega) h', ite_eq_right (by omega)]

lemma D_neg {b z : ℤ} (h : -b ≤ z) (h' : z < 0) : D b z = 1 := by
  rw [← D_per b z 1]; exact D_hi (by omega) (by omega) (by omega)

lemma D_le (b z : ℤ) : D b z ≤ 1 := by unfold D; split_ifs <;> omega

/-- Every `z` is `r + 2bk` with `0 ≤ r < 2b`. -/
lemma rep {b : ℤ} (hb : 0 < b) (z : ℤ) : ∃ r k, 0 ≤ r ∧ r < 2 * b ∧ z = r + 2 * b * k :=
  ⟨z % (2 * b), z / (2 * b), Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega),
    (Int.emod_add_mul_ediv z (2 * b)).symm⟩

lemma D_add_b {b : ℤ} (hb : 0 < b) (z : ℤ) : D b (z + b) = 1 - D b z := by
  obtain ⟨r, k, h0, h1, rfl⟩ := rep hb z
  rw [show r + 2 * b * k + b = (r + b) + 2 * b * k by ring, D_per, D_per]
  rcases lt_or_ge r b with h | h
  · rw [D_lo h0 h, D_hi (by omega) (by omega) hb]
  · rw [D_hi h h1 hb, ← D_per b _ (-1), D_lo (by omega) (by omega)]

lemma D_refl {b : ℤ} (hb : 0 < b) (z : ℤ) : D b (b - 1 - z) = D b z := by
  obtain ⟨r, k, h0, h1, rfl⟩ := rep hb z
  rw [show b - 1 - (r + 2 * b * k) = (b - 1 - r) + 2 * b * (-k) by ring, D_per, D_per]
  rcases lt_or_ge r b with h | h
  · rw [D_lo h0 h, D_lo (by omega) (by omega)]
  · rw [D_hi h h1 hb, D_neg (by omega) (by omega)]

/-- `2b` is the exact period of `D`. -/
lemma D_exact {b t : ℤ} (hb : 0 < b) (h : ∀ z, D b (z + t) = D b z) : 2 * b ∣ t := by
  obtain ⟨r, k, h0, h1, rfl⟩ := rep hb t
  have h' : ∀ z, D b (z + r) = D b z := fun z => by
    rw [← h z, ← add_assoc, D_per]
  rcases h0.eq_or_lt with h2 | h2
  · subst h2; simp
  · exfalso
    have e0 := h' 0
    rw [zero_add, D_lo le_rfl hb] at e0
    have h3 : r < b := by
      by_contra h3; rw [D_hi (by omega) h1 hb] at e0; omega
    have e1 := h' (b - r)
    rw [sub_add_cancel, D_hi le_rfl (by omega) hb, D_lo (by omega) (by omega)] at e1
    omega

/-- `D (z + t) = 1 - D z` for all `z` forces `t ≡ b (mod 2b)`. -/
lemma D_anti {b t : ℤ} (hb : 0 < b) (h : ∀ z, D b (z + t) = 1 - D b z) : ∃ m, t = b + 2 * b * m := by
  obtain ⟨m, hm⟩ := D_exact (t := t - b) hb (fun z => by
    have h1 := D_add_b hb (z + (t - b))
    rw [show z + (t - b) + b = z + t by ring, h] at h1
    have := D_le b z; have := D_le b (z + (t - b)); omega)
  exact ⟨m, by linarith⟩

/-! ### The reduced array: values `0`, `1` and `2` (`2` stands for "2 or 3") -/

def st (a d e : ℕ) : ℕ :=
  if a = 2 then (if d = 2 then e else 1 - d) else if d = 2 then 1 - a else if a = d then 1 - a else 2

structure Sys (b c : ℤ) (x₁ x₂ : ℕ) (f : ℕ → ℤ → ℕ) : Prop where
  hb : 0 < b
  h1 : 0 < x₁
  h2 : 0 < x₂
  step : ∀ x z, f x z =
    st (if x₁ ≤ x then f (x - x₁) z else 2) (if x₂ ≤ x then f (x - x₂) (z + c) else 2) (D b z)

namespace Sys
variable {b c : ℤ} {x₁ x₂ : ℕ} {f : ℕ → ℤ → ℕ}

lemma le2 (S : Sys b c x₁ x₂ f) (x : ℕ) (z : ℤ) : f x z ≤ 2 := by
  rw [S.step]; have := D_le b z; unfold st; split_ifs <;> omega

lemma two (S : Sys b c x₁ x₂ f) {x : ℕ} {z : ℤ} (h : f x z = 2) :
    x₁ ≤ x ∧ x₂ ≤ x ∧ f (x - x₁) z ≠ 2 ∧ f (x - x₂) (z + c) ≠ 2 ∧
      f (x - x₁) z ≠ f (x - x₂) (z + c) := by
  rw [S.step] at h; have := D_le b z; unfold st at h
  split_ifs at h <;> first | omega | (refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> assumption)

/-- A non-2 cell differs from its option along the first move. -/
lemma ne1 (S : Sys b c x₁ x₂ f) (x : ℕ) (z : ℤ) (h : f x z ≠ 2) : f (x + x₁) z ≠ f x z := by
  have := S.le2 x z
  rw [S.step (x + x₁), ite_eq_left (by omega), Nat.add_sub_cancel]; unfold st
  split_ifs <;> omega

lemma ne2 (S : Sys b c x₁ x₂ f) (x : ℕ) (z : ℤ) (h : f x z ≠ 2) :
    f (x + x₂) (z - c) ≠ f x z := by
  have := S.le2 x z
  rw [S.step (x + x₂), ite_eq_left (show x₂ ≤ x + x₂ by omega), Nat.add_sub_cancel, sub_add_cancel]
  unfold st
  split_ifs <;> omega

lemma dflt (S : Sys b c x₁ x₂ f) {x : ℕ} {z : ℤ} (h : x₁ ≤ x → f (x - x₁) z = 2)
    (h' : x₂ ≤ x → f (x - x₂) (z + c) = 2) : f x z = D b z := by
  rw [S.step]
  have e1 : (if x₁ ≤ x then f (x - x₁) z else 2) = 2 := by split_ifs with q; exacts [h q, rfl]
  have e2 : (if x₂ ≤ x then f (x - x₂) (z + c) else 2) = 2 := by split_ifs with q; exacts [h' q, rfl]
  rw [e1, e2]; rfl

lemma low (S : Sys b c x₁ x₂ f) {x : ℕ} (h : x < x₁) (h' : x < x₂) (z : ℤ) : f x z = D b z :=
  S.dflt (fun q => by omega) (fun q => by omega)

lemma only1 (S : Sys b c x₁ x₂ f) {x : ℕ} (h : x₁ ≤ x) (h' : x < x₂) (z : ℤ) :
    f x z = if f (x - x₁) z = 2 then D b z else 1 - f (x - x₁) z := by
  rw [S.step, ite_eq_left h, ite_eq_right (by omega)]; simp [st]

lemma only2 (S : Sys b c x₁ x₂ f) {x : ℕ} (h : x < x₁) (h' : x₂ ≤ x) (z : ℤ) :
    f x z = if f (x - x₂) (z + c) = 2 then D b z else 1 - f (x - x₂) (z + c) := by
  rw [S.step, ite_eq_right (by omega), ite_eq_left h']; simp [st]

/-- Adding `b` swaps `0` and `1`. -/
lemma nim (S : Sys b c x₁ x₂ f) (x : ℕ) (z : ℤ) :
    f x (z + b) = if f x z = 2 then 2 else 1 - f x z := by
  induction x using Nat.strong_induction_on generalizing z with
  | _ x ih =>
    have e1 : (if x₁ ≤ x then f (x - x₁) (z + b) else 2) =
        if (if x₁ ≤ x then f (x - x₁) z else 2) = 2 then 2
          else 1 - (if x₁ ≤ x then f (x - x₁) z else 2) := by
      by_cases q : x₁ ≤ x
      · simp only [ite_eq_left q]; exact ih _ (by have := S.h1; omega) z
      · simp [q]
    have e2 : (if x₂ ≤ x then f (x - x₂) (z + b + c) else 2) =
        if (if x₂ ≤ x then f (x - x₂) (z + c) else 2) = 2 then 2
          else 1 - (if x₂ ≤ x then f (x - x₂) (z + c) else 2) := by
      by_cases q : x₂ ≤ x
      · simp only [ite_eq_left q]; rw [show z + b + c = z + c + b by ring]
        exact ih _ (by have := S.h2; omega) _
      · simp [q]
    rw [S.step x (z + b), S.step x z, e1, e2, D_add_b S.hb]
    have h1 : (if x₁ ≤ x then f (x - x₁) z else 2) ≤ 2 := by split_ifs; exacts [S.le2 _ _, le_rfl]
    have h2 : (if x₂ ≤ x then f (x - x₂) (z + c) else 2) ≤ 2 := by
      split_ifs; exacts [S.le2 _ _, le_rfl]
    have h3 := D_le b z
    generalize (if x₁ ≤ x then f (x - x₁) z else 2) = a at *
    generalize (if x₂ ≤ x then f (x - x₂) (z + c) else 2) = d at *
    generalize D b z = e at *
    interval_cases a <;> interval_cases d <;> interval_cases e <;> simp [st]

lemma per (S : Sys b c x₁ x₂ f) (x : ℕ) (z k : ℤ) : f x (z + 2 * b * k) = f x z := by
  have h : ∀ z, f x (z + 2 * b) = f x z := fun z => by
    rw [show z + 2 * b = z + b + b by ring, S.nim, S.nim]
    have := S.le2 x z; split_ifs <;> omega
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [← ih, ← h (z + 2 * b * i)]; congr 1; ring
  | pred i ih => rw [← ih, ← h (z + 2 * b * (-i - 1))]; congr 1; ring

/-- A value `0` or `1` moves unchanged along the diagonal unless both children are `2`. -/
lemma persist (S : Sys b c x₁ x₂ f) {x : ℕ} {z : ℤ} (h : f x z ≠ 2)
    (h' : f (x + x₁) z ≠ 2 ∨ f (x + x₂) (z - c) ≠ 2) :
    f (x + (x₁ + x₂)) (z - c) = f x z := by
  have a1 := S.ne1 x z h
  have a2 := S.ne2 x z h
  have l0 := S.le2 x z
  have l1 := S.le2 (x + x₁) z
  have l2 := S.le2 (x + x₂) (z - c)
  rw [S.step (x + (x₁ + x₂)), ite_eq_left (by omega), ite_eq_left (by omega), sub_add_cancel,
    show x + (x₁ + x₂) - x₁ = x + x₂ by omega, show x + (x₁ + x₂) - x₂ = x + x₁ by omega]
  unfold st; split_ifs <;> omega

/-- A `2` can only come from a `2` one block earlier. -/
lemma mono (S : Sys b c x₁ x₂ f) {x : ℕ} {z : ℤ} (h : f (x + (x₁ + x₂)) (z - c) = 2) :
    f x z = 2 := by
  by_contra h0
  obtain ⟨-, -, a, d, e⟩ := S.two h
  rw [sub_add_cancel, show x + (x₁ + x₂) - x₁ = x + x₂ by omega,
    show x + (x₁ + x₂) - x₂ = x + x₁ by omega] at *
  have a1 := S.ne1 x z h0
  have a2 := S.ne2 x z h0
  have l0 := S.le2 x z
  have l1 := S.le2 (x + x₁) z
  have l2 := S.le2 (x + x₂) (z - c)
  omega

/-- The 2-block rule. -/
lemma strip (S : Sys b c x₁ x₂ f) {x : ℕ} {z : ℤ} (h : f x z = 2) :
    x₁ ≤ x % (x₁ + x₂) ∧ x₂ ≤ x % (x₁ + x₂) := by
  induction x using Nat.strong_induction_on generalizing z with
  | _ x ih =>
    rcases lt_or_ge x (x₁ + x₂) with q | q
    · rw [Nat.mod_eq_of_lt q]; exact ⟨(S.two h).1, (S.two h).2.1⟩
    · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' q
      rw [Nat.add_mod_right]
      exact ih y (by have := S.h1; omega) (S.mono (z := z + c) (by rwa [add_sub_cancel_right]))

lemma strip' (S : Sys b c x₁ x₂ f) {x r n : ℕ} (z : ℤ) (h : x = r + (x₁ + x₂) * n)
    (hr : r < x₁ ∨ r < x₂) (hr' : r < x₁ + x₂) : f x z ≠ 2 := by
  intro h2
  have := S.strip h2
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr'] at this
  omega

/-- Values with a child outside the 2-block persist for all later blocks. -/
lemma persist_all (S : Sys b c x₁ x₂ f) {x r : ℕ} {z : ℤ} (h : f x z ≠ 2)
    (hr : x + x₁ = r ∨ x + x₂ = r ∨ x + x₁ = r + (x₁ + x₂) ∨ x + x₂ = r + (x₁ + x₂))
    (hr' : r < x₁ ∨ r < x₂) (hr'' : r < x₁ + x₂) (n : ℕ) :
    f (x + (x₁ + x₂) * n) (z - n * c) = f x z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih, show x + (x₁ + x₂) * (n + 1) = x + (x₁ + x₂) * n + (x₁ + x₂) by ring,
      show z - ((n + 1 : ℕ) : ℤ) * c = z - n * c - c by push_cast; ring]
    apply S.persist (by rwa [ih])
    rcases hr with q | q | q | q
    · left; exact S.strip' (r := r) (n := n) _ (by omega) hr' hr''
    · right; exact S.strip' (r := r) (n := n) _ (by omega) hr' hr''
    · left; exact S.strip' (r := r) (n := n + 1) _ (by rw [Nat.mul_succ]; omega) hr' hr''
    · right; exact S.strip' (r := r) (n := n + 1) _ (by rw [Nat.mul_succ]; omega) hr' hr''

end Sys
end LengyelTransferPeriod

namespace LengyelTransferPeriod
namespace Sys
variable {b c : ℤ} {x₁ x₂ : ℕ} {f : ℕ → ℤ → ℕ}

/-- The cell keeps the value `v` along the whole diagonal. -/
def Pers (c : ℤ) (x₁ x₂ : ℕ) (f : ℕ → ℤ → ℕ) (x : ℕ) (z : ℤ) (v : ℕ) : Prop :=
  ∀ n : ℕ, f (x + (x₁ + x₂) * n) (z - n * c) = v

lemma comp1 (S : Sys b c x₁ x₂ f) {X : ℕ} (hX : ∀ x, X ≤ x → ∀ z, f x z ≠ 2) {x : ℕ} (h : X ≤ x)
    (z : ℤ) : f (x + x₁) z = 1 - f x z ∧ f (x + x₂) (z - c) = 1 - f x z := by
  have a := S.ne1 x z (hX x h z)
  have a' := S.ne2 x z (hX x h z)
  have := hX x h z
  have := hX (x + x₁) (by omega) z
  have := hX (x + x₂) (by omega) (z - c)
  have := S.le2 x z
  have := S.le2 (x + x₁) z
  have := S.le2 (x + x₂) (z - c)
  omega

lemma line1 (S : Sys b c x₁ x₂ f) {X w : ℕ} (hX : ∀ x, X ≤ x → ∀ z, f x z ≠ 2) (hw : x₁ = x₂ + w)
    {x : ℕ} (h : X ≤ x) (z : ℤ) (k : ℕ) : f (x + k * w) (z + k * c) = f x z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih]
    have a := (S.comp1 hX (x := x + k * w) (by omega) (z + k * c)).1
    have a' := (S.comp1 hX (x := x + (k + 1) * w) (by omega) (z + ((k + 1 : ℕ) : ℤ) * c)).2
    rw [show x + (k + 1) * w + x₂ = x + k * w + x₁ by rw [hw]; ring,
      show z + ((k + 1 : ℕ) : ℤ) * c - c = z + k * c by push_cast; ring] at a'
    have := hX (x + k * w) (by omega) (z + k * c)
    have := hX (x + (k + 1) * w) (by omega) (z + ((k + 1 : ℕ) : ℤ) * c)
    have := S.le2 (x + k * w) (z + k * c)
    have := S.le2 (x + (k + 1) * w) (z + ((k + 1 : ℕ) : ℤ) * c)
    omega

lemma line2 (S : Sys b c x₁ x₂ f) {X w : ℕ} (hX : ∀ x, X ≤ x → ∀ z, f x z ≠ 2) (hw : x₂ = x₁ + w)
    {x : ℕ} (h : X ≤ x) (z : ℤ) (k : ℕ) : f (x + k * w) (z - k * c) = f x z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih]
    have a := (S.comp1 hX (x := x + k * w) (by omega) (z - k * c)).2
    have a' := (S.comp1 hX (x := x + (k + 1) * w) (by omega) (z - ((k + 1 : ℕ) : ℤ) * c)).1
    rw [show x + (k + 1) * w + x₁ = x + k * w + x₂ by rw [hw]; ring,
      show z - ((k + 1 : ℕ) : ℤ) * c = z - k * c - c by push_cast; ring] at a'
    rw [show z - ((k + 1 : ℕ) : ℤ) * c = z - k * c - c by push_cast; ring]
    have := hX (x + k * w) (by omega) (z - k * c)
    have := hX (x + (k + 1) * w) (by omega) (z - k * c - c)
    have := S.le2 (x + k * w) (z - k * c)
    have := S.le2 (x + (k + 1) * w) (z - k * c - c)
    omega

lemma big (S : Sys b c x₁ x₂ f) (x X : ℕ) : X ≤ x + (x₁ + x₂) * X := by
  have := S.h1; nlinarith

lemma cmp1 (S : Sys b c x₁ x₂ f) {X w : ℕ} (hX : ∀ x, X ≤ x → ∀ z, f x z ≠ 2) (hw : x₁ = x₂ + w)
    {xa xb k m α β : ℕ} {za zb : ℤ} (ha : Pers c x₁ x₂ f xa za α) (hb : Pers c x₁ x₂ f xb zb β)
    (hx : xa + k * w = xb + (x₁ + x₂) * m) (hz : zb = za + (k + m) * c) : α = β := by
  rw [← ha X, ← hb (m + X), ← S.line1 hX hw (S.big xa X) (za - X * c) k]
  congr 1
  · rw [Nat.mul_add]; omega
  · rw [hz]; push_cast; ring

lemma cmp2 (S : Sys b c x₁ x₂ f) {X w : ℕ} (hX : ∀ x, X ≤ x → ∀ z, f x z ≠ 2) (hw : x₂ = x₁ + w)
    {xa xb k m α β : ℕ} {za zb : ℤ} (ha : Pers c x₁ x₂ f xa za α) (hb : Pers c x₁ x₂ f xb zb β)
    (hx : xa + k * w = xb + (x₁ + x₂) * m) (hz : zb = za + (m - k) * c) : α = β := by
  rw [← ha X, ← hb (m + X), ← S.line2 hX hw (S.big xa X) (za - X * c) k]
  congr 1
  · rw [Nat.mul_add]; omega
  · rw [hz]; push_cast; ring

lemma pers_low (S : Sys b c x₁ x₂ f) {j : ℕ} (z : ℤ) (h : j < x₁) (h' : j < x₂)
    (h'' : j + x₂ < x₁ ∨ j + x₁ < x₂) : Pers c x₁ x₂ f j z (D b z) := by
  intro n
  have e := S.low h h' z
  have := D_le b z
  rw [← e]
  rcases h'' with q | q
  · exact S.persist_all (r := j + x₂) (by omega) (by omega) (by omega) (by omega) n
  · exact S.persist_all (r := j + x₁) (by omega) (by omega) (by omega) (by omega) n

lemma pers_mid1 (S : Sys b c x₁ x₂ f) {j : ℕ} (z : ℤ) (h : j < x₂) (h' : x₂ + j < x₁) :
    Pers c x₁ x₂ f (x₂ + j) z (1 - D b (z + c)) := by
  intro n
  have := D_le b (z + c)
  have e : f (x₂ + j) z = 1 - D b (z + c) := by
    rw [S.only2 h' (by omega), Nat.add_sub_cancel_left, S.low (by omega) h, ite_eq_right (by omega)]
  rw [← e]
  exact S.persist_all (r := j) (by omega) (by omega) (by omega) (by omega) n

lemma pers_mid2 (S : Sys b c x₁ x₂ f) {j : ℕ} (z : ℤ) (h : j < x₁) (h' : x₁ + j < x₂) :
    Pers c x₁ x₂ f (x₁ + j) z (1 - D b z) := by
  intro n
  have := D_le b z
  have e : f (x₁ + j) z = 1 - D b z := by
    rw [S.only1 (by omega) h', Nat.add_sub_cancel_left, S.low h (by omega), ite_eq_right (by omega)]
  rw [← e]
  exact S.persist_all (r := j) (by omega) (by omega) (by omega) (by omega) n

lemma both_low (S : Sys b c x₁ x₂ f) {x : ℕ} {z : ℤ} (h1 : x₁ ≤ x) (h2 : x₂ ≤ x)
    (h3 : x < 2 * x₁) (h4 : x < 2 * x₂) (h5 : x < x₁ + x₂) (h : D b z = D b (z + c)) :
    f x z = 1 - D b z := by
  have := D_le b z
  rw [S.step, ite_eq_left h1, ite_eq_left h2, S.low (by omega) (by omega),
    S.low (by omega) (by omega), ← h]
  unfold st; split_ifs <;> omega

/-- An isolated `2` is followed by a `2`. -/
lemma iso (S : Sys b c x₁ x₂ f) {a d : ℕ} {z : ℤ} (had : a + x₁ = d + x₂) (h : f (a + x₁) z = 2)
    (h' : f (d + x₁) (z + c) ≠ 2) (h'' : f (a + x₂) (z - c) ≠ 2) :
    f (a + x₁ + (x₁ + x₂)) (z - c) = 2 := by
  obtain ⟨-, -, e1, e2, e3⟩ := S.two h
  rw [Nat.add_sub_cancel, show a + x₁ - x₂ = d by omega] at *
  have p1 := S.ne1 d (z + c) e2
  have p2 := S.ne2 a z e1
  have q1 := S.ne2 (d + x₁) (z + c) h'
  have q2 := S.ne1 (a + x₂) (z - c) h''
  rw [add_sub_cancel_right, show d + x₁ + x₂ = a + x₁ + x₁ by omega] at q1
  rw [show a + x₂ + x₁ = a + x₁ + x₂ by omega] at q2
  have r1 : f (a + x₁ + x₁) z ≠ 2 := by
    intro q; have := (S.two q).2.2.1; rw [Nat.add_sub_cancel] at this; exact this h
  have r2 : f (a + x₁ + x₂) (z - c) ≠ 2 := by
    intro q; have := (S.two q).2.2.2.1; rw [Nat.add_sub_cancel, sub_add_cancel] at this
    exact this h
  have l1 := S.le2 a z
  have l2 := S.le2 d (z + c)
  have l3 := S.le2 (d + x₁) (z + c)
  have l4 := S.le2 (a + x₂) (z - c)
  have l5 := S.le2 (a + x₁ + x₁) z
  have l6 := S.le2 (a + x₁ + x₂) (z - c)
  rw [S.step (a + x₁ + (x₁ + x₂)), ite_eq_left (by omega), ite_eq_left (by omega), sub_add_cancel,
    show a + x₁ + (x₁ + x₂) - x₁ = a + x₁ + x₂ by omega,
    show a + x₁ + (x₁ + x₂) - x₂ = a + x₁ + x₁ by omega]
  unfold st; split_ifs <;> omega

lemma iso_all (S : Sys b c x₁ x₂ f) {a d r r' k k' : ℕ} {z : ℤ} (had : a + x₁ = d + x₂)
    (h : f (a + x₁) z = 2) (h1 : d + x₁ = r + (x₁ + x₂) * k) (h2 : a + x₂ = r' + (x₁ + x₂) * k')
    (hr : r < x₁ ∨ r < x₂) (hr' : r' < x₁ ∨ r' < x₂) (hs : r < x₁ + x₂) (hs' : r' < x₁ + x₂)
    (n : ℕ) : f (a + x₁ + (x₁ + x₂) * n) (z - n * c) = 2 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := S.iso (a := a + (x₁ + x₂) * n) (d := d + (x₁ + x₂) * n) (z := z - n * c) (by omega)
      (by rw [← ih]; congr 1; omega)
      (S.strip' (r := r) (n := k + n) _ (by rw [Nat.mul_add]; omega) hr hs)
      (S.strip' (r := r') (n := k' + n) _ (by rw [Nat.mul_add]; omega) hr' hs')
    rw [← this]; congr 1
    · ring
    · push_cast; ring

/-- Two consecutive multiples of `c` cannot both be `b` mod `2b`. -/
lemma twoMult {b c k : ℤ} (h0 : 0 < c) (h1 : c < 2 * b) {m m' : ℤ} (h : k * c = b + 2 * b * m)
    (h' : (k + 1) * c = b + 2 * b * m') : False := by
  have e : c = 2 * b * (m' - m) := by linarith
  have hb : 0 < 2 * b := by omega
  have p1 : 0 < m' - m := by by_contra q; nlinarith
  nlinarith

/-- `x₂ < x₁ < 2x₂`: the `2`s survive outside the excluded cases. -/
lemma alive1 (S : Sys b c x₁ x₂ f) {w : ℕ} (hw : x₁ = x₂ + w) (w0 : 0 < w) (w1 : w < x₂)
    (hx : Nat.Coprime x₁ x₂) (hc : IsCoprime b c) (c0 : 0 < c) (c1 : c < 2 * b)
    (hne1 : ¬(b = 1 ∧ Odd x₁ ∧ w = 1)) (hne2 : ¬(b = 3 ∧ x₁ = 3 ∧ x₂ = 2 ∧ (c = 1 ∨ c = 5)))
    {X : ℕ} (hX : ∀ x, X ≤ x → ∀ z, f x z ≠ 2) : False := by
  have hb := S.hb
  have key : ∀ j j' k : ℕ, j < w → j' < w → j + k * w = x₁ + j' → ∃ m, (k : ℤ) * c = b + 2 * b * m := by
    intro j j' k hj hj' hk
    refine D_anti hb fun z => ?_
    have := S.cmp1 hX hw (k := k) (m := 1) (S.pers_mid1 (j := j) (z - c) (by omega) (by omega))
      (S.pers_low (j := j') (z + k * c) (by omega) (by omega) (by omega)) (by omega)
      (by push_cast; ring)
    rw [sub_add_cancel] at this; exact this.symm
  have hd := Nat.div_add_mod x₁ w
  have hm := Nat.mod_lt x₁ w0
  rw [mul_comm] at hd
  obtain ⟨m, hm0⟩ := key (x₁ % w) 0 (x₁ / w) hm w0 (by omega)
  by_cases h1 : w = 1
  · subst h1
    rw [Nat.div_one] at hm0
    have hcb : c = b → b = 1 := by
      rintro rfl; exact (Int.isUnit_iff.1 (isCoprime_self.1 hc)).resolve_right (by omega)
    by_cases b1 : b = 1
    · apply hne1
      refine ⟨b1, ?_, rfl⟩
      subst b1
      obtain rfl : c = 1 := by omega
      exact ⟨m.toNat, by omega⟩
    by_cases h3 : x₂ = 2
    · subst h3; subst hw
      have : b ∣ 3 := by
        have : b ∣ 3 * c := ⟨1 + 2 * m, by push_cast at hm0; linarith⟩
        exact hc.dvd_of_dvd_mul_right this
      have le3 := Int.le_of_dvd (by norm_num) this
      have b3 : b = 3 := by
        rcases (by omega : b = 2 ∨ b = 3) with rfl | rfl
        · omega
        · rfl
      subst b3
      apply hne2; push_cast at hm0; omega
    · have pc : ∀ z, D b z = D b (z + c) → D b (z - c) = D b z := by
        intro z hz
        have e := S.both_low (x := x₂ + 2) (z := z) (by omega) (by omega) (by omega) (by omega)
          (by omega) hz
        have := D_le b z
        have := D_le b (z - c)
        have p : Pers c x₁ x₂ f (x₂ + 2) z (1 - D b z) := by
          intro n; rw [← e]
          exact S.persist_all (r := 2) (by omega) (by omega) (by omega) (by omega) n
        have := S.cmp1 hX hw (k := 2) (m := 0)
          (S.pers_mid1 (j := 0) (z - 2 * c) (by omega) (by omega)) p (by omega) (by push_cast; ring)
        rw [show z - 2 * c + c = z - c by ring] at this
        omega
      rcases lt_trichotomy c b with q | q | q
      · have := pc 0 (by rw [D_lo le_rfl hb, D_lo (by omega) (by omega)])
        rw [D_lo le_rfl hb, D_neg (by omega) (by omega)] at this; omega
      · exact b1 (hcb q)
      · have := pc (b - 1) (by
          rw [D_lo (by omega) (by omega), ← D_per b (b - 1 + c) (-1), D_lo (by omega) (by omega)])
        rw [D_lo (z := b - 1) (by omega) (by omega), D_neg (by omega) (by omega)] at this; omega
  · have hr : x₁ % w ≠ 0 := by
      intro q
      have d1 := Nat.dvd_of_mod_eq_zero q
      have d2 : w ∣ x₂ := (Nat.dvd_add_left (dvd_refl w)).1 (hw ▸ d1)
      exact h1 (Nat.eq_one_of_dvd_coprimes hx d1 d2)
    obtain ⟨m', hm1⟩ := key 0 (w - x₁ % w) (x₁ / w + 1) w0 (by omega) (by rw [Nat.add_mul]; omega)
    push_cast at hm1 hm0
    exact twoMult c0 c1 hm0 hm1

/-- `x₁ < x₂ < 2x₁`: the `2`s survive outside the excluded cases. -/
lemma alive2 (S : Sys b c x₁ x₂ f) {w : ℕ} (hw : x₂ = x₁ + w) (w0 : 0 < w) (w1 : w < x₁)
    (hx : Nat.Coprime x₁ x₂) (hc : IsCoprime b c) (c0 : 0 < c) (c1 : c < 2 * b)
    (hne1 : ¬(b = 1 ∧ Odd x₁ ∧ w = 1)) (hne2 : ¬(b = 2 ∧ x₁ = 2 ∧ x₂ = 3 ∧ (c = 1 ∨ c = 3)))
    {X : ℕ} (hX : ∀ x, X ≤ x → ∀ z, f x z ≠ 2) : False := by
  have hb := S.hb
  have key : ∀ j j' k : ℕ, j < w → j' < w → j + k * w = x₂ + j' →
      ∃ m, (1 - (k : ℤ)) * c = b + 2 * b * m := by
    intro j j' k hj hj' hk
    refine D_anti hb fun z => ?_
    exact (S.cmp2 hX hw (k := k) (m := 1) (S.pers_mid2 (j := j) z (by omega) (by omega))
      (S.pers_low (j := j') (z + (1 - k) * c) (by omega) (by omega) (by omega)) (by omega)
      (by push_cast; ring)).symm
  have hd := Nat.div_add_mod x₂ w
  have hm := Nat.mod_lt x₂ w0
  rw [mul_comm] at hd
  obtain ⟨m, hm0⟩ := key (x₂ % w) 0 (x₂ / w) hm w0 (by omega)
  by_cases h1 : w = 1
  · subst h1
    rw [Nat.div_one, hw] at hm0
    have hcb : c = b → b = 1 := by
      rintro rfl; exact (Int.isUnit_iff.1 (isCoprime_self.1 hc)).resolve_right (by omega)
    by_cases b1 : b = 1
    · apply hne1
      refine ⟨b1, ?_, rfl⟩
      subst b1
      obtain rfl : c = 1 := by omega
      exact ⟨(-m - 1).toNat, by push_cast at hm0; omega⟩
    by_cases h3 : x₁ = 2
    · subst h3; subst hw
      have : b ∣ 2 := by
        have : b ∣ 2 * c := ⟨-(1 + 2 * m), by push_cast at hm0; linarith⟩
        exact hc.dvd_of_dvd_mul_right this
      have := Int.le_of_dvd (by norm_num) this
      have b3 : b = 2 := by omega
      subst b3
      apply hne2
      have : c ≠ 2 := fun q => by have := hcb q; omega
      omega
    · have pc : ∀ z, D b z = D b (z + c) → D b (z + 2 * c) = D b z := by
        intro z hz
        have e := S.both_low (x := x₁ + 2) (z := z) (by omega) (by omega) (by omega) (by omega)
          (by omega) hz
        have := D_le b z
        have := D_le b (z + 2 * c)
        have p : Pers c x₁ x₂ f (x₁ + 2) z (1 - D b z) := by
          intro n; rw [← e]
          exact S.persist_all (r := 2) (by omega) (by omega) (by omega) (by omega) n
        have := S.cmp2 hX hw (k := 2) (m := 0)
          (S.pers_mid2 (j := 0) (z + 2 * c) (by omega) (by omega)) p (by omega) (by push_cast; ring)
        omega
      rcases lt_trichotomy c b with q | q | q
      · have := pc (b - 1 - c) (by rw [D_lo (by omega) (by omega), D_lo (by omega) (by omega)])
        rw [D_lo (z := b - 1 - c) (by omega) (by omega), D_hi (by omega) (by omega) hb] at this
        omega
      · exact b1 (hcb q)
      · have := pc (2 * b - c) (by
          rw [D_lo (by omega) (by omega), ← D_per b (2 * b - c + c) (-1),
            D_lo (by omega) (by omega)])
        rw [D_lo (z := 2 * b - c) (by omega) (by omega), ← D_per b (2 * b - c + 2 * c) (-1),
          D_hi (by omega) (by omega) hb] at this
        omega
  · have hr : x₂ % w ≠ 0 := by
      intro q
      have d1 := Nat.dvd_of_mod_eq_zero q
      have d2 : w ∣ x₁ := (Nat.dvd_add_left (dvd_refl w)).1 (hw ▸ d1)
      exact h1 (Nat.eq_one_of_dvd_coprimes hx d2 d1)
    obtain ⟨m', hm1⟩ := key 0 (w - x₂ % w) (x₂ / w + 1) w0 (by omega) (by rw [Nat.add_mul]; omega)
    push_cast at hm1 hm0
    exact twoMult (k := (x₂ / w : ℕ) - 1) (m := -m - 1) (m' := -m' - 1) c0 c1
      (by push_cast; linarith) (by push_cast; linarith)

lemma cols1 (S : Sys b c x₁ x₂ f) {r : ℕ} (hr : r < x₂) (q : ℕ) (z : ℤ) (h : r + q * x₂ < x₁) :
    f (r + q * x₂) z = D b (z + q * (c + b)) := by
  induction q generalizing z with
  | zero => simpa using S.low (by omega) (by omega) z
  | succ q ih =>
    have e : r + (q + 1) * x₂ - x₂ = r + q * x₂ := by rw [Nat.add_mul]; omega
    have := D_le b (z + c + q * (c + b))
    rw [S.only2 h (by rw [Nat.add_mul]; omega), e, ih _ (by rw [Nat.add_mul] at h; omega),
      ite_eq_right (by omega), ← D_add_b S.hb]
    congr 1; push_cast; ring

lemma cols2 (S : Sys b c x₁ x₂ f) {r : ℕ} (hr : r < x₁) (q : ℕ) (z : ℤ) (h : r + q * x₁ < x₂) :
    f (r + q * x₁) z = D b (z + q * b) := by
  induction q generalizing z with
  | zero => simpa using S.low (by omega) (by omega) z
  | succ q ih =>
    have e : r + (q + 1) * x₁ - x₁ = r + q * x₁ := by rw [Nat.add_mul]; omega
    have := D_le b (z + q * b)
    rw [S.only1 (by rw [Nat.add_mul]; omega) h, e, ih _ (by rw [Nat.add_mul] at h; omega),
      ite_eq_right (by omega), ← D_add_b S.hb]
    congr 1; push_cast; ring

/-- `x₁ ≥ 2x₂`. -/
lemma alive3 (S : Sys b c x₁ x₂ f) (h : 2 * x₂ ≤ x₁)
    (hx : Nat.Coprime x₁ x₂) (hc : IsCoprime b c) (c0 : 0 < c) (c1 : c < 2 * b)
    (hne : x₂ = 1 → ¬ 2 * b ∣ ((x₁ - 1 : ℕ) : ℤ) * (c + b) + c)
    {X : ℕ} (hX : ∀ x, X ≤ x → ∀ z, f x z ≠ 2) : False := by
  have hb := S.hb
  have h1 := S.h1
  have h2 := S.h2
  have key : ∀ r q : ℕ, r < x₂ → x₁ ≤ r + q * x₂ + x₂ → r + q * x₂ < x₁ →
      2 * b ∣ (q : ℤ) * (c + b) + c := by
    intro r q hr h3 h4
    refine D_exact hb fun z => ?_
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' h3
    have n2 : f (a + x₁) z ≠ 2 := fun q2 =>
      hX _ (S.big _ X) _ (S.iso_all (r := a + x₁ + x₁ - x₂ - (x₁ + x₂)) (r' := a + x₂) (k := 1)
        (k' := 0) (d := r + q * x₂) (by omega) q2 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) X)
    have e := S.cols1 hr q (z + c) h4
    have := D_le b z
    have := D_le b (z + c + q * (c + b))
    rw [S.step, ite_eq_left (by omega), ite_eq_left (by omega), Nat.add_sub_cancel,
      show a + x₁ - x₂ = r + q * x₂ by omega, e, S.low (by omega) (by omega)] at n2
    rw [show z + ((q : ℤ) * (c + b) + c) = z + c + q * (c + b) by ring]
    unfold st at n2; split_ifs at n2 <;> omega
  by_cases h3 : x₂ = 1
  · exact hne h3 (key 0 (x₁ - 1) (by omega) (by subst h3; omega) (by subst h3; omega))
  · have hd := Nat.div_add_mod x₁ x₂
    have hm := Nat.mod_lt x₁ h2
    rw [mul_comm] at hd
    have hr : x₁ % x₂ ≠ 0 := fun q =>
      h3 (Nat.eq_one_of_dvd_coprimes hx (Nat.dvd_of_mod_eq_zero q) dvd_rfl)
    obtain ⟨t, ht⟩ : ∃ t, x₁ / x₂ = t + 1 :=
      Nat.exists_eq_add_of_le' (Nat.div_pos (by omega) h2)
    rw [ht, Nat.add_mul] at hd
    have k1 := key (x₁ % x₂) t hm (by omega) (by omega)
    have k2 := key 0 (t + 1) h2 (by rw [Nat.add_mul]; omega) (by rw [Nat.add_mul]; omega)
    obtain ⟨m, hm1⟩ := (Int.dvd_sub k2 k1)
    have e : c + b = 2 * b * m := by rw [← hm1]; push_cast; ring
    have m1 : m = 1 := by
      have : 0 < m := by by_contra q; nlinarith
      have : m < 2 := by by_contra q; nlinarith
      omega
    subst m1
    obtain rfl : c = b := by omega
    have := (Int.isUnit_iff.1 (isCoprime_self.1 hc)).resolve_right (by omega)
    subst this
    omega

/-- `x₂ ≥ 2x₁`. -/
lemma alive4 (S : Sys b c x₁ x₂ f) (h : 2 * x₁ ≤ x₂)
    (hx : Nat.Coprime x₁ x₂) (hc : IsCoprime b c) (c0 : 0 < c) (c1 : c < 2 * b)
    (hne : x₁ = 1 → ¬ (Even x₂ ∧ c = b))
    {X : ℕ} (hX : ∀ x, X ≤ x → ∀ z, f x z ≠ 2) : False := by
  have hb := S.hb
  have h1 := S.h1
  have h2 := S.h2
  have key : ∀ r q : ℕ, r < x₁ → x₂ ≤ r + q * x₁ + x₁ → r + q * x₁ < x₂ →
      2 * b ∣ c - (q : ℤ) * b := by
    intro r q hr h3 h4
    refine D_exact hb fun z => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' h3
    have n2 : f (r + q * x₁ + x₁) z ≠ 2 := fun q2 =>
      hX _ (S.big _ X) _ (S.iso_all (a := r + q * x₁) (d := d) (r := d + x₁)
        (r' := r + q * x₁ + x₂ - (x₁ + x₂)) (k := 0) (k' := 1)
        (by omega) q2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) X)
    have e := S.cols2 hr q z h4
    have := D_le b (z + c)
    have := D_le b (z + q * b)
    rw [S.step, ite_eq_left (by omega), ite_eq_left (by omega), Nat.add_sub_cancel, e,
      show r + q * x₁ + x₁ - x₂ = d by omega, S.low (x := d) (by omega) (by omega)] at n2
    have e2 : D b (z + q * b) = D b (z + c) := by unfold st at n2; split_ifs at n2 <;> omega
    have e3 : ∀ (q : ℕ) (y y' : ℤ), D b (y + q * b) = D b y' → D b y = D b (y' - q * b) := by
      intro q
      induction q with
      | zero => intro y y' h; simpa using h
      | succ q ih =>
        intro y y' h
        have a1 := ih (y + b) y' (by rw [← h]; congr 1; push_cast; ring)
        have a2 := D_add_b hb (y' - ((q + 1 : ℕ) : ℤ) * b)
        rw [show y' - ((q + 1 : ℕ) : ℤ) * b + b = y' - q * b by push_cast; ring, ← a1,
          D_add_b hb] at a2
        have := D_le b y
        have := D_le b (y' - ((q + 1 : ℕ) : ℤ) * b)
        omega
    rw [e3 q z (z + c) e2]; congr 1; ring
  by_cases h3 : x₁ = 1
  · subst h3
    obtain ⟨m, hm⟩ := key 0 (x₂ - 1) (by omega) (by omega) (by omega)
    have hbc : b ∣ c := ⟨2 * m + (x₂ - 1 : ℕ), by linarith⟩
    have b1 := (Int.isUnit_iff.1 (hc.isUnit_of_dvd' dvd_rfl hbc)).resolve_right (by omega)
    subst b1
    obtain rfl : c = 1 := by omega
    exact hne rfl ⟨by rw [Nat.even_iff]; omega, rfl⟩
  · have hd := Nat.div_add_mod x₂ x₁
    have hm := Nat.mod_lt x₂ h1
    rw [mul_comm] at hd
    have hr : x₂ % x₁ ≠ 0 := fun q =>
      h3 (Nat.eq_one_of_dvd_coprimes hx dvd_rfl (Nat.dvd_of_mod_eq_zero q))
    obtain ⟨t, ht⟩ : ∃ t, x₂ / x₁ = t + 1 :=
      Nat.exists_eq_add_of_le' (Nat.div_pos (by omega) h1)
    rw [ht, Nat.add_mul] at hd
    have k1 := key (x₂ % x₁) t hm (by omega) (by omega)
    have k2 := key 0 (t + 1) h1 (by rw [Nat.add_mul]; omega) (by rw [Nat.add_mul]; omega)
    obtain ⟨m, hm1⟩ := (Int.dvd_sub k1 k2)
    have e : b = 2 * b * m := by rw [← hm1]; push_cast; ring
    have : b * (2 * m - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with q | q <;> omega

end Sys
end LengyelTransferPeriod

namespace LengyelTransferPeriod

/-- Along multiples of `c` the default takes both values. -/
lemma D_moves {b c : ℤ} (hb : 0 < b) (hc : IsCoprime b c) (h : 2 ≤ b ∨ c = 1) (z : ℤ) :
    ∃ n : ℕ, D b (z - n * c) ≠ D b z := by
  rcases h with h | rfl
  · obtain ⟨i, k, hik⟩ := hc
    have key : ∀ j : ℤ, ∃ n : ℕ, D b (z - n * c) = D b (z - 2 * j) := by
      intro j
      refine ⟨((2 * k * j) % (2 * b)).toNat, ?_⟩
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
      have e := Int.emod_add_mul_ediv (2 * k * j) (2 * b)
      rw [← D_per b (z - 2 * j) (i * j + (2 * k * j) / (2 * b) * c)]
      congr 1
      have : 2 * k * j % (2 * b) = 2 * k * j - 2 * b * (2 * k * j / (2 * b)) := by linarith
      rw [this]
      linear_combination (-2 * j) * hik
    obtain ⟨r, t, h0, h1, rfl⟩ := rep hb z
    rcases lt_or_ge r b with q | q
    · obtain ⟨n, hn⟩ := key ((r + 2) / 2)
      refine ⟨n, ?_⟩
      rw [hn, D_per, show r + 2 * b * t - 2 * ((r + 2) / 2) = (r - 2 * ((r + 2) / 2)) + 2 * b * t by ring,
        D_per, D_lo h0 q, D_neg (by omega) (by omega)]
      omega
    · obtain ⟨n, hn⟩ := key ((r - b + 2) / 2)
      refine ⟨n, ?_⟩
      rw [hn, D_per, show r + 2 * b * t - 2 * ((r - b + 2) / 2)
        = (r - 2 * ((r - b + 2) / 2)) + 2 * b * t by ring,
        D_per, D_hi q h1 hb, D_lo (by omega) (by omega)]
      omega
  · by_contra hcon
    push Not at hcon
    obtain ⟨m, hm⟩ : ∃ n : ℕ, (n : ℤ) = b := ⟨b.toNat, by omega⟩
    have a := hcon m
    have a2 := D_add_b hb (z - b)
    rw [sub_add_cancel] at a2
    rw [hm, mul_one] at a
    have := D_le b (z - b)
    omega

namespace Sys
variable {b c : ℤ} {x₁ x₂ : ℕ} {f : ℕ → ℤ → ℕ}

def Forever (c : ℤ) (x₁ x₂ : ℕ) (f : ℕ → ℤ → ℕ) (x : ℕ) (z : ℤ) : Prop :=
  ∀ n : ℕ, f (x + (x₁ + x₂) * n) (z - n * c) = 2

lemma mono_le (S : Sys b c x₁ x₂ f) {x : ℕ} {z : ℤ} {n m : ℕ} (h : n ≤ m)
    (h2 : f (x + (x₁ + x₂) * m) (z - m * c) = 2) : f (x + (x₁ + x₂) * n) (z - n * c) = 2 := by
  induction m, h using Nat.le_induction with
  | base => exact h2
  | succ m _ ih =>
    apply ih; apply S.mono; rw [← h2]; congr 1
    · ring
    · push_cast; ring

/-- From some column on, every `2` is followed by `2`s for ever. -/
lemma stable (S : Sys b c x₁ x₂ f) : ∃ X, ∀ x, X ≤ x → ∀ z, f x z = 2 → Forever c x₁ x₂ f x z := by
  have hb := S.hb
  have h1 := S.h1
  have ex : ∀ p : ℕ × ℕ, ∃ n : ℕ, f (p.1 + (x₁ + x₂) * n) (p.2 - n * c) = 2 →
      Forever c x₁ x₂ f p.1 p.2 := by
    intro p
    by_cases h : Forever c x₁ x₂ f p.1 p.2
    · exact ⟨0, fun _ => h⟩
    · unfold Forever at h; push Not at h
      obtain ⟨n, hn⟩ := h
      exact ⟨n, fun h => absurd h hn⟩
  choose n hn using ex
  let s := (Finset.range (x₁ + x₂) ×ˢ Finset.range (2 * b).toNat).sup n
  refine ⟨(x₁ + x₂) * s, fun x hx z h => ?_⟩
  set N := x₁ + x₂ with hN
  have hd := Nat.mod_add_div x N
  have hq : s ≤ x / N := (Nat.le_div_iff_mul_le (by omega)).2 (by rwa [mul_comm])
  set q := x / N
  set r := x % N
  obtain ⟨y, k, y0, y1, hy⟩ := rep hb (z + q * c)
  obtain ⟨y', rfl⟩ : ∃ y' : ℕ, (y' : ℤ) = y := ⟨y.toNat, by omega⟩
  have hs : n (r, y') ≤ s := Finset.le_sup (f := n) (by
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.mod_lt _ (by omega), by omega⟩)
  have F := hn (r, y') (S.mono_le (hs.trans hq) (by
    show f (r + N * q) (y' - q * c) = 2
    rw [hd, ← h, ← S.per x (y' - q * c) k]; congr 1; linarith))
  intro m
  have := F (q + m)
  rw [← this, ← S.per _ ((y' : ℤ) - ((q + m : ℕ) : ℤ) * c) k]
  congr 1
  · show x + N * m = r + N * (q + m)
    rw [Nat.mul_add]; omega
  · push_cast; linarith

/-- The two children of `(x,z)` are `2` for ever: impossible at the end of a chain. -/
lemma chain_end (S : Sys b c x₁ x₂ f) (hc : IsCoprime b c) (hbc : 2 ≤ b ∨ c = 1) {x : ℕ} {z : ℤ}
    (h1 : Forever c x₁ x₂ f (x + x₁) z) (h2 : Forever c x₁ x₂ f (x + x₂) (z - c))
    (h3 : (∀ n : ℕ, f (x + x₁ + x₁ + x₁ + (x₁ + x₂) * n) (z - n * c) ≠ 2) ∨
      (∀ n : ℕ, f (x + x₂ + x₂ + x₂ + (x₁ + x₂) * n) (z - 3 * c - n * c) ≠ 2)) : False := by
  have dv : ∀ n : ℕ, f (x + x₁ + x₂ + (x₁ + x₂) * n) (z - c - n * c) = D b (z - c - n * c) := by
    intro n
    apply S.dflt
    · intro _; rw [← h2 n]; congr 1; omega
    · intro _; rw [← h1 n]; congr 1
      · omega
      · ring
  rcases h3 with h3 | h3
  · have dq : ∀ n : ℕ, f (x + x₁ + x₁ + (x₁ + x₂) * n) (z - n * c) ≠ 2 ∧
        f (x + x₁ + x₁ + (x₁ + x₂) * n) (z - n * c) ≠ D b (z - c - n * c) := by
      intro n
      have := S.two (h1 (n + 1))
      rw [← dv n]
      refine ⟨fun q => ?_, fun q => ?_⟩
      · apply (S.two q).2.2.1; rw [← h1 n]; congr 1; omega
      · apply this.2.2.2.2
        rw [show x + x₁ + (x₁ + x₂) * (n + 1) - x₂ = x + x₁ + x₁ + (x₁ + x₂) * n by
            rw [Nat.mul_succ]; omega,
          show x + x₁ + (x₁ + x₂) * (n + 1) - x₁ = x + x₁ + x₂ + (x₁ + x₂) * n by
            rw [Nat.mul_succ]; omega,
          show z - ((n + 1 : ℕ) : ℤ) * c + c = z - n * c by push_cast; ring,
          show z - ((n + 1 : ℕ) : ℤ) * c = z - c - n * c by push_cast; ring, q]
    have cst : ∀ n : ℕ, f (x + x₁ + x₁ + (x₁ + x₂) * n) (z - n * c) = f (x + x₁ + x₁) z := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← ih, ← S.persist (dq n).1 (Or.inl (by rw [show x + x₁ + x₁ + (x₁ + x₂) * n + x₁
          = x + x₁ + x₁ + x₁ + (x₁ + x₂) * n by omega]; exact h3 n))]
        congr 1
        · ring
        · push_cast; ring
    obtain ⟨n, hn⟩ := D_moves S.hb hc hbc (z - c)
    have a := (dq n).2
    have a0 := (dq 0).2
    have a1 := (dq 0).1
    rw [cst] at a a0 a1
    simp only [Nat.cast_zero, zero_mul, sub_zero] at a0
    have := D_le b (z - c - n * c)
    have := D_le b (z - c)
    have := S.le2 (x + x₁ + x₁) z
    omega
  · have dq : ∀ n : ℕ, f (x + x₂ + x₂ + (x₁ + x₂) * n) (z - 2 * c - n * c) ≠ 2 ∧
        f (x + x₂ + x₂ + (x₁ + x₂) * n) (z - 2 * c - n * c) ≠ D b (z - c - n * c) := by
      intro n
      have := S.two (h2 (n + 1))
      rw [← dv n]
      refine ⟨fun q => ?_, fun q => ?_⟩
      · apply (S.two q).2.2.2.1; rw [← h2 n]; congr 1
        · omega
        · ring
      · apply this.2.2.2.2
        rw [show x + x₂ + (x₁ + x₂) * (n + 1) - x₂ = x + x₁ + x₂ + (x₁ + x₂) * n by
            rw [Nat.mul_succ]; omega,
          show x + x₂ + (x₁ + x₂) * (n + 1) - x₁ = x + x₂ + x₂ + (x₁ + x₂) * n by
            rw [Nat.mul_succ]; omega,
          show z - c - ((n + 1 : ℕ) : ℤ) * c + c = z - c - n * c by push_cast; ring,
          show z - c - ((n + 1 : ℕ) : ℤ) * c = z - 2 * c - n * c by push_cast; ring, q]
    have cst : ∀ n : ℕ, f (x + x₂ + x₂ + (x₁ + x₂) * n) (z - 2 * c - n * c)
        = f (x + x₂ + x₂) (z - 2 * c) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← ih, ← S.persist (dq n).1 (Or.inr (by
          rw [show x + x₂ + x₂ + (x₁ + x₂) * n + x₂ = x + x₂ + x₂ + x₂ + (x₁ + x₂) * n by omega,
            show z - 2 * c - n * c - c = z - 3 * c - n * c by ring]
          exact h3 n))]
        congr 1
        · ring
        · push_cast; ring
    obtain ⟨n, hn⟩ := D_moves S.hb hc hbc (z - c)
    have a := (dq n).2
    have a0 := (dq 0).2
    have a1 := (dq 0).1
    rw [cst] at a a0 a1
    simp only [Nat.cast_zero, zero_mul, sub_zero] at a0
    have := D_le b (z - c - n * c)
    have := D_le b (z - c)
    have := S.le2 (x + x₂ + x₂) (z - 2 * c)
    omega

/-- Eventual diagonal periodicity, given that no two `2`s with a common parent live for ever. -/
lemma diag_of (S : Sys b c x₁ x₂ f) {X : ℕ}
    (h : ∀ x, X ≤ x → ∀ z, f x z = 2 → Forever c x₁ x₂ f x z)
    (h' : ∀ x, X ≤ x → ∀ z, f (x + x₁) z = 2 → f (x + x₂) (z - c) = 2 → False) :
    ∀ x, X ≤ x → ∀ z, f (x + (x₁ + x₂)) (z - c) = f x z := by
  intro x hx z
  by_cases h2 : f x z = 2
  · rw [h2]; simpa using h x hx z h2 1
  · apply S.persist h2
    by_contra q; push Not at q
    exact h' x hx z q.1 q.2

lemma nowrap {N M w s : ℕ} (h1 : M ≤ s % N) (h2 : M ≤ (s + w) % N) (hw : w ≤ M) (hN : M < N) :
    (s + w) % N = s % N + w := by
  have := Nat.mod_lt s (show 0 < N by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show w < N by omega)] at h2 ⊢
  rcases lt_or_ge (s % N + w) N with q | q
  · exact Nat.mod_eq_of_lt q
  · rw [Nat.mod_eq_sub_mod q, Nat.mod_eq_of_lt (by omega)] at h2; omega

lemma diag_ne (S : Sys b c x₁ x₂ f) (hc : IsCoprime b c) (hbc : 2 ≤ b ∨ c = 1) (hx : x₁ ≠ x₂) :
    ∃ X, ∀ x, X ≤ x → ∀ z, f (x + (x₁ + x₂)) (z - c) = f x z := by
  obtain ⟨X, hX⟩ := S.stable
  have p1 := S.h1
  have p2 := S.h2
  refine ⟨X, S.diag_of hX ?_⟩
  rcases lt_or_gt_of_ne hx with q | q
  · obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_lt q
    have main : ∀ k x : ℕ, X ≤ x → ∀ z, x₁ + x₂ - (x + x₂) % (x₁ + x₂) ≤ k →
        f (x + x₁) z = 2 → f (x + x₂) (z - c) = 2 → False := by
      intro k
      induction k with
      | zero => intro x _ z hk; have := Nat.mod_lt (x + x₂) (show 0 < x₁ + x₂ by omega); omega
      | succ k ih =>
        intro x hxX z hk a1 a2
        by_cases q2 : f (x + (w + 1) + x₂) (z - c - c) = 2
        · have e := nowrap (S.strip a2).2 (w := w + 1)
            (by have := (S.strip q2).2; rwa [show x + (w + 1) + x₂ = x + x₂ + (w + 1) by omega] at this)
            (by omega) (by omega)
          have := Nat.mod_lt (x + x₂) (show 0 < x₁ + x₂ by omega)
          exact ih (x + (w + 1)) (by omega) (z - c)
            (by rw [show x + (w + 1) + x₂ = x + x₂ + (w + 1) by omega, e]; omega)
            (by rw [← a2]; congr 1; omega) q2
        · refine S.chain_end hc hbc (hX _ (by omega) _ a1) (hX _ (by omega) _ a2) (Or.inr fun n hn => q2 ?_)
          have := S.mono_le (n := 0) (m := n + 1) (x := x + (w + 1) + x₂) (z := z - c - c) (by omega) (by
            rw [← hn]; congr 1
            · rw [Nat.mul_succ]; omega
            · push_cast; ring)
          rwa [Nat.mul_zero, Nat.add_zero, Nat.cast_zero, zero_mul, sub_zero] at this
    intro x hxX z; exact main _ x hxX z le_rfl
  · obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_lt q
    have main : ∀ k x : ℕ, X ≤ x → ∀ z, x₁ + x₂ - (x + x₁) % (x₁ + x₂) ≤ k →
        f (x + x₁) z = 2 → f (x + x₂) (z - c) = 2 → False := by
      intro k
      induction k with
      | zero => intro x _ z hk; have := Nat.mod_lt (x + x₁) (show 0 < x₁ + x₂ by omega); omega
      | succ k ih =>
        intro x hxX z hk a1 a2
        by_cases q2 : f (x + (w + 1) + x₁) (z + c) = 2
        · have e := nowrap (S.strip a1).1 (w := w + 1)
            (by have := (S.strip q2).1; rwa [show x + (w + 1) + x₁ = x + x₁ + (w + 1) by omega] at this)
            (by omega) (by omega)
          have := Nat.mod_lt (x + x₁) (show 0 < x₁ + x₂ by omega)
          exact ih (x + (w + 1)) (by omega) (z + c)
            (by rw [show x + (w + 1) + x₁ = x + x₁ + (w + 1) by omega, e]; omega) q2
            (by rw [← a1]; congr 1
                · omega
                · ring)
        · refine S.chain_end hc hbc (hX _ (by omega) _ a1) (hX _ (by omega) _ a2) (Or.inl fun n hn => q2 ?_)
          have := S.mono_le (n := 0) (m := n + 1) (x := x + (w + 1) + x₁) (z := z + c) (by omega) (by
            rw [← hn]; congr 1
            · rw [Nat.mul_succ]; omega
            · push_cast; ring)
          rwa [Nat.mul_zero, Nat.add_zero, Nat.cast_zero, zero_mul, sub_zero] at this
    intro x hxX z; exact main _ x hxX z le_rfl

end Sys
end LengyelTransferPeriod

namespace LengyelTransferPeriod

lemma dsub {e : ℤ} (he : 0 < e) (Y : ℤ) : (Y - e) / e = Y / e - 1 := by
  have := Int.add_mul_ediv_right Y (-1) he.ne'
  rw [show Y - e = Y + (-1) * e by ring, this]; ring

lemma dadd {e : ℤ} (he : 0 < e) (Y : ℤ) : (Y + e) / e = Y / e + 1 := by
  have := Int.add_mul_ediv_right Y 1 he.ne'
  rw [show Y + e = Y + 1 * e by ring, this]

lemma D_down {b s : ℤ} (hb : 0 < b) (h : 0 ≤ s) (h' : s < b) (k : ℕ) :
    (D b (s - k * b) : ℤ) = (k : ℤ) % 2 := by
  induction k with
  | zero => simp [D_lo h h']
  | succ k ih =>
    have := D_add_b hb (s - ((k + 1 : ℕ) : ℤ) * b)
    rw [show s - ((k + 1 : ℕ) : ℤ) * b + b = s - k * b by push_cast; ring] at this
    have := D_le b (s - ((k + 1 : ℕ) : ℤ) * b)
    push_cast at *
    omega

namespace Sys
variable {b c : ℤ} {f : ℕ → ℤ → ℕ}

lemma ev (S : Sys b c 1 1 f) (n : ℕ) (z : ℤ) : f (2 * n) z ≤ 1 := by
  have := S.strip' (x := 2 * n) (r := 0) (n := n) z (by omega) (by omega) (by omega)
  have := S.le2 (2 * n) z
  omega

lemma ev_nim (S : Sys b c 1 1 f) (n : ℕ) (z : ℤ) : f (2 * n) (z + b) = 1 - f (2 * n) z := by
  have := S.ev n z
  rw [S.nim, ite_eq_right (by omega)]

lemma step2 (S : Sys b c 1 1 f) (n : ℕ) (z : ℤ) : f (2 * (n + 1)) (z - c) =
    if f (2 * n) (z - c) = f (2 * n) z ∨ f (2 * n) (z + c) = f (2 * n) z then f (2 * n) z
    else D b (z - c) := by
  have h1 := S.ev n z
  have h2 := S.ev n (z - c)
  have h3 := S.ev n (z + c)
  have e1 := S.step (2 * n + 1) z
  have e2 := S.step (2 * n + 1) (z - c)
  rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.add_sub_cancel] at e1 e2
  rw [sub_add_cancel] at e2
  rw [S.step (2 * (n + 1)), ite_eq_left (by omega), ite_eq_left (by omega), sub_add_cancel,
    show 2 * (n + 1) - 1 = 2 * n + 1 by omega, e1, e2]
  have h4 := D_le b z
  have h5 := D_le b (z - c)
  generalize f (2 * n) z = p at *
  generalize f (2 * n) (z - c) = q at *
  generalize f (2 * n) (z + c) = r at *
  generalize D b z = s at *
  generalize D b (z - c) = t at *
  interval_cases p <;> interval_cases q <;> interval_cases r <;> simp [st]

/-- Closed form of the even columns: nested stripes of width `b - c`. -/
lemma closed (S : Sys b c 1 1 f) {e : ℤ} (he : 0 < e) (hc : c = b - e) (hcb : e < b) (n : ℕ) :
    ∀ Y : ℤ, 0 ≤ Y → Y < b →
      (f (2 * n) (Y - n * c) : ℤ) = min (n : ℤ) (min (Y / e) ((b - 1 - Y) / e)) % 2 := by
  have hb := S.hb
  induction n with
  | zero =>
    intro Y h0 h1
    have a1 := Int.ediv_nonneg h0 he.le
    have a2 := Int.ediv_nonneg (show 0 ≤ b - 1 - Y by omega) he.le
    have := S.low (x := 0) (by omega) (by omega) Y
    rw [D_lo h0 h1] at this
    simp only [Nat.cast_zero, zero_mul, sub_zero, mul_zero, this]
    omega
  | succ n ih =>
    intro Y h0 h1
    have a1 := Int.ediv_nonneg h0 he.le
    have a2 := Int.ediv_nonneg (show 0 ≤ b - 1 - Y by omega) he.le
    have fY := ih Y h0 h1
    have st2 := S.step2 n (Y - n * c)
    rw [show Y - ((n + 1 : ℕ) : ℤ) * c = Y - n * c - c by push_cast; ring, st2]
    have hp : f (2 * n) (Y - n * c - c) = 1 - f (2 * n) (Y + e - n * c) := by
      have := S.ev_nim n (Y - n * c - c)
      rw [show Y - n * c - c + b = Y + e - n * c by rw [hc]; ring] at this
      have := S.ev n (Y - n * c - c); omega
    have hm : f (2 * n) (Y - n * c + c) = 1 - f (2 * n) (Y - e - n * c) := by
      rw [← S.ev_nim]; congr 1; rw [hc]; ring
    have l1 := S.ev n (Y - n * c)
    have l2 := S.ev n (Y + e - n * c)
    have l3 := S.ev n (Y - e - n * c)
    have b1 : ∀ k : ℤ, k ≤ Y / e ↔ k * e ≤ Y := fun k => Int.le_ediv_iff_mul_le he
    have b2 : ∀ k : ℤ, k ≤ (b - 1 - Y) / e ↔ k * e ≤ b - 1 - Y := fun k => Int.le_ediv_iff_mul_le he
    have d1 := dsub he Y
    have d2 := dadd he (b - 1 - Y)
    have d3 := dadd he Y
    have d4 := dsub he (b - 1 - Y)
    rw [show b - 1 - Y + e = b - 1 - (Y - e) by ring] at d2
    rw [show b - 1 - Y - e = b - 1 - (Y + e) by ring] at d4
    have c1 := b1 1
    have c2 := b2 1
    rw [one_mul] at c1 c2
    by_cases hA : (n : ℤ) + 1 ≤ Y / e ∧ (n : ℤ) + 1 ≤ (b - 1 - Y) / e
    · have g1 := ih (Y - e) (by omega) (by omega)
      have g2 := ih (Y + e) (by omega) (by omega)
      rw [d1, d2] at g1
      rw [d3, d4] at g2
      have k2 := (b2 _).1 hA.2
      have dd := D_down hb (s := Y + (n + 1) * e) (by nlinarith) (by linarith) (n + 1)
      rw [show Y + (n + 1) * e - ((n + 1 : ℕ) : ℤ) * b = Y - n * c - c by
        rw [hc]; push_cast; ring] at dd
      rw [ite_eq_right (by rw [hp, hm]; omega), dd]
      push_cast; omega
    · have hw : f (2 * n) (Y - n * c - c) = f (2 * n) (Y - n * c) ∨
          f (2 * n) (Y - n * c + c) = f (2 * n) (Y - n * c) := by
        rw [hp, hm]
        rcases le_or_gt (Y / e) ((b - 1 - Y) / e) with q | q
        · right
          by_cases q1 : 1 ≤ Y / e
          · have g1 := ih (Y - e) (by omega) (by omega)
            rw [d1, d2] at g1; omega
          · have g1 := ih (Y - e + b) (by omega) (by omega)
            have g2 := S.ev_nim n (Y - e - n * c)
            rw [show Y - e - n * c + b = Y - e + b - n * c by ring] at g2
            have : (b - 1 - (Y - e + b)) / e = 0 :=
              Int.ediv_eq_zero_of_lt (by omega) (by omega)
            have : 0 ≤ (Y - e + b) / e := Int.ediv_nonneg (by omega) he.le
            omega
        · left
          by_cases q1 : 1 ≤ (b - 1 - Y) / e
          · have g1 := ih (Y + e) (by omega) (by omega)
            rw [d3, d4] at g1; omega
          · have g1 := ih (Y + e - b) (by omega) (by omega)
            have g2 := S.ev_nim n (Y + e - b - n * c)
            rw [show Y + e - b - n * c + b = Y + e - n * c by ring] at g2
            have : (Y + e - b) / e = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
            have : 0 ≤ (b - 1 - (Y + e - b)) / e := Int.ediv_nonneg (by omega) he.le
            omega
      rw [ite_eq_left hw]
      push_cast; omega

/-- For `x₁ = x₂ = 1` the late even columns have exact vertical period `2b`. -/
lemma vert_exact (S : Sys b c 1 1 f) (c0 : 0 < c) (c1 : c < b) (hc : IsCoprime b c)
    (hne : ¬ (Odd b ∧ c = b - 1)) {X : ℕ} {t : ℤ}
    (h : ∀ x, X ≤ x → ∀ z, f x (z + t) = f x z) : 2 * b ∣ t := by
  have hb := S.hb
  obtain ⟨e, he⟩ : ∃ e, e = b - c := ⟨_, rfl⟩
  have e0 : 0 < e := by omega
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, X ≤ n ∧ b ≤ n := ⟨X + b.toNat, by omega, by omega⟩
  obtain ⟨F, hF⟩ : ∃ F : ℤ → ℤ, F = fun Y => (f (2 * n) (Y - n * c) : ℤ) := ⟨_, rfl⟩
  have F1 : ∀ Y, 0 ≤ Y → Y < b → F Y = min (Y / e) ((b - 1 - Y) / e) % 2 := by
    intro Y h0 h1
    rw [hF]; simp only
    rw [S.closed e0 (by omega) (by omega) n Y h0 h1, min_eq_right]
    have : Y / e ≤ Y := Int.ediv_le_self _ h0
    omega
  have Fb : ∀ Y, F (Y + b) = 1 - F Y := by
    intro Y
    have a := S.ev_nim n (Y - n * c)
    have a' := S.ev n (Y - n * c)
    rw [hF]; simp only
    rw [show Y + b - n * c = Y - n * c + b by ring, a]; omega
  have Ft : ∀ Y, F (Y + t) = F Y := by
    intro Y; rw [hF]; simp only
    rw [show Y + t - n * c = Y - n * c + t by ring, h _ (by omega)]
  have F2 : ∀ Y, F (Y + 2 * b) = F Y := by
    intro Y; rw [show Y + 2 * b = Y + b + b by ring, Fb, Fb]; ring
  have mult : ∀ s : ℤ, (∀ Y, F (Y + s) = F Y) → ∀ (k Y : ℤ), F (Y + s * k) = F Y := by
    intro s hs k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => intro Y; rw [← ih Y, ← hs (Y + s * i)]; congr 1; ring
    | pred i ih => intro Y; rw [← ih Y, ← hs (Y + s * (-i - 1))]; congr 1; ring
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = Int.gcd t (2 * b) := ⟨_, rfl⟩
  have Fd : ∀ Y, F (Y + d) = F Y := by
    intro Y
    rw [hd, Int.gcd_eq_gcd_ab, ← add_assoc, mult _ F2, mult _ Ft]
  have d1 : d ∣ t := hd ▸ Int.gcd_dvd_left ..
  obtain ⟨r, hr⟩ : d ∣ 2 * b := hd ▸ Int.gcd_dvd_right ..
  have dpos : 0 < d := by
    rcases (show 0 ≤ d by omega).eq_or_lt with q | q
    · rw [← q, zero_mul] at hr; omega
    · exact q
  have rpos : 0 < r := by by_contra q; nlinarith
  have F01 : ∀ Y, F Y = 0 ∨ F Y = 1 := by
    intro Y; have := S.ev n (Y - n * c); rw [hF]; simp only; omega
  rcases Int.even_or_odd' r with ⟨r', q | q⟩
  · exfalso
    have e1 := mult d Fd r' 0
    have e2 := Fb 0
    rw [show d * r' = b by rw [q] at hr; linarith] at e1
    have := F01 0
    omega
  · by_cases r0 : r' = 0
    · rw [r0] at q; rw [hr, q]; simpa using d1
    · exfalso
      obtain ⟨β, hβ⟩ : ∃ β, d = 2 * β := ⟨b - d * r', by rw [q] at hr; linarith⟩
      have hbβ : b = β * (2 * r' + 1) := by rw [q, hβ] at hr; linarith
      have β0 : 0 < β := by omega
      have r1 : 1 ≤ r' := by omega
      have β3 : 3 * β ≤ b := by nlinarith [mul_nonneg β0.le (sub_nonneg.2 r1)]
      have Fβ : ∀ Y, F (Y + β) = 1 - F Y := by
        intro Y
        rw [← Fb Y, ← mult d Fd r' (Y + β)]
        congr 1; rw [hbβ, hβ]; ring
      have v0 := F1 0 le_rfl hb
      have vb := F1 (b - 1) (by omega) (by omega)
      have w1 := F1 β (by omega) (by omega)
      have w2 := F1 (β - 1) (by omega) (by omega)
      have u1 := Fβ 0
      have u2 := Fβ (-1)
      have u3 := Fb (-1)
      rw [zero_add] at u1
      rw [show -1 + β = β - 1 by ring] at u2
      rw [show -1 + b = b - 1 by ring] at u3
      have z1 : (0 : ℤ) / e = 0 := Int.zero_ediv e
      have z2 : 0 ≤ (b - 1 - 0) / e := Int.ediv_nonneg (by omega) e0.le
      have z3 : (b - 1 - (b - 1)) / e = 0 := by rw [sub_self]; exact z1
      have z4 : 0 ≤ (b - 1) / e := Int.ediv_nonneg (by omega) e0.le
      have m1 : β / e ≤ (b - 1 - β) / e := Int.ediv_le_ediv e0 (by omega)
      have m2 : (β - 1) / e ≤ (b - 1 - (β - 1)) / e := Int.ediv_le_ediv e0 (by omega)
      rw [min_eq_left m1] at w1
      rw [min_eq_left m2] at w2
      have p1 : β / e % 2 = 1 := by omega
      have p2 : (β - 1) / e % 2 = 0 := by omega
      have eβ : e ∣ β := by
        by_contra hnd
        have hmod := Int.emod_nonneg β e0.ne'
        have hlt := Int.emod_lt_of_pos β e0
        have hne0 : β % e ≠ 0 := fun h => hnd (Int.dvd_of_emod_eq_zero h)
        have : (β - 1) / e = β / e := by
          have hh := Int.emod_add_mul_ediv β e
          rw [show β - 1 = (β % e - 1) + e * (β / e) by linarith,
            Int.add_mul_ediv_left _ _ e0.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
          ring
        omega
      have eb : e ∣ b := hbβ ▸ Dvd.dvd.mul_right eβ _
      have ec : e ∣ c := by rw [show c = b - e by omega]; exact Int.dvd_sub eb dvd_rfl
      have e1 : e = 1 := (Int.isUnit_iff.1 (hc.isUnit_of_dvd' eb ec)).resolve_right (by omega)
      apply hne
      refine ⟨?_, by omega⟩
      rw [e1, Int.ediv_one] at p1
      rw [hbβ]
      exact (Int.odd_iff.2 p1).mul ⟨r', rfl⟩

/-- For `x₁ = x₂ = 1` the `2`s survive outside the excluded cases. -/
lemma alive5 (S : Sys b c 1 1 f) (c0 : 0 < c) (c1 : c < b) (hc : IsCoprime b c)
    (hne : ¬ (Odd b ∧ c = b - 1))
    {X : ℕ} (hX : ∀ x, X ≤ x → ∀ z, f x z ≠ 2) : False := by
  have hb := S.hb
  have h := S.vert_exact c0 c1 hc hne (X := X + 1) (t := c) (by
    intro x hx z
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ x by omega)
    have a := S.ne1 y (z + c) (hX _ (by omega) _)
    have a' := S.ne2 y (z + c) (hX _ (by omega) _)
    rw [add_sub_cancel_right] at a'
    have := hX y (by omega) (z + c)
    have := hX (y + 1) (by omega) (z + c)
    have := hX (y + 1) (by omega) z
    have := S.le2 y (z + c)
    have := S.le2 (y + 1) (z + c)
    have := S.le2 (y + 1) z
    omega)
  have := Int.le_of_dvd c0 h
  omega

end Sys
end LengyelTransferPeriod

namespace LengyelTransferPeriod

/-- The reduced array of `L(b; x₁, 0; x₂, c)`. -/
def arr (b c : ℤ) (x₁ x₂ : ℕ) (x : ℕ) (z : ℤ) : ℕ :=
  st (if _h : 0 < x₁ ∧ x₁ ≤ x then arr b c x₁ x₂ (x - x₁) z else 2)
    (if _h : 0 < x₂ ∧ x₂ ≤ x then arr b c x₁ x₂ (x - x₂) (z + c) else 2) (D b z)
termination_by x

lemma arr_sys {b c : ℤ} {x₁ x₂ : ℕ} (hb : 0 < b) (h1 : 0 < x₁) (h2 : 0 < x₂) :
    Sys b c x₁ x₂ (arr b c x₁ x₂) :=
  ⟨hb, h1, h2, fun x z => by rw [arr]; simp [h1, h2]⟩

namespace Sys
variable {b c : ℤ} {x₁ x₂ : ℕ} {f : ℕ → ℤ → ℕ}

/-- Reflection `z ↦ b - 1 - z` replaces `c` by `2b - c`. -/
lemma refl (S : Sys b c x₁ x₂ f) : Sys b (2 * b - c) x₁ x₂ (fun x z => f x (b - 1 - z)) where
  hb := S.hb
  h1 := S.h1
  h2 := S.h2
  step x z := by
    have e : f (x - x₂) (b - 1 - z + c) = f (x - x₂) (b - 1 - (z + (2 * b - c))) := by
      rw [← S.per (x - x₂) (b - 1 - (z + (2 * b - c))) 1]; congr 1; ring
    rw [S.step x (b - 1 - z), D_refl S.hb, e]

/-- The nim-value coded by an entry of the reduced array. -/
def enc (b : ℤ) (f : ℕ → ℤ → ℕ) (p : ℕ × ℕ) : ℕ :=
  if f p.1 p.2 = 2 then 2 + D b p.2 else f p.1 p.2

lemma mex_eq {b x₁ y₁ x₂ y₂ : ℕ} {g : ℕ × ℕ → ℕ} {p : ℕ × ℕ} {m : ℕ}
    (h : ∀ q, Move b x₁ y₁ x₂ y₂ p q → g q ≠ m)
    (h' : ∀ k < m, ∃ q, Move b x₁ y₁ x₂ y₂ p q ∧ g q = k) :
    m = sInf {n | ∀ q, Move b x₁ y₁ x₂ y₂ p q → g q ≠ n} := by
  apply le_antisymm
  · have hm : m ∈ {n | ∀ q, Move b x₁ y₁ x₂ y₂ p q → g q ≠ n} := h
    refine le_csInf ⟨m, hm⟩ ?_
    intro n hn
    by_contra hlt
    obtain ⟨q, hq, e⟩ := h' n (by omega)
    exact hn q hq e
  · exact Nat.sInf_le h

lemma enc_nim {b y₂ : ℕ} (S : Sys (b : ℤ) (y₂ : ℤ) x₁ x₂ f) :
    IsNimValue b x₁ 0 x₂ y₂ (enc b f) := by
  rintro ⟨x, y⟩
  have hb := S.hb
  have h1 := S.h1
  have h2 := S.h2
  have V : b ≤ y → f x y = (if f x ((y - b : ℕ) : ℤ) = 2 then 2 else 1 - f x ((y - b : ℕ) : ℤ)) ∧
      D b y = 1 - D b ((y - b : ℕ) : ℤ) := by
    intro h
    have e : (y : ℤ) = ((y - b : ℕ) : ℤ) + b := by omega
    constructor
    · conv_lhs => rw [e]
      exact S.nim _ _
    · conv_lhs => rw [e]
      exact D_add_b hb _
  have D0 : ¬ b ≤ y → D b y = 0 := fun h => D_lo (by omega) (by omega)
  have st0 := S.step x y
  have ly := D_le b y
  have lv := D_le b ((y - b : ℕ) : ℤ)
  have lfv := S.le2 x ((y - b : ℕ) : ℤ)
  have la := S.le2 (x - x₁) y
  have ld := S.le2 (x - x₂) ((y : ℤ) + y₂)
  have lc := D_le b ((y : ℤ) + y₂)
  have mv1 : b ≤ y → Move b x₁ 0 x₂ y₂ (x, y) (x, y - b) := fun h => Or.inl ⟨h, rfl⟩
  have mv2 : x₁ ≤ x → Move b x₁ 0 x₂ y₂ (x, y) (x - x₁, y) := fun h => Or.inr (Or.inl ⟨h, rfl⟩)
  have mv3 : x₂ ≤ x → Move b x₁ 0 x₂ y₂ (x, y) (x - x₂, y + y₂) :=
    fun h => Or.inr (Or.inr ⟨h, rfl⟩)
  apply mex_eq
  · rintro ⟨x', y'⟩ (⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩)
    · simp only [Prod.mk.injEq] at e h
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨V1, V2⟩ := V h
      unfold enc; simp only
      split_ifs at * <;> omega
    · simp only [Prod.mk.injEq, add_zero] at e h
      obtain ⟨rfl, rfl⟩ := e
      unfold enc; simp only
      rw [ite_eq_left h] at st0
      unfold st at st0
      split_ifs at * <;> omega
    · simp only [Prod.mk.injEq] at e h
      obtain ⟨rfl, rfl⟩ := e
      unfold enc; simp only
      rw [ite_eq_left h] at st0
      push_cast
      unfold st at st0
      split_ifs at * <;> omega
  · intro k hk
    have hk' : k < if f x y = 2 then 2 + D b y else f x y := hk
    have A : x₁ ≤ x → f (x - x₁) y = k → k < 2 → ∃ q, Move b x₁ 0 x₂ y₂ (x, y) q ∧ enc b f q = k :=
      fun h e e' => ⟨_, mv2 h, by unfold enc; simp only; rw [ite_eq_right (by omega), e]⟩
    have B : x₂ ≤ x → f (x - x₂) ((y : ℤ) + y₂) = k → k < 2 →
        ∃ q, Move b x₁ 0 x₂ y₂ (x, y) q ∧ enc b f q = k :=
      fun h e e' => ⟨_, mv3 h, by
        unfold enc; simp only; push_cast; rw [ite_eq_right (by omega), e]⟩
    have C : b ≤ y → enc b f (x, y - b) = k → ∃ q, Move b x₁ 0 x₂ y₂ (x, y) q ∧ enc b f q = k :=
      fun h e => ⟨_, mv1 h, e⟩
    unfold enc at C; simp only at C
    have l0 := S.le2 x y
    rcases (by omega : f x y = 0 ∨ f x y = 1 ∨ f x y = 2) with e | e | e
    · rw [ite_eq_right (by omega)] at hk'; omega
    · rw [ite_eq_right (by omega)] at hk'
      by_cases a0 : x₁ ≤ x ∧ f (x - x₁) y = 0
      · exact A a0.1 (by omega) (by omega)
      by_cases d0 : x₂ ≤ x ∧ f (x - x₂) ((y : ℤ) + y₂) = 0
      · exact B d0.1 (by omega) (by omega)
      have a1 : (if x₁ ≤ x then f (x - x₁) y else 2) ≠ 0 := by
        split_ifs with q
        · exact fun h => a0 ⟨q, h⟩
        · omega
      have d1 : (if x₂ ≤ x then f (x - x₂) ((y : ℤ) + y₂) else 2) ≠ 0 := by
        split_ifs with q
        · exact fun h => d0 ⟨q, h⟩
        · omega
      have Dy : D b y = 1 := by
        rw [e] at st0; unfold st at st0; split_ifs at st0 <;> omega
      have q3 : b ≤ y := by by_contra q; have := D0 q; omega
      have V1 := (V q3).1
      rw [e] at V1
      refine C q3 ?_
      split_ifs at V1 ⊢ <;> omega
    · rw [ite_eq_left e] at hk'
      obtain ⟨p1, p2, p3, p4, p5⟩ := S.two e
      by_cases k2 : k = 2
      · have q3 : b ≤ y := by by_contra q; have := D0 q; omega
        obtain ⟨V1, V2⟩ := V q3
        rw [e] at V1
        refine C q3 ?_
        split_ifs at V1 ⊢ <;> omega
      · by_cases a0 : f (x - x₁) y = k
        · exact A p1 a0 (by omega)
        · exact B p2 (by omega) (by omega)

end Sys

/-- Nim-values are unique. -/
lemma nim_unique {b x₁ y₁ x₂ y₂ : ℕ} (hb : 0 < b) (h1 : 0 < x₁) (h2 : 0 < x₂) {g g' : ℕ × ℕ → ℕ}
    (h : IsNimValue b x₁ y₁ x₂ y₂ g) (h' : IsNimValue b x₁ y₁ x₂ y₂ g') : g = g' := by
  have key : ∀ x y, g (x, y) = g' (x, y) := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ihx =>
      intro y
      induction y using Nat.strong_induction_on with
      | _ y ihy =>
        rw [h, h']
        congr 1; ext n
        have : ∀ q, Move b x₁ y₁ x₂ y₂ (x, y) q → g q = g' q := by
          rintro ⟨x', y'⟩ (⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩) <;> simp only [Prod.mk.injEq] at e h <;>
            obtain ⟨rfl, rfl⟩ := e
          · exact ihy _ (by omega)
          · exact ihx _ (by omega) _
          · exact ihx _ (by omega) _
        constructor <;> intro hn q hq
        · rw [← this q hq]; exact hn q hq
        · rw [this q hq]; exact hn q hq
  funext ⟨x, y⟩; exact key x y

end LengyelTransferPeriod

namespace LengyelTransferPeriod
namespace Sys
variable {b c : ℤ} {x₁ x₂ : ℕ} {f : ℕ → ℤ → ℕ}

/-- `2`s survive, the array is eventually diagonally periodic, late columns have period `2b`. -/
def Good (b c : ℤ) (x₁ x₂ : ℕ) (f : ℕ → ℤ → ℕ) : Prop :=
  (∀ X, ∃ x, X ≤ x ∧ ∃ z, f x z = 2) ∧
  (∃ X, ∀ x, X ≤ x → ∀ z, f (x + (x₁ + x₂)) (z - c) = f x z) ∧
  (∀ (X : ℕ) (t : ℤ), (∀ x, X ≤ x → ∀ z, f x (z + t) = f x z) → 2 * b ∣ t)

lemma good_refl (S : Sys b c x₁ x₂ f)
    (h : Good b (2 * b - c) x₁ x₂ (fun x z => f x (b - 1 - z))) : Good b c x₁ x₂ f := by
  obtain ⟨A, ⟨X, B⟩, C⟩ := h
  refine ⟨fun X => ?_, ⟨X, fun x hx z => ?_⟩, fun X t ht => ?_⟩
  · obtain ⟨x, hx, z, hz⟩ := A X
    exact ⟨x, hx, _, hz⟩
  · have := B x hx (b - 1 - z)
    simp only [sub_sub_cancel] at this
    rw [← this, ← S.per _ (z - c) 1]; congr 1; ring
  · have := C X (-t) (fun x hx z => by
      show f x (b - 1 - (z + -t)) = f x (b - 1 - z)
      rw [← ht x hx (b - 1 - z)]; congr 1; ring)
    exact (dvd_neg).1 this

lemma alive_of (hf : ∀ X : ℕ, (∀ x, X ≤ x → ∀ z, f x z ≠ 2) → False) :
    ∀ X, ∃ x, X ≤ x ∧ ∃ z, f x z = 2 := by
  intro X; by_contra h; push Not at h; exact hf X h

lemma good_ne (S : Sys b c x₁ x₂ f) (hc : IsCoprime b c) (hbc : 2 ≤ b ∨ c = 1) (hx : x₁ ≠ x₂)
    (hf : ∀ X : ℕ, (∀ x, X ≤ x → ∀ z, f x z ≠ 2) → False) : Good b c x₁ x₂ f := by
  have p1 := S.h1
  have p2 := S.h2
  refine ⟨alive_of hf, S.diag_ne hc hbc hx, fun X t ht => D_exact S.hb fun z => ?_⟩
  have P := fun z => S.pers_low (j := 0) z (by omega) (by omega) (by omega) X
  rw [← P (z + t), ← P z, ← ht _ (S.big 0 X) (z - X * c)]
  congr 1; ring

lemma diag11 (S : Sys b c 1 1 f) (c0 : 0 < c) (c1 : c < b) :
    ∃ X, ∀ x, X ≤ x → ∀ z, f (x + (1 + 1)) (z - c) = f x z := by
  have hb := S.hb
  have E : ∀ n : ℕ, b ≤ n → ∀ z, f (2 * (n + 1)) (z - c) = f (2 * n) z := by
    intro n hn z
    have base : ∀ Y : ℤ, 0 ≤ Y → Y < b →
        f (2 * (n + 1)) (Y - n * c - c) = f (2 * n) (Y - n * c) := by
      intro Y h0 h1
      have a := S.closed (e := b - c) (by omega) (by ring) (by omega) n Y h0 h1
      have a' := S.closed (e := b - c) (by omega) (by ring) (by omega) (n + 1) Y h0 h1
      have l : Y / (b - c) ≤ Y := Int.ediv_le_self _ h0
      rw [min_eq_right (by omega)] at a
      rw [min_eq_right (by push_cast; omega),
        show Y - ((n + 1 : ℕ) : ℤ) * c = Y - n * c - c by push_cast; ring] at a'
      omega
    obtain ⟨r, k, h0, h1, hr⟩ := rep hb (z + n * c)
    rcases lt_or_ge r b with q | q
    · have := base r h0 q
      rw [← S.per _ _ k, ← S.per (2 * n) _ k] at this
      rw [show z - c = r - n * c - c + 2 * b * k by linarith, this]
      congr 1; linarith
    · have := base (r - b) (by omega) (by omega)
      have a1 := S.ev_nim (n + 1) (r - b - n * c - c)
      have a2 := S.ev_nim n (r - b - n * c)
      rw [this, ← a2, ← S.per _ _ k, ← S.per (2 * n) _ k] at a1
      rw [show z - c = r - b - n * c - c + b + 2 * b * k by linarith, a1]
      congr 1; linarith
  refine ⟨2 * b.toNat, fun x hx z => ?_⟩
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' x
  · exact E n (by omega) z
  · have e1 := E n (by omega) z
    have e2 := E n (by omega) (z + c)
    rw [add_sub_cancel_right] at e2
    have l1 := S.ev n z
    have l2 := S.ev n (z + c)
    rw [S.step (2 * n + 1 + (1 + 1)), S.step (2 * n + 1), ite_eq_left (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), sub_add_cancel,
      show 2 * n + 1 + (1 + 1) - 1 = 2 * (n + 1) by omega, Nat.add_sub_cancel, e1, e2]
    unfold st; split_ifs <;> omega

lemma good_11 (S : Sys b c 1 1 f) (c0 : 0 < c) (c1 : c < b) (hc : IsCoprime b c)
    (hne : ¬ (Odd b ∧ c = b - 1)) : Good b c 1 1 f :=
  ⟨alive_of fun _ hX => S.alive5 c0 c1 hc hne hX, S.diag11 c0 c1,
    fun _ _ h => S.vert_exact c0 c1 hc hne h⟩

/-- Outside the excluded cases the array is `Good`. -/
lemma good_all {b x₁ x₂ c : ℕ} {f : ℕ → ℤ → ℕ} (S : Sys (b : ℤ) (c : ℤ) x₁ x₂ f)
    (c0 : 0 < c) (c1 : c < 2 * b) (hx : Nat.Coprime x₁ x₂) (hc : Nat.Coprime b c)
    (hne : ¬ Excluded b x₁ x₂ c) : Good b c x₁ x₂ f := by
  have p1 := S.h1
  have p2 := S.h2
  have hb := S.hb
  have hc' : IsCoprime (b : ℤ) (c : ℤ) := Nat.isCoprime_iff_coprime.2 hc
  unfold Excluded at hne
  push Not at hne
  obtain ⟨-, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := hne
  have hbc : (2 : ℤ) ≤ b ∨ (c : ℤ) = 1 := by omega
  by_cases e : x₁ = x₂
  · subst e
    obtain rfl : x₁ = 1 := by simpa using hx
    have cb := n7 rfl rfl
    rcases lt_or_gt_of_ne cb with q | q
    · refine S.good_11 (by omega) (by omega) hc' ?_
      rintro ⟨o, h⟩
      exact n5 (by exact_mod_cast o) rfl rfl (by omega)
    · refine S.good_refl (S.refl.good_11 (by omega) (by omega) ?_ ?_)
      · have := (IsCoprime.neg_right hc').add_mul_left_right 2
        rwa [show -(c : ℤ) + b * 2 = 2 * b - c by ring] at this
      · rintro ⟨o, h⟩
        exact n6 (by exact_mod_cast o) rfl rfl (by omega)
  refine S.good_ne hc' hbc e fun X hX => ?_
  rcases lt_or_gt_of_ne e with q | q
  · rcases lt_or_ge x₂ (2 * x₁) with q2 | q2
    · refine S.alive2 (w := x₂ - x₁) (by omega) (by omega) (by omega) hx hc' (by omega) (by omega)
        ?_ ?_ hX
      · rintro ⟨h1, h2, h3⟩
        exact n8 (by omega) h2 (Or.inl (by omega)) (by omega)
      · rintro ⟨h1, h2, h3, h4⟩
        have := n9 (by omega) h2 h3
        omega
    · refine S.alive4 q2 hx hc' (by omega) (by omega) ?_ hX
      rintro h ⟨h1, h2⟩
      exact n2 ⟨x₂, h1, by rw [h, mul_one]⟩ (by omega)
  · rcases lt_or_ge x₁ (2 * x₂) with q2 | q2
    · refine S.alive1 (w := x₁ - x₂) (by omega) (by omega) (by omega) hx hc' (by omega) (by omega)
        ?_ ?_ hX
      · rintro ⟨h1, h2, h3⟩
        exact n8 (by omega) h2 (Or.inr (by omega)) (by omega)
      · rintro ⟨h1, h2, h3, h4⟩
        have := n10 (by omega) h2 h3
        omega
    · refine S.alive3 q2 hx hc' (by omega) (by omega) ?_ hX
      rintro h ⟨m, hm⟩
      have hm' : (x₁ : ℤ) * c = (2 * m - x₁ + 1) * b := by
        have : ((x₁ - 1 : ℕ) : ℤ) = x₁ - 1 := by omega
        rw [this] at hm; linear_combination hm
      have pos : 0 < 2 * m - x₁ + 1 := by
        have : (0 : ℤ) < x₁ * c := by positivity
        rw [hm'] at this
        exact pos_of_mul_pos_left this hb.le
      obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) = 2 * m - x₁ + 1 := ⟨(2 * m - x₁ + 1).toNat, by omega⟩
      have hm2 : x₁ * c = M * b := by rw [← hM] at hm'; exact_mod_cast hm'
      rcases Nat.even_or_odd x₁ with o | o
      · refine n4 x₁ o (by rw [h, mul_one]) M ?_ hm2
        rw [Nat.even_iff] at o; rw [Nat.odd_iff]; omega
      · refine n3 x₁ o (by rw [h, mul_one]) M ?_ hm2
        rw [Nat.odd_iff] at o; rw [Nat.even_iff]; omega

/-- Surviving `2`s force every eventual horizontal period to be a multiple of `x₁ + x₂`. -/
lemma N_dvd (S : Sys b c x₁ x₂ f) (hA : ∀ X, ∃ x, X ≤ x ∧ ∃ z, f x z = 2) {p X : ℕ}
    (h : ∀ x, X ≤ x → ∀ z, f (x + p) z = f x z) : x₁ + x₂ ∣ p := by
  have p1 := S.h1
  obtain ⟨x, hx, z, hz⟩ := hA X
  have all : ∀ k : ℕ, f (x + k * p) z = 2 := by
    intro k
    induction k with
    | zero => simpa using hz
    | succ k ih => rw [← ih, ← h (x + k * p) (by omega)]; congr 1; ring
  obtain ⟨N, hN⟩ : ∃ N, N = x₁ + x₂ := ⟨_, rfl⟩
  have st1 := fun k => S.strip (all k)
  simp only [← hN] at st1 ⊢
  by_contra hnd
  have dN : Nat.gcd p N ∣ N := Nat.gcd_dvd_right ..
  have dlt : Nat.gcd p N < N := lt_of_le_of_ne (Nat.le_of_dvd (by omega) dN)
    fun e => hnd (Nat.gcd_eq_right_iff_dvd.1 e)
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd dlt
  obtain ⟨d, hd⟩ : ∃ d, d = Nat.gcd p N := ⟨_, rfl⟩
  rw [← hd] at dN dlt hm
  obtain ⟨t, ht⟩ := dN
  have d0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with q | q
    · rw [q, zero_mul] at ht; omega
    · exact q
  have t2 : 2 ≤ t := by
    by_contra q
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl <;> omega
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' t2
  have key : (x + m * ((s + 1) * (x / d)) * p) % N = x % d := by
    have e1 : m * ((s + 1) * (x / d)) * p ≡ d * ((s + 1) * (x / d)) [MOD N] := by
      have : p * m ≡ d [MOD N] := by
        rw [Nat.ModEq, hm, Nat.mod_eq_of_lt dlt]
      have := this.mul_right ((s + 1) * (x / d))
      rwa [show p * m * ((s + 1) * (x / d)) = m * ((s + 1) * (x / d)) * p by ring] at this
    have e2 := e1.add_left x
    rw [Nat.ModEq] at e2
    rw [e2]
    have e3 : x + d * ((s + 1) * (x / d)) = x % d + N * (x / d) := by
      have := Nat.mod_add_div x d
      calc x + d * ((s + 1) * (x / d)) = (x % d + d * (x / d)) + d * ((s + 1) * (x / d)) := by
            rw [this]
        _ = _ := by rw [ht]; ring
    rw [e3, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt ((Nat.mod_lt _ d0).trans dlt)
  have := st1 (m * ((s + 1) * (x / d)))
  rw [key] at this
  have := Nat.mod_lt x d0
  have : 2 * d ≤ N := by rw [ht]; nlinarith
  omega

lemma diag_iter {X : ℕ} (hB : ∀ x, X ≤ x → ∀ z, f (x + (x₁ + x₂)) (z - c) = f x z) (k : ℕ) :
    ∀ x, X ≤ x → ∀ z, f (x + (x₁ + x₂) * k) z = f x (z + k * c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro x hx z
    have := hB (x + (x₁ + x₂) * k) (by omega) (z + c)
    rw [add_sub_cancel_right, ih x hx] at this
    rw [show x + (x₁ + x₂) * (k + 1) = x + (x₁ + x₂) * k + (x₁ + x₂) by ring, this]
    congr 1; push_cast; ring

lemma period_iff (S : Sys b c x₁ x₂ f) (G : Good b c x₁ x₂ f) (p : ℕ) :
    (∃ X, ∀ x, X ≤ x → ∀ z, f (x + p) z = f x z) ↔ ∃ k : ℕ, p = (x₁ + x₂) * k ∧ 2 * b ∣ k * c := by
  obtain ⟨A, ⟨X, B⟩, C⟩ := G
  constructor
  · rintro ⟨Y, h⟩
    obtain ⟨k, rfl⟩ := S.N_dvd A h
    refine ⟨k, rfl, C (X + Y) _ fun x hx z => ?_⟩
    rw [← diag_iter B k x (by omega) z, h x (by omega)]
  · rintro ⟨k, rfl, m, hm⟩
    exact ⟨X, fun x hx z => by rw [diag_iter B k x hx z, hm, S.per]⟩

/-- Horizontal periods of the nim-values are those of the reduced array. -/
lemma enc_period {b : ℕ} (S : Sys (b : ℤ) c x₁ x₂ f) (p : ℕ) :
    (∃ X, ∀ x, X ≤ x → ∀ y : ℕ, enc b f (x + p, y) = enc b f (x, y)) ↔
      ∃ X, ∀ x, X ≤ x → ∀ z, f (x + p) z = f x z := by
  constructor
  · rintro ⟨X, h⟩
    refine ⟨X, fun x hx z => ?_⟩
    obtain ⟨r, k, h0, h1, rfl⟩ := rep S.hb z
    obtain ⟨y, rfl⟩ : ∃ y : ℕ, (y : ℤ) = r := ⟨r.toNat, by omega⟩
    rw [S.per, S.per]
    have := h x hx y
    have l1 := S.le2 (x + p) y
    have l2 := S.le2 x y
    unfold enc at this; simp only at this
    split_ifs at this <;> omega
  · rintro ⟨X, h⟩
    exact ⟨X, fun x hx y => by unfold enc; simp only; rw [h x hx]⟩

end Sys

/-- The nim-value function of `L(b; x₁, 0; x₂, y₂)` exists. -/
theorem exists_isNimValue {b x₁ x₂ : ℕ} (y₂ : ℕ) (hb : 0 < b) (h1 : 0 < x₁) (h2 : 0 < x₂) :
    ∃ g, IsNimValue b x₁ 0 x₂ y₂ g :=
  ⟨_, (arr_sys (c := (y₂ : ℤ)) (by exact_mod_cast hb) h1 h2).enc_nim⟩

/-- All eventual horizontal periods, outside the excluded cases. -/
theorem isHorizontalPeriod_iff {b x₁ x₂ y₂ : ℕ} (hb : 0 < b) (h1 : 0 < x₁) (h2 : 0 < x₂)
    (hy : 0 < y₂) (hy' : y₂ < 2 * b) (hx : Nat.gcd x₁ x₂ = 1) (hc : Nat.gcd b y₂ = 1)
    (hne : ¬ Excluded b x₁ x₂ y₂) {g : ℕ × ℕ → ℕ} (hg : IsNimValue b x₁ 0 x₂ y₂ g) (p : ℕ) :
    IsHorizontalPeriod g p ↔ 0 < p ∧ 2 * b * (x₁ + x₂) / Nat.gcd (2 * b) y₂ ∣ p := by
  have S := arr_sys (b := (b : ℤ)) (c := (y₂ : ℤ)) (by exact_mod_cast hb) h1 h2
  rw [nim_unique hb h1 h2 hg S.enc_nim]
  unfold IsHorizontalPeriod
  rw [S.enc_period, S.period_iff (S.good_all hy hy' hx hc hne)]
  refine and_congr_right fun _ => ?_
  obtain ⟨G, hG⟩ : ∃ G, G = Nat.gcd (2 * b) y₂ := ⟨_, rfl⟩
  have G0 : 0 < G := hG ▸ Nat.gcd_pos_of_pos_right _ hy
  obtain ⟨u, v, huv, hu, hv⟩ := Nat.exists_coprime (2 * b) y₂
  rw [← hG] at hu hv ⊢
  rw [show 2 * b * (x₁ + x₂) / G = u * (x₁ + x₂) by
    rw [hu, show u * G * (x₁ + x₂) = u * (x₁ + x₂) * G by ring, Nat.mul_div_cancel _ G0]]
  have e : ∀ k : ℕ, (2 * (b : ℤ) ∣ k * y₂) ↔ u ∣ k := by
    intro k
    rw [show (2 * (b : ℤ) ∣ k * y₂) ↔ 2 * b ∣ k * y₂ by exact_mod_cast Iff.rfl, hu, hv,
      ← mul_assoc, Nat.mul_dvd_mul_iff_right G0]
    exact huv.dvd_mul_right
  constructor
  · rintro ⟨k, rfl, hk⟩
    rw [mul_comm]; exact Nat.mul_dvd_mul_left _ ((e k).1 hk)
  · rintro ⟨m, rfl⟩
    exact ⟨u * m, by ring, (e _).2 (dvd_mul_right ..)⟩

/-- **Danai–Ellis–Thanatipanonda, arXiv:2602.14325, main conjecture.** The least (eventual)
horizontal period of `L(b; x₁, 0; x₂, y₂)` is `2b(x₁+x₂)/gcd(2b,y₂)`. -/
theorem horizontal_period {b x₁ x₂ y₂ : ℕ} (hb : 0 < b) (h1 : 0 < x₁) (h2 : 0 < x₂)
    (hy : 0 < y₂) (hy' : y₂ < 2 * b) (hx : Nat.gcd x₁ x₂ = 1) (hc : Nat.gcd b y₂ = 1)
    (hne : ¬ Excluded b x₁ x₂ y₂) {g : ℕ × ℕ → ℕ} (hg : IsNimValue b x₁ 0 x₂ y₂ g) :
    IsLeast {p | IsHorizontalPeriod g p} (2 * b * (x₁ + x₂) / Nat.gcd (2 * b) y₂) := by
  have key := isHorizontalPeriod_iff hb h1 h2 hy hy' hx hc hne hg
  constructor
  · refine (key _).2 ⟨Nat.div_pos ?_ (Nat.gcd_pos_of_pos_right _ hy), dvd_rfl⟩
    exact (Nat.gcd_le_left _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  · intro p hp
    exact Nat.le_of_dvd hp.1 ((key p).1 hp).2

end LengyelTransferPeriod

#print axioms LengyelTransferPeriod.horizontal_period
#print axioms LengyelTransferPeriod.isHorizontalPeriod_iff
#print axioms LengyelTransferPeriod.exists_isNimValue
