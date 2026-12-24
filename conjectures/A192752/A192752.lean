-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# OEIS A192752: Mathar's 2014 conjecture

The entry: "Constant term of the reduction by x^2->x+1 of the polynomial p(n,x)",
where p(0,x) = 1 and p(n,x) = x*p(n-1,x) + 4n+3 for n > 0.

Reducing by x^2 -> x+1 (replace x^2 by x+1 until the degree is below 2) gives the
remainder of p(n,x) on division by the monic x^2 - x - 1, written `p n %ₘ q` below.

Mathar's conjecture (May 04 2014): G.f. (1+5x-2x^2)/((x-1)(x^2+x-1)),
a(n) = A000071(n+3) + 5*A000071(n+2) - 2*A000071(n+1), first differences in A022136.
`gf_rat` states the g.f. literally over ℚ; `gf` is the same identity over ℤ with the
denominator (x-1)(x^2+x-1) = 1 - 2x + x^3 cleared. `fib_form` and `first_diff` are the
other two clauses (A022136 = 5, 11, 16, ... matches the differences from a(2)-a(1) on).
-/

namespace A192752

open Polynomial

/-- p(n,x) from the entry's Comments. -/
noncomputable def p : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => X * p n + C (4 * ((n : ℤ) + 1) + 3)

/-- The reducing polynomial: x^2 -> x+1 means working modulo x^2 - x - 1. -/
noncomputable def q : ℤ[X] := X ^ 2 - X - 1

/-- A192752(n): constant term of the reduction of p(n,x). -/
noncomputable def a (n : ℕ) : ℤ := (p n %ₘ q).coeff 0

lemma q_monic : q.Monic := by unfold q; monicity!

lemma q_degree : q.degree = 2 := by unfold q; compute_degree!

/-- Coefficients of the reduction, `R(p(n)) = u n * x + v n`. -/
def uv : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((uv n).1 + (uv n).2, (uv n).1 + 4 * ((n : ℤ) + 1) + 3)

lemma p_decomp (n : ℕ) :
    ∃ s, C (uv n).1 * X + C (uv n).2 + q * s = p n := by
  induction n with
  | zero => exact ⟨0, by simp [uv, p]⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨X * s + C (uv n).1, ?_⟩
    simp only [p, uv, ← hs, q, C_add, C_mul]
    ring

lemma reduce (n : ℕ) : p n %ₘ q = C (uv n).1 * X + C (uv n).2 := by
  obtain ⟨s, hs⟩ := p_decomp n
  exact (div_modByMonic_unique s _ q_monic ⟨hs, q_degree ▸ degree_linear_lt⟩).2

lemma a_eq (n : ℕ) : a n = (uv n).2 := by simp [a, reduce]

/-- The entry's data, offset 0. -/
example : (List.range 35).map a =
    [1,7,12,23,39,66,109,179,292,475,771,1250,2025,3279,5308,8591,13903,
     22498,36405,58907,95316,154227,249547,403778,653329,1057111,1710444,
     2767559,4478007,7245570,11723581,18969155,30692740,49661899,80354643] := by
  rw [show a = fun n => (uv n).2 from funext a_eq]; decide

lemma rec3 (n : ℕ) : a (n + 3) = 2 * a (n + 2) - a n := by
  simp only [a_eq, uv]
  push_cast
  ring

/-- Mathar's conjectured generating function, cleared of its unit denominator. -/
theorem gf :
    (1 - 2 * PowerSeries.X + PowerSeries.X ^ 3) * PowerSeries.mk a =
      (1 + 5 * PowerSeries.X - 2 * PowerSeries.X ^ 2 : PowerSeries ℤ) := by
  ext n
  rcases n with _ | _ | _ | k
  all_goals simp [sub_eq_add_neg, add_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X, mul_assoc]
  · simp [a_eq, uv]
  · simp [a_eq, uv]
  · simp [a_eq, uv]
  · rw [show k + 1 + 1 + 1 = k + 3 from rfl, rec3]; ring

/-- The conjecture as written, over ℚ where the denominator can be inverted. -/
theorem gf_rat :
    PowerSeries.mk (fun n => (a n : ℚ)) =
      (1 + 5 * PowerSeries.X - 2 * PowerSeries.X ^ 2 : PowerSeries ℚ) *
      ((PowerSeries.X - 1) * (PowerSeries.X ^ 2 + PowerSeries.X - 1))⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp),
    show ((PowerSeries.X - 1) * (PowerSeries.X ^ 2 + PowerSeries.X - 1) : PowerSeries ℚ) =
      1 - 2 * PowerSeries.X + PowerSeries.X ^ 3 by ring, mul_comm]
  ext n
  rcases n with _ | _ | _ | k
  all_goals simp [sub_eq_add_neg, add_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X, mul_assoc]
  · simp [a_eq, uv]
  · simp [a_eq, uv]; norm_num
  · simp [a_eq, uv]; norm_num
  · rw [show k + 1 + 1 + 1 = k + 3 from rfl, rec3]; push_cast; ring

/-- A000071(n) = Fibonacci(n) - 1. -/
def A000071 (n : ℕ) : ℤ := Nat.fib n - 1

theorem fib_form (n : ℕ) :
    a n = A000071 (n + 3) + 5 * A000071 (n + 2) - 2 * A000071 (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ | 1, _ | 2, _ => simp [a_eq, uv, A000071, Nat.fib_add_two]
    | k + 3, ih =>
      rw [rec3, ih k (by omega), ih (k + 2) (by omega)]
      simp only [A000071, Nat.fib_add_two]
      push_cast
      ring

/-- A022136: Fibonacci sequence beginning 5, 11. -/
def A022136 : ℕ → ℤ
  | 0 => 5
  | 1 => 11
  | n + 2 => A022136 n + A022136 (n + 1)

theorem first_diff (n : ℕ) : a (n + 2) - a (n + 1) = A022136 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ | 1, _ => simp [a_eq, uv, A022136]
    | k + 2, ih =>
      rw [A022136, ← ih k (by omega), ← ih (k + 1) (by omega), rec3 (k + 1)]
      ring

end A192752

#print axioms A192752.gf
#print axioms A192752.gf_rat
#print axioms A192752.fib_form
#print axioms A192752.first_diff
