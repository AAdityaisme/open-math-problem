-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# OEIS A192744: Mathar's 2014 and 2015 conjectured recurrences

The entry: "Constant term of the reduction by x^2->x+1 of the polynomial p(n,x)",
where p(0,x) = 1 and p(n,x) = x*p(n-1,x) + n! for n > 0.

Reducing by x^2 -> x+1 (replace x^2 by x+1 until the degree is below 2) gives the
remainder of p(n,x) on division by the monic x^2 - x - 1, written `p n %ₘ q` below.

Mathar's conjectures:
* May 04 2014: a(n) +(-n-2)*a(n-1) +2*(n-1)*a(n-2) +3*a(n-3) +(-n+2)*a(n-4) = 0 (`mathar2014`, n ≥ 4).
* Dec 16 2015: (-n+2)*a(n) +(n^2-n-1)*a(n-1) +(-n^2+3*n-3)*a(n-2) -(n-1)^2*a(n-3) = 0
  (`mathar2015`, n ≥ 3).
Both are stated with `n` shifted so every index is a natural number.
-/

namespace A192744

open Polynomial

/-- p(n,x) from the entry's Comments. -/
noncomputable def p : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => X * p n + C ((n + 1).factorial : ℤ)

/-- The reducing polynomial: x^2 -> x+1 means working modulo x^2 - x - 1. -/
noncomputable def q : ℤ[X] := X ^ 2 - X - 1

/-- A192744(n): constant term of the reduction of p(n,x). -/
noncomputable def a (n : ℕ) : ℤ := (p n %ₘ q).coeff 0

lemma q_monic : q.Monic := by unfold q; monicity!

lemma q_degree : q.degree = 2 := by unfold q; compute_degree!

/-- Coefficients of the reduction, `R(p(n)) = u n * x + v n`. -/
def uv : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((uv n).1 + (uv n).2, (uv n).1 + (n + 1).factorial)

lemma p_decomp (n : ℕ) :
    ∃ s, C (uv n).1 * X + C (uv n).2 + q * s = p n := by
  induction n with
  | zero => exact ⟨0, by simp [uv, p]⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨X * s + C (uv n).1, ?_⟩
    simp only [p, uv, ← hs, q, C_add]
    ring

lemma reduce (n : ℕ) : p n %ₘ q = C (uv n).1 * X + C (uv n).2 := by
  obtain ⟨s, hs⟩ := p_decomp n
  exact (div_modByMonic_unique s _ q_monic ⟨hs, q_degree ▸ degree_linear_lt⟩).2

lemma a_eq (n : ℕ) : a n = (uv n).2 := by simp [a, reduce]

/-- The entry's data, offset 0. -/
example : (List.range 22).map a =
    [1,1,3,8,29,133,762,5215,41257,369032,3676209,40333241,483094250,6271446691,
     87705811341,1314473334832,21017294666173,357096406209005,6424799978507178,
     122024623087820183,2439706330834135361,51219771117454755544] := by
  rw [show a = fun n => (uv n).2 from funext a_eq]; decide

/-- a(n+2) - a(n+1) - a(n) = (n+1)*(n+1)!. -/
lemma fib_defect (n : ℕ) : a (n + 2) - a (n + 1) - a n = ((n + 1) * (n + 1).factorial : ℕ) := by
  simp only [a_eq, uv, Nat.factorial_succ]
  push_cast
  ring

/-- Mathar, Dec 16 2015, at index n + 3. -/
theorem mathar2015 (n : ℕ) :
    (-(n + 3 : ℤ) + 2) * a (n + 3) + ((n + 3 : ℤ) ^ 2 - (n + 3) - 1) * a (n + 2)
      + (-(n + 3 : ℤ) ^ 2 + 3 * (n + 3) - 3) * a (n + 1) - ((n + 3 : ℤ) - 1) ^ 2 * a n = 0 := by
  have h1 := fib_defect (n + 1)
  have h0 := fib_defect n
  simp only [Nat.factorial_succ] at h1 h0
  push_cast at h1 h0
  linear_combination (-(n + 1 : ℤ)) * h1 + ((n : ℤ) + 2) ^ 2 * h0

/-- Mathar, May 04 2014, at index n + 4. -/
theorem mathar2014 (n : ℕ) :
    a (n + 4) + (-(n + 4 : ℤ) - 2) * a (n + 3) + 2 * ((n + 4 : ℤ) - 1) * a (n + 2)
      + 3 * a (n + 1) + (-(n + 4 : ℤ) + 2) * a n = 0 := by
  have h2 := fib_defect (n + 2)
  have h1 := fib_defect (n + 1)
  have h0 := fib_defect n
  simp only [Nat.factorial_succ] at h2 h1 h0
  push_cast at h2 h1 h0
  linear_combination h2 - ((n : ℤ) + 5) * h1 + ((n : ℤ) + 2) * h0

end A192744

#print axioms A192744.mathar2014
#print axioms A192744.mathar2015
