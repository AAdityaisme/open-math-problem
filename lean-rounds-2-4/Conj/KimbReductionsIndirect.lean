-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
Kimberling's reductions by x^2 -> x + 1 of three polynomial families: four OEIS g.f. conjectures (Colin Barker, 2012).

A192313, A192337: constant term / coefficient of x of the reduction of the n-th A157751 polynomial,
  F(0,x) = 1, F(n,x) = (x+1) F(n-1,x) + F(n-1,-x).
A192345: coefficient of x of the reduction of P(n,x) = ((x+d)^n + (x-d)^n)/2, d = sqrt(x+4) (the entry's name says
  "A161516", a typo: its Mathematica program builds this P, the A162516 polynomials).
A192374: coefficient of x of the reduction of Q(n,x) = ((x+d)^n - (x-d)^n)/(2d), d = sqrt(x+4) (A162517).

Reduction by x^2 -> x + c is the remainder modulo the monic x^2 - x - c (A192232, Comments). Each family obeys a
two-term recurrence with polynomial coefficients (`F_add_two`, and the defining recurrences of P and Q, which
`P_binet`/`Q_binet` tie to the Binet forms in every commutative ring with d^2 = x + 4), so the pair (constant
term, coefficient of x) evolves linearly in Z[r]/(r^2 - r - 1); each `gf` checks the claimed denominator
coefficientwise. The general part (`red`, `mulc`, `pw`, `Rep`, `Rep.coeff`, ...) is copied verbatim from
Conj/KimbReductionsExplicit.lean (namespace renamed so both files can be imported together).
-/
import Mathlib

namespace KimbRedInd
open Polynomial

/-- The reduction of `f` by x^2 -> x + c: the remainder modulo the monic x^2 - x - c. -/
noncomputable def red (c : ℤ) (f : ℤ[X]) : ℤ[X] := f %ₘ (X ^ 2 - X - C c)

/-- Multiplication in ℤ[r]/(r^2 - r - c), the element u.1 + u.2 r stored as the pair u. -/
def mulc (c : ℤ) (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 + c * u.2 * v.2, u.1 * v.2 + u.2 * v.1 + u.2 * v.2)

/-- Powers in ℤ[r]/(r^2 - r - c). -/
def pw (c : ℤ) (v : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => mulc c (pw c v n) v

/-- `f` ≡ u.1 + u.2 x modulo x^2 - x - c. -/
def Rep (c : ℤ) (f : ℤ[X]) (u : ℤ × ℤ) : Prop :=
  ∃ s, f = (X ^ 2 - X - C c) * s + (C u.1 + C u.2 * X)

/-- The general lemma: the reduction of `f` is its representative of degree < 2. -/
theorem Rep.coeff {c : ℤ} {f : ℤ[X]} {u : ℤ × ℤ} (h : Rep c f u) :
    (red c f).coeff 0 = u.1 ∧ (red c f).coeff 1 = u.2 := by
  obtain ⟨s, rfl⟩ := h
  have m : (X ^ 2 - X - C c : ℤ[X]).Monic := by monicity!
  rw [KimbRedInd.red, add_modByMonic, self_mul_modByMonic m, zero_add, (modByMonic_eq_self_iff m).2
    ((show degree (C u.1 + C u.2 * X) ≤ 1 by compute_degree).trans_lt (by
      rw [show (X ^ 2 - X - C c : ℤ[X]).degree = 2 by compute_degree!]; norm_num))]
  simp [-eq_intCast, coeff_C]

theorem Rep.add {c : ℤ} {f g : ℤ[X]} {u v : ℤ × ℤ} (hf : Rep c f u) (hg : Rep c g v) :
    Rep c (f + g) (u + v) := by
  obtain ⟨s, rfl⟩ := hf; obtain ⟨t, rfl⟩ := hg
  exact ⟨s + t, by simp only [Prod.fst_add, Prod.snd_add, C_add]; ring⟩

theorem Rep.sub {c : ℤ} {f g : ℤ[X]} {u v : ℤ × ℤ} (hf : Rep c f u) (hg : Rep c g v) :
    Rep c (f - g) (u - v) := by
  obtain ⟨s, rfl⟩ := hf; obtain ⟨t, rfl⟩ := hg
  exact ⟨s - t, by simp only [Prod.fst_sub, Prod.snd_sub, C_sub]; ring⟩

theorem Rep.mul {c : ℤ} {f g : ℤ[X]} {u v : ℤ × ℤ} (hf : Rep c f u) (hg : Rep c g v) :
    Rep c (f * g) (mulc c u v) := by
  obtain ⟨s, rfl⟩ := hf; obtain ⟨t, rfl⟩ := hg
  refine ⟨(X ^ 2 - X - C c) * s * t + s * (C v.1 + C v.2 * X) + (C u.1 + C u.2 * X) * t
    + C (u.2 * v.2), ?_⟩
  simp only [mulc, C_add, C_mul]; ring

theorem Rep.C (c k : ℤ) : Rep c (Polynomial.C k) (k, 0) := ⟨0, by simp⟩

theorem Rep.X (c : ℤ) : Rep c Polynomial.X (0, 1) := ⟨0, by simp⟩

theorem Rep.pow {c : ℤ} {f : ℤ[X]} {v : ℤ × ℤ} (h : Rep c f v) (n : ℕ) :
    Rep c (f ^ n) (pw c v n) := by
  induction n with
  | zero => simpa [pw] using Rep.C c 1
  | succ n ih => rw [pow_succ]; exact ih.mul h

end KimbRedInd


/-! ## The A157751 polynomials -/

namespace KimbRedInd.A157751
open Polynomial KimbRedInd

/-- A157751 row polynomials, as defined there: F(0,x) = 1, F(n,x) = (x+1) F(n-1,x) + F(n-1,-x). -/
noncomputable def F : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => (X + 1) * F n + (F n).comp (-X)

theorem comp_neg_comp_neg (f : ℤ[X]) : (f.comp (-X)).comp (-X) = f := by
  rw [comp_assoc]; simp

/-- Eliminating F(n,-x): F(n+2) = 2 F(n+1) + x^2 F(n). -/
theorem F_add_two (n : ℕ) : F (n + 2) = 2 * F (n + 1) + X ^ 2 * F n := by
  have e1 : F (n + 1) = (X + 1) * F n + (F n).comp (-X) := rfl
  have e2 : F (n + 2) = (X + 1) * F (n + 1) + (-X + 1) * (F n).comp (-X) + F n := by
    rw [show F (n + 2) = (X + 1) * F (n + 1) + (F (n + 1)).comp (-X) from rfl, e1]
    simp only [add_comp, mul_comp, X_comp, one_comp, comp_neg_comp_neg]
    ring
  linear_combination e2 + (X - 1) * e1

def w (c : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (2, 1)
  | n + 2 => mulc c (2, 0) (w c (n + 1)) + mulc c (pw c (0, 1) 2) (w c n)

theorem rep (c : ℤ) (n : ℕ) : Rep c (F n) (w c n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n with
  | 0 => simpa [F, w] using Rep.C c 1
  | 1 => exact ⟨0, by simp [F, w]; ring⟩
  | n + 2 =>
    have h2 : Rep c (2 : ℤ[X]) (2, 0) := by simpa using Rep.C c 2
    rw [F_add_two]
    exact (h2.mul (ih (n + 1) (by omega))).add (((Rep.X c).pow 2).mul (ih n (by omega)))

end KimbRedInd.A157751


/-! ## A192313: "Constant term of the reduction of n-th polynomial at A157751 by x^2->x+1." (offset 1) -/

namespace KimbRedInd.A192313
open Polynomial KimbRedInd KimbRedInd.A157751

/-- A192313(n), offset 1: the constant term of the reduction of F(n-1,x) by x^2 -> x + 1 (the Mathematica
program tabulates F(0), F(1), ... and reads Part[t, n] = F(n-1)). -/
noncomputable def a (n : ℕ) : ℤ := (red 1 (F (n - 1))).coeff 0

theorem a_eq (n : ℕ) : a (n + 1) = (w 1 n).1 := (rep 1 n).coeff.1

/-- The conjecture as written in A192313: "Empirical G.f.: x*(x+1)*(x^2-3*x+1)/(x^4+6*x^3+x^2-4*x+1)"
(g.f. of Σ_{n≥1} a(n) x^n). -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) =
    (PowerSeries.X * (PowerSeries.X + 1) * (PowerSeries.X ^ 2 - 3 * PowerSeries.X + 1)) *
      ((PowerSeries.X ^ 4 + 6 * PowerSeries.X ^ 3 + PowerSeries.X ^ 2 - 4 * PowerSeries.X + 1))⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  ext (_ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, sub_mul, add_mul, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_X, PowerSeries.coeff_mul_C, ← map_ofNat (PowerSeries.C : ℚ →+* _), a_eq, w, pw, mulc] <;> ring

/-- The definition reproduces the published data (all 20 terms). -/
theorem data : (List.range 20).map (fun n => a (n + 1)) =
    [1,2,5,13,34,91,247,680,1893,5319,15056,42867,122605,351898,1012729,2920521,8435362,24392655,70599403,204472264] := by
  rw [show (fun n => a (n + 1)) = fun n => (w 1 n).1 from funext fun n => a_eq _]
  decide +kernel

end KimbRedInd.A192313


/-! ## A192337: "Coefficient of x in the reduction of n-th polynomial at A157751 by x^2->x+1." (offset 1) -/

namespace KimbRedInd.A192337
open Polynomial KimbRedInd KimbRedInd.A157751

/-- A192337(n), offset 1: the coefficient of x in the reduction of F(n-1,x) by x^2 -> x + 1. -/
noncomputable def a (n : ℕ) : ℤ := (red 1 (F (n - 1))).coeff 1

theorem a_eq (n : ℕ) : a (n + 1) = (w 1 n).2 := (rep 1 n).coeff.2

/-- The conjecture as written in A192337: "Empirical G.f.: -x^2*(x^2+x-1)/(x^4+6*x^3+x^2-4*x+1)"
(g.f. of Σ_{n≥1} a(n) x^n). -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) =
    (-PowerSeries.X ^ 2 * (PowerSeries.X ^ 2 + PowerSeries.X - 1)) *
      ((PowerSeries.X ^ 4 + 6 * PowerSeries.X ^ 3 + PowerSeries.X ^ 2 - 4 * PowerSeries.X + 1))⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  ext (_ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, sub_mul, add_mul, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_X, PowerSeries.coeff_mul_C, ← map_ofNat (PowerSeries.C : ℚ →+* _), a_eq, w, pw, mulc] <;> ring

/-- The definition reproduces the published data (all 20 terms). -/
theorem data : (List.range 20).map (fun n => a (n + 1)) =
    [0,1,3,10,31,95,286,853,2525,7436,21815,63821,186328,543165,1581591,4601410,13378731,38880803,112954430,328063121] := by
  rw [show (fun n => a (n + 1)) = fun n => (w 1 n).2 from funext fun n => a_eq _]
  decide +kernel

end KimbRedInd.A192337


/-! ## A192345: "Constant term of the reduction of n-th polynomial at A161516 by x^2->x+1." (offset 1)

The name is wrong twice over: A161516 is not a polynomial sequence, and the terms are coefficients of x. The entry's
Example and Mathematica (shared with A192344) use p(n,x) = ((x+d)^n + (x-d)^n)/2, d = sqrt(x+4) (A162516), and read
A192345 as Coefficient[Part[t, n], x, 1] with Part[t, n] = p(n-1). We formalize that. -/

namespace KimbRedInd.A192345
open Polynomial KimbRedInd

/-- P(n,x) = ((x+d)^n + (x-d)^n)/2 with d^2 = x + 4, built by its recurrence (A162516); see `P_binet`. -/
noncomputable def P : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => 2 * X * P (n + 1) - (X ^ 2 - X - 4) * P n

/-- The Binet form: in every commutative ring, if d^2 = x + 4 then 2 P(n, x) = (x+d)^n + (x-d)^n. -/
theorem P_binet {R : Type*} [CommRing R] (x d : R) (hd : d ^ 2 = x + 4) (n : ℕ) :
    2 * aeval x (P n) = (x + d) ^ n + (x - d) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n with
  | 0 => simp [P]; norm_num
  | 1 => simp [P]; ring
  | n + 2 =>
    have h1 := ih (n + 1) (by omega)
    have h0 := ih n (by omega)
    simp only [P, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    linear_combination (2 * x) * h1 - (x ^ 2 - x - 4) * h0 - ((x + d) ^ n + (x - d) ^ n) * hd

def w : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | n + 2 => mulc 1 (2, 0) (mulc 1 (0, 1) (w (n + 1))) - mulc 1 (pw 1 (0, 1) 2 - (0, 1) - (4, 0)) (w n)

theorem rep (n : ℕ) : Rep 1 (P n) (w n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n with
  | 0 => simpa [P, w] using Rep.C 1 1
  | 1 => simpa [P, w] using Rep.X 1
  | n + 2 =>
    have h2 : Rep 1 (2 : ℤ[X]) (2, 0) := by simpa using Rep.C 1 2
    have h4 : Rep 1 (4 : ℤ[X]) (4, 0) := by simpa using Rep.C 1 4
    rw [P, mul_assoc]
    exact (h2.mul ((Rep.X 1).mul (ih (n + 1) (by omega)))).sub
      (((((Rep.X 1).pow 2).sub (Rep.X 1)).sub h4).mul (ih n (by omega)))

/-- A192345(n), offset 1: the coefficient of x in the reduction of P(n-1,x) by x^2 -> x + 1. -/
noncomputable def a (n : ℕ) : ℤ := (red 1 (P (n - 1))).coeff 1

theorem a_eq (n : ℕ) : a (n + 1) = (w n).2 := (rep n).coeff.2

/-- The conjecture as written in A192345: "Empirical G.f.: x^2*(3*x^2+1)/(9*x^4+6*x^3-10*x^2-2*x+1)"
(g.f. of Σ_{n≥1} a(n) x^n). -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) =
    (PowerSeries.X ^ 2 * (3 * PowerSeries.X ^ 2 + 1)) *
      ((9 * PowerSeries.X ^ 4 + 6 * PowerSeries.X ^ 3 - 10 * PowerSeries.X ^ 2 - 2 * PowerSeries.X + 1))⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  ext (_ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, sub_mul, add_mul, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_X, PowerSeries.coeff_mul_C, ← map_ofNat (PowerSeries.C : ℚ →+* _), a_eq, w, pw, mulc] <;> ring

/-- The definition reproduces the published data (all 26 terms). -/
theorem data : (List.range 26).map (fun n => a (n + 1)) =
    [0,1,2,17,48,245,850,3709,14016,57817,225890,912473,3610800,14470637,57541426,229912165,915917568,3655472497,14572774850,58135559777,231822774960,924665246117,3687589909522,14707675592461,58656853828800,233942936910025] := by
  rw [show (fun n => a (n + 1)) = fun n => (w n).2 from funext fun n => a_eq _]
  decide +kernel

end KimbRedInd.A192345


/-! ## A192374: "Coefficient of x in the reduction of the polynomial p(n,x) defined at A162517 and below in Comments."
(offset 1; Comments: p(n,x) = ((x+d)^n-(x-d)^n)/(2d), d = sqrt(x+4); the Mathematica reads Part[t, n] = p(n)). -/

namespace KimbRedInd.A192374
open Polynomial KimbRedInd

/-- Q(n,x) = ((x+d)^n - (x-d)^n)/(2d) with d^2 = x + 4, built by its recurrence (A162517); see `Q_binet`. -/
noncomputable def Q : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * X * Q (n + 1) - (X ^ 2 - X - 4) * Q n

/-- The Binet form: in every commutative ring, if d^2 = x + 4 then 2 d Q(n, x) = (x+d)^n - (x-d)^n. -/
theorem Q_binet {R : Type*} [CommRing R] (x d : R) (hd : d ^ 2 = x + 4) (n : ℕ) :
    2 * d * aeval x (Q n) = (x + d) ^ n - (x - d) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n with
  | 0 => simp [Q]
  | 1 => simp [Q]; ring
  | n + 2 =>
    have h1 := ih (n + 1) (by omega)
    have h0 := ih n (by omega)
    simp only [Q, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    linear_combination (2 * x) * h1 - (x ^ 2 - x - 4) * h0 - ((x + d) ^ n - (x - d) ^ n) * hd

def w : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | n + 2 => mulc 1 (2, 0) (mulc 1 (0, 1) (w (n + 1))) - mulc 1 (pw 1 (0, 1) 2 - (0, 1) - (4, 0)) (w n)

theorem rep (n : ℕ) : Rep 1 (Q n) (w n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n with
  | 0 => simpa [Q, w] using Rep.C 1 0
  | 1 => simpa [Q, w] using Rep.C 1 1
  | n + 2 =>
    have h2 : Rep 1 (2 : ℤ[X]) (2, 0) := by simpa using Rep.C 1 2
    have h4 : Rep 1 (4 : ℤ[X]) (4, 0) := by simpa using Rep.C 1 4
    rw [Q, mul_assoc]
    exact (h2.mul ((Rep.X 1).mul (ih (n + 1) (by omega)))).sub
      (((((Rep.X 1).pow 2).sub (Rep.X 1)).sub h4).mul (ih n (by omega)))

/-- A192374(n), offset 1: the coefficient of x in the reduction of Q(n,x) by x^2 -> x + 1. -/
noncomputable def a (n : ℕ) : ℤ := (red 1 (Q n)).coeff 1

theorem a_eq (n : ℕ) : a n = (w n).2 := (rep n).coeff.2

/-- The conjecture as written in A192374: "Empirical G.f.: 2*x^2/(9*x^4+6*x^3-10*x^2-2*x+1)"
(g.f. of Σ_{n≥1} a(n) x^n). -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) =
    (2 * PowerSeries.X ^ 2) *
      ((9 * PowerSeries.X ^ 4 + 6 * PowerSeries.X ^ 3 - 10 * PowerSeries.X ^ 2 - 2 * PowerSeries.X + 1))⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  ext (_ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, sub_mul, add_mul, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_X, PowerSeries.coeff_mul_C, ← map_ofNat (PowerSeries.C : ℚ →+* _), a_eq, w, pw, mulc] <;> ring

/-- The definition reproduces the published data (all 25 terms). -/
theorem data : (List.range 25).map (fun n => a (n + 1)) =
    [0,2,4,28,84,406,1448,6200,23688,97034,380716,1533844,6079452,24339742,96844496,386805104,1541301648,6150529682,24521644756,97819530508,390080615652,1555871900710,6204937972088,24747735482792,98698893741336] := by
  rw [show (fun n => a (n + 1)) = fun n => (w (n + 1)).2 from funext fun n => a_eq _]
  decide +kernel

end KimbRedInd.A192374

#print axioms KimbRedInd.A192313.gf
#print axioms KimbRedInd.A192313.data
#print axioms KimbRedInd.A192337.gf
#print axioms KimbRedInd.A192337.data
#print axioms KimbRedInd.A192345.gf
#print axioms KimbRedInd.A192345.data
#print axioms KimbRedInd.A192345.P_binet
#print axioms KimbRedInd.A192374.gf
#print axioms KimbRedInd.A192374.data
#print axioms KimbRedInd.A192374.Q_binet
