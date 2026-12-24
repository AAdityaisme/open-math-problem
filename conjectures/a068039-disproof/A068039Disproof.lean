-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
OEIS A068039: "Number of subsets of {1,2,3,...,n} that sum to 0 mod 18."
The entry's formula line reads "Empirical G.f.: -(12*x^35 + ... - x + 1) /
((2*x-1)*(2*x^3-1)*(2*x^6-1)*(2*x^9-1)*(2*x^18-1)) [Colin Barker, Dec 23 2012]".
We prove that this g.f. agrees with the sequence for n = 0..35 and fails at n = 36:
a(36) = 3817749168 while the g.f.'s x^36 coefficient is 3817749148.
-/
import Mathlib

open Finset Polynomial

namespace A068039

/-- A068039, exactly as OEIS defines it. -/
def a (n : ℕ) : ℕ := ((Icc 1 n).powerset.filter (fun s => (∑ i ∈ s, i) % 18 = 0)).card

/-- Number of subsets of {1..n} with sum ≡ r (mod 18). -/
def cnt (n r : ℕ) : ℕ := ((Icc 1 n).powerset.filter (fun s => (∑ i ∈ s, i) % 18 = r)).card

lemma cnt_succ (n r : ℕ) (hr : r < 18) :
    cnt (n + 1) r = cnt n r + cnt n ((r + 18 - (n + 1) % 18) % 18) := by
  have hI : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have hnot : n + 1 ∉ Icc 1 n := by simp
  unfold cnt
  rw [hI, powerset_insert, filter_union, card_union_of_disjoint]
  · congr 1
    rw [filter_image, card_image_of_injOn]
    · congr 1
      apply filter_congr
      intro s hs
      have hs' : n + 1 ∉ s := fun h => hnot (mem_powerset.1 hs h)
      rw [sum_insert hs']
      omega
    · intro s hs t ht hst
      have hs' : n + 1 ∉ s := fun h => hnot (mem_powerset.1 (mem_filter.1 hs).1 h)
      have ht' : n + 1 ∉ t := fun h => hnot (mem_powerset.1 (mem_filter.1 ht).1 h)
      have e : insert (n + 1) s = insert (n + 1) t := hst
      rw [← erase_insert hs', e, erase_insert ht']
  · rw [disjoint_left]
    intro s hs ht
    obtain ⟨t, -, rfl⟩ := mem_image.1 (mem_filter.1 ht).1
    exact hnot (mem_powerset.1 (mem_filter.1 hs).1 (mem_insert_self _ _))

/-- The residue-count DP: entry r of `dpv n` is `cnt n r`. -/
def step (n : ℕ) (v : List ℕ) : List ℕ :=
  (List.range 18).map fun r => v.getD r 0 + v.getD ((r + 18 - n % 18) % 18) 0

def dpv : ℕ → List ℕ
  | 0 => 1 :: List.replicate 17 0
  | n + 1 => step (n + 1) (dpv n)

lemma dpv_eq (n r : ℕ) (hr : r < 18) : (dpv n).getD r 0 = cnt n r := by
  induction n generalizing r with
  | zero =>
    interval_cases r <;> decide
  | succ n ih =>
    rw [cnt_succ n r hr, dpv, step, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hr]
    simp only [Option.map_some, Option.getD_some]
    rw [ih r hr, ih _ (Nat.mod_lt _ (by norm_num))]

lemma a_eq (n : ℕ) : a n = (dpv n).getD 0 0 := (dpv_eq n 0 (by norm_num)).symm

/-- The entry's numerator, with its leading minus sign. -/
noncomputable def P : ℚ[X] :=
  -(12*X^35 + 2*X^34 - 16*X^33 + 8*X^32 + 16*X^31 - 6*X^30 + 2*X^29 + 12*X^28 + 16*X^27
    - 8*X^26 - 32*X^25 - 18*X^24 + 6*X^23 + 16*X^22 + 6*X^21 + 2*X^20 + 12*X^19 - 12*X^18
    - 6*X^17 - X^16 + 8*X^15 - 4*X^14 - 8*X^13 + 3*X^12 - X^11 - 6*X^10 + 4*X^8 + 6*X^7
    + X^6 + X^5 + X^4 - 3*X^3 - X^2 - X + 1)

/-- The entry's denominator. -/
noncomputable def Q : ℚ[X] :=
  (2*X - 1) * (2*X^3 - 1) * (2*X^6 - 1) * (2*X^9 - 1) * (2*X^18 - 1)

/-- The power series of Barker's empirical g.f. P/Q. -/
noncomputable def G : PowerSeries ℚ := (P : PowerSeries ℚ) * (Q : PowerSeries ℚ)⁻¹

def pL : List ℤ := [-1, 1, 1, 3, -1, -1, -1, -6, -4, 0, 6, 1, -3, 8, 4, -8, 1, 6, 12, -12,
  -2, -6, -16, -6, 18, 32, 8, -16, -12, -2, 6, -16, -8, 16, -2, -12]

def qL : List ℤ := [-1, 2, 0, 2, -4, 0, 2, -4, 0, -2, 4, 0, -4, 8, 0, -4, 8, 0, 10, -20, 0,
  -4, 8, 0, -4, 8, 0, 4, -8, 0, 8, -16, 0, 8, -16, 0, -16, 32]

lemma coeff_of_list (L : List ℤ) (p : ℚ[X])
    (hp : p = ∑ k ∈ range L.length, C ((L.getD k 0 : ℤ) : ℚ) * X ^ k) (j : ℕ) :
    p.coeff j = ((L.getD j 0 : ℤ) : ℚ) := by
  rw [hp, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range, not_lt] at h; simp [List.getElem?_eq_none h]

lemma P_coeff (j : ℕ) : P.coeff j = ((pL.getD j 0 : ℤ) : ℚ) :=
  coeff_of_list pL P (by simp [P, pL, sum_range_succ]; ring) j

lemma Q_coeff (j : ℕ) : Q.coeff j = ((qL.getD j 0 : ℤ) : ℚ) :=
  coeff_of_list qL Q (by simp [Q, qL, sum_range_succ]; ring) j

/-- Coefficient n of (A·Q − P), A = ∑ a(n) xⁿ, as an integer computed from the DP. -/
def D (n : ℕ) : ℤ :=
  (∑ p ∈ antidiagonal n, (((dpv p.1).getD 0 0 : ℕ) : ℤ) * qL.getD p.2 0) - pL.getD n 0

lemma D_vals : (∀ n < 36, D n = 0) ∧ D 36 = -20 := by decide

noncomputable def A : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ)

lemma R_coeff (n : ℕ) :
    PowerSeries.coeff n (A * (Q : PowerSeries ℚ) - (P : PowerSeries ℚ)) = (D n : ℚ) := by
  rw [map_sub, PowerSeries.coeff_mul, Polynomial.coeff_coe, D]
  simp only [A, PowerSeries.coeff_mk, Polynomial.coeff_coe, Q_coeff, P_coeff, a_eq]
  push_cast; rfl

theorem main :
    (∀ n < 36, PowerSeries.coeff n G = a n) ∧
    PowerSeries.coeff 36 G = 3817749148 ∧ a 36 = 3817749168 := by
  have hQ0 : PowerSeries.constantCoeff (Q : PowerSeries ℚ) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, Q_coeff]
    decide
  have hEQ : (A - G) * (Q : PowerSeries ℚ) = A * (Q : PowerSeries ℚ) - (P : PowerSeries ℚ) := by
    rw [sub_mul, G, mul_assoc, PowerSeries.inv_mul_cancel _ hQ0, mul_one]
  have hR : (A * (Q : PowerSeries ℚ) - (P : PowerSeries ℚ)).order = (36 : ℕ) := by
    rw [PowerSeries.order_eq_nat]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [R_coeff, D_vals.2]; norm_num
    · rw [R_coeff, D_vals.1 i hi]; norm_num
  have hQo : (Q : PowerSeries ℚ).order = (0 : ℕ) := by
    rw [PowerSeries.order_eq_nat]
    exact ⟨by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply], fun i hi => absurd hi (by omega)⟩
  have hE : (A - G).order = (36 : ℕ) := by
    have := PowerSeries.order_mul (A - G) (Q : PowerSeries ℚ)
    rw [hEQ, hR, hQo] at this
    simp only [Nat.cast_zero, add_zero] at this
    exact this.symm
  have hE' := PowerSeries.order_eq_nat.1 hE
  have ha36 : a 36 = 3817749168 := by rw [a_eq]; decide
  refine ⟨fun n hn => ?_, ?_, ha36⟩
  · have := hE'.2 n hn
    rw [map_sub, sub_eq_zero] at this
    simpa [A] using this.symm
  · have h36 := congrArg (PowerSeries.coeff 36) hEQ
    rw [R_coeff, D_vals.2, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ, sum_eq_zero (fun i hi => by rw [hE'.2 i (mem_range.1 hi), zero_mul])] at h36
    simp only [Nat.sub_self, Polynomial.coeff_coe, Q_coeff, zero_add] at h36
    rw [map_sub] at h36
    simp only [A, PowerSeries.coeff_mk, ha36] at h36
    norm_num [qL] at h36
    linarith

/-- Barker's empirical g.f. is not the g.f. of A068039. -/
theorem gf_false : G ≠ PowerSeries.mk fun n => (a n : ℚ) := by
  intro h
  have := congrArg (PowerSeries.coeff 36) h
  rw [main.2.1, PowerSeries.coeff_mk, main.2.2] at this
  norm_num at this

end A068039

#print axioms A068039.main
#print axioms A068039.gf_false
