-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
OEIS A248148 (Kimberling, 2014): least `k` with `r - ∑_{h=1..k} 1/C(2h,h) < 1/3^n`,
`r = 1/3 + 2π/√243`. Conjecture on the entry: `a (n+1) - a n ∈ {0, 1}` for `n ≥ 1`. Proved here.
The entry's title prints `h = 0..k`; its program, example and data use `h = 1..k`, and only that
sum converges to the printed `r` (`sum_eq_r`).
-/

open Real Filter Topology intervalIntegral

namespace CentralBinomRate

/-- The constant printed on the entry. -/
noncomputable def r : ℝ := 1 / 3 + 2 * π / √243

/-- `1 / C(2h, h)`. -/
noncomputable def c (h : ℕ) : ℝ := 1 / ((Nat.choose (2 * h) h : ℕ) : ℝ)

/-- OEIS A248148: least `k` such that `r - ∑_{h=1..k} 1/C(2h,h) < 1/3^n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | r - ∑ h ∈ Finset.Icc 1 k, c h < 1 / 3 ^ n}

theorem c_pos (h : ℕ) : 0 < c h := by
  have := Nat.centralBinom_pos h
  rw [Nat.centralBinom_eq_two_mul_choose] at this
  unfold c
  positivity

theorem c_succ (h : ℕ) : (4 * (h : ℝ) + 2) * c (h + 1) = (h + 1) * c h := by
  have e := Nat.succ_mul_centralBinom_succ h
  have p1 := Nat.centralBinom_pos h
  have p2 := Nat.centralBinom_pos (h + 1)
  simp only [Nat.centralBinom_eq_two_mul_choose] at e p1 p2
  unfold c
  have e' : ((h : ℝ) + 1) * (Nat.choose (2 * (h + 1)) (h + 1) : ℕ)
      = 2 * (2 * h + 1) * (Nat.choose (2 * h) h : ℕ) := by exact_mod_cast e
  have p1' : (0 : ℝ) < (Nat.choose (2 * h) h : ℕ) := by exact_mod_cast p1
  have p2' : (0 : ℝ) < (Nat.choose (2 * (h + 1)) (h + 1) : ℕ) := by exact_mod_cast p2
  rw [mul_one_div, mul_one_div, div_eq_div_iff p2'.ne' p1'.ne']
  linarith

/-- `J h = ∫₀¹ (x (1 - x))^h dx`. -/
noncomputable def J (h : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ h

theorem J_succ (h : ℕ) : (4 * (h : ℝ) + 6) * J (h + 1) = (h + 1) * J h := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => (2 * x - 1) * (x * (1 - x)) ^ (h + 1))
      ((4 * (h : ℝ) + 6) * (x * (1 - x)) ^ (h + 1) - (h + 1) * (x * (1 - x)) ^ h) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).sub_const 1
    have h2 : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * x) x := by
      have := (hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub 1)
      convert this using 1
      ring
    convert h1.mul (h2.pow (h + 1)) using 1
    push_cast
    simp only [Pi.pow_apply]
    ring
  have hi := integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_const_mul, integral_const_mul] at hi
  simp at hi
  unfold J
  linarith

theorem c_eq (h : ℕ) : c h = (2 * h + 1) * J h := by
  induction h with
  | zero => simp [c, J]
  | succ h ih =>
    have h1 := c_succ h
    have h2 := J_succ h
    have hp : (0 : ℝ) < 4 * h + 2 := by positivity
    apply mul_left_cancel₀ hp.ne'
    rw [h1, ih]
    push_cast
    linear_combination (-(2 * (h : ℝ) + 1)) * h2

theorem integral_closed :
    ∫ x in (0 : ℝ)..1, (1 + x * (1 - x)) / (1 - x * (1 - x)) ^ 2 = 1 + r := by
  have hq : ∀ x : ℝ, 0 < 1 - x * (1 - x) := fun x => by nlinarith [sq_nonneg (2 * x - 1)]
  have h3 : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun x : ℝ => 2 / 3 * ((2 * x - 1) / (1 - x * (1 - x)))
        + 1 / 3 * (2 / √3 * arctan ((2 * x - 1) / √3)))
      ((1 + x * (1 - x)) / (1 - x * (1 - x)) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).sub_const 1
    have h2 : HasDerivAt (fun x : ℝ => 1 - x * (1 - x)) (2 * x - 1) x := by
      have := ((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub 1)).const_sub 1
      convert this using 1
      ring
    have h4 := ((h1.div h2 (hq x).ne').const_mul (2 / 3)).add
      ((((h1.div_const √3).arctan).const_mul (2 / √3)).const_mul (1 / 3))
    convert h4 using 1
    have e : 1 + ((2 * x - 1) / √3) ^ 2 = 4 / 3 * (1 - x * (1 - x)) := by
      rw [div_pow, h33]; ring
    rw [e]
    have := (hq x).ne'
    have e2 : 2 / √3 * (1 / (4 / 3 * (1 - x * (1 - x))) * (2 / √3)) = 1 / (1 - x * (1 - x)) := by
      have : 2 / √3 * (1 / (4 / 3 * (1 - x * (1 - x))) * (2 / √3))
          = 3 / (√3 ^ 2 * (1 - x * (1 - x))) := by field_simp; ring
      rw [this, h33]; field_simp
    rw [e2]
    field_simp
    ring
  have hc : Continuous fun x : ℝ => (1 + x * (1 - x)) / (1 - x * (1 - x)) ^ 2 :=
    Continuous.div (by fun_prop) (by fun_prop) fun x => (pow_pos (hq x) 2).ne'
  rw [integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have ha : arctan (1 / √3) = π / 6 :=
    arctan_eq_of_tan_eq tan_pi_div_six ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have h243 : √243 = 9 * √3 := by
    rw [show (243 : ℝ) = 9 ^ 2 * 3 by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have e1 : ((2 * (1 : ℝ) - 1) / √3) = 1 / √3 := by norm_num
  have e0 : ((2 * (0 : ℝ) - 1) / √3) = -(1 / √3) := by ring
  simp only [e1, e0, arctan_neg, ha]
  unfold r
  rw [h243]
  field_simp
  ring

theorem hasSum_c : HasSum c (1 + r) := by
  have hgeo : ∀ u : ℝ, |u| < 1 → HasSum (fun h : ℕ => (2 * (h : ℝ) + 1) * u ^ h)
      ((1 + u) / (1 - u) ^ 2) := by
    intro u hu
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := u) (by simpa using hu)
    have h2 := hasSum_geometric_of_abs_lt_one hu
    have hne : 1 - u ≠ 0 := by linarith [(abs_lt.mp hu).2]
    convert (h1.mul_left 2).add h2 using 1
    · ext h; ring
    · field_simp; ring
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1, 0 ≤ x * (1 - x) ∧ x * (1 - x) ≤ 1 / 4 := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact ⟨mul_nonneg hx.1 (by linarith [hx.2]), by nlinarith [sq_nonneg (2 * x - 1)]⟩
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (h : ℕ) (x : ℝ) => (2 * (h : ℝ) + 1) * (x * (1 - x)) ^ h)
    (f := fun x : ℝ => (1 + x * (1 - x)) / (1 - x * (1 - x)) ^ 2)
    (a := 0) (b := 1) (μ := MeasureTheory.volume)
    (fun (h : ℕ) (_ : ℝ) => (2 * (h : ℝ) + 1) * (1 / 4) ^ h)
    (fun h => (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun h => Eventually.of_forall fun x hx => by
      have := hu x (Set.uIoc_subset_uIcc hx)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg this.1 _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this.1 this.2 _) (by positivity))
    (Eventually.of_forall fun x _ => (hgeo (1 / 4) (by rw [abs_of_pos] <;> norm_num)).summable)
    intervalIntegrable_const
    (Eventually.of_forall fun x hx => by
      have := hu x (Set.uIoc_subset_uIcc hx)
      exact hgeo _ (by rw [abs_of_nonneg this.1]; linarith))
  rw [integral_closed] at hs
  convert hs using 1
  ext h
  rw [c_eq, J, integral_const_mul]

/-- The printed constant is the infinite sum from `h = 1` (not `h = 0`). -/
theorem sum_eq_r : HasSum (fun h => c (h + 1)) r := by
  have := (hasSum_nat_add_iff' (f := c) 1).2 hasSum_c
  simpa [c] using this

/-- Remainder `r - ∑_{h=1..k} 1/C(2h,h)`. -/
noncomputable def w (k : ℕ) : ℝ := r - ∑ h ∈ Finset.Icc 1 k, c h

theorem w_succ (k : ℕ) : w (k + 1) = w k - c (k + 1) := by
  unfold w
  rw [Finset.sum_Icc_succ_top (by omega)]
  ring

theorem w_tendsto : Tendsto w atTop (𝓝 0) := by
  have h2 := sum_eq_r.tendsto_sum_nat
  have h3 : ∀ k : ℕ, ∑ i ∈ Finset.range k, c (i + 1) = ∑ h ∈ Finset.Icc 1 k, c h := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
  simp only [h3] at h2
  have h4 := (tendsto_const_nhds (x := r)).sub h2
  rw [sub_self] at h4
  exact h4

theorem three_mul_c_lt (k : ℕ) : 3 * c (k + 3) < c (k + 2) := by
  have h := c_succ (k + 2)
  have := c_pos (k + 3)
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  push_cast at h
  have h' : (4 * (k : ℝ) + 10) * c (k + 3) = (k + 3) * c (k + 2) := by linear_combination h
  by_contra hc
  nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc) (by positivity : (0 : ℝ) ≤ k + 3)]

theorem two_mul_w_lt (k : ℕ) : 2 * w (k + 2) < c (k + 2) := by
  have hanti : StrictAnti fun k : ℕ => c (k + 2) - 2 * w (k + 2) :=
    strictAnti_nat_of_succ_lt fun k => by
      have h1 := w_succ (k + 2)
      have h2 := three_mul_c_lt k
      change c (k + 3) - 2 * w (k + 3) < _
      change w (k + 3) = _ - c (k + 3) at h1
      linarith
  have hc0 : Tendsto (fun k => c (k + 2)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 2).2 hasSum_c.summable.tendsto_atTop_zero
  have hlim : Tendsto (fun k : ℕ => c (k + 2) - 2 * w (k + 2)) atTop (𝓝 0) := by
    simpa using hc0.sub (((tendsto_add_atTop_iff_nat 2).2 w_tendsto).const_mul 2)
  have h1 := hanti.antitone.le_of_tendsto hlim (k + 1)
  have h2 := hanti (Nat.lt_succ_self k)
  simp only at h1 h2
  linarith

/-- The remainder shrinks by a factor of more than 3 at each step from `k = 1` on. -/
theorem w_succ_lt {k : ℕ} (hk : 1 ≤ k) : w (k + 1) < w k / 3 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 := two_mul_w_lt j
  have h2 := w_succ (j + 1)
  change w (j + 2) = _ - c (j + 2) at h2
  change w (j + 2) < _
  linarith

theorem nonempty (n : ℕ) : {k : ℕ | w k < 1 / 3 ^ n}.Nonempty :=
  (w_tendsto.eventually_lt_const (by positivity : (0 : ℝ) < 1 / 3 ^ n)).exists

theorem a_mem (n : ℕ) : w (a n) < 1 / 3 ^ n := Nat.sInf_mem (nonempty n)

theorem a_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  by_contra hc
  have h0 : a n = 0 := by omega
  have h1 := a_mem n
  rw [h0] at h1
  have h2 : (1 : ℝ) / 3 ^ n ≤ 1 / 3 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (3 : ℝ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h3 : w 0 = 1 / 3 + 2 * π / √243 := by simp [w, r]
  have h4 : 0 < 2 * π / √243 := by positivity
  linarith

/-- Kimberling's conjecture on A248148. -/
theorem kimberling_A248148 (n : ℕ) (hn : 1 ≤ n) :
    (a (n + 1) : ℤ) - a n ∈ ({0, 1} : Set ℤ) := by
  have h3 : (1 : ℝ) / 3 ^ (n + 1) = 1 / 3 ^ n / 3 := by rw [pow_succ]; field_simp
  have lo : a n ≤ a (n + 1) := by
    refine Nat.sInf_le (show w (a (n + 1)) < 1 / 3 ^ n from ?_)
    have h1 := a_mem (n + 1)
    have : (0 : ℝ) < 1 / 3 ^ n := by positivity
    linarith
  have hi : a (n + 1) ≤ a n + 1 := by
    refine Nat.sInf_le (show w (a n + 1) < 1 / 3 ^ (n + 1) from ?_)
    have h1 := a_mem n
    have h2 := w_succ_lt (a_pos hn)
    linarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

end CentralBinomRate

#print axioms CentralBinomRate.kimberling_A248148
#print axioms CentralBinomRate.sum_eq_r
