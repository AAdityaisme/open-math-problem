-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
Peter Bala's 2014 congruences for OEIS A193281 and A246689.

A193281: e.g.f. 1/(1 - x^2)^(1 + 1/x).
  "It appears that a(n) = 1 (mod n*(n-1)) for n even, while a(n) = 1 (mod n*(n-1)/2) for n odd."
A246689: e.g.f. 1/(1 - x^3)^(1 + 1/x + 1/x^2).
  "It appears that a(n) == 1 (mod n*(n-1))."

`IsEgf a f` says that `a` is the coefficient sequence of the e.g.f. `f`, as a convergent expansion of the
real function `f` near 0. The main theorems quantify over every such `a`; existence is proved too.
-/
import Mathlib

open Finset Polynomial Nat Filter Topology

namespace BalaEgfCongruence

/-- `a` is the sequence with exponential generating function `f`:
`f x = ∑ a(n) x^n / n!` for all small `x ≠ 0` (the OEIS formulas contain `1/x`). -/
def IsEgf (a : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ ε > 0, ∀ x : ℝ, x ≠ 0 → |x| < ε → HasSum (fun n => a n * x ^ n / n !) (f x)

/-- `∏_{k=1}^{j} (1 + x + ... + x^(r-1) + k x^r)`. -/
noncomputable def P (r j : ℕ) : ℤ[X] :=
  ∏ k ∈ range j, (∑ i ∈ range r, X ^ i + C ((k : ℤ) + 1) * X ^ r)

/-- `n! [x^n] ∑_j (x^j / j!) P r j`, written with integers only. -/
noncomputable def c (r n : ℕ) : ℤ :=
  ∑ j ∈ range (n + 1), (n.descFactorial (n - j) : ℤ) * (P r j).coeff (n - j)

/-- The e.g.f. `1 / (1 - x^(r+1))^(1 + 1/x + ... + 1/x^r)`. -/
noncomputable def F (r : ℕ) (x : ℝ) : ℝ :=
  1 / (1 - x ^ (r + 1)) ^ (∑ i ∈ range (r + 1), (1 / x) ^ i)

/-! ### Arithmetic -/

lemma coeff_zero_factor {r : ℕ} (hr : 1 ≤ r) (k : ℤ) :
    (∑ i ∈ range r, (X : ℤ[X]) ^ i + C k * X ^ r).coeff 0 = 1 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp [coeff_X_pow]

lemma coeff_one_factor_two_le {r : ℕ} (hr : 2 ≤ r) (k : ℤ) :
    (∑ i ∈ range r, (X : ℤ[X]) ^ i + C k * X ^ r).coeff 1 = 1 := by
  have h : ¬ (1 = r) := by omega
  have h' : 1 < r := by omega
  simp [coeff_X_pow, h, h']

lemma coeff_one_factor_one (k : ℤ) :
    (∑ i ∈ range 1, (X : ℤ[X]) ^ i + C k * X ^ 1).coeff 1 = k := by
  simp [coeff_one]

lemma P_coeff_zero {r : ℕ} (hr : 1 ≤ r) (j : ℕ) : (P r j).coeff 0 = 1 := by
  induction j with
  | zero => simp [P]
  | succ j ih =>
    rw [P, prod_range_succ, ← P, mul_coeff_zero, ih, coeff_zero_factor hr, one_mul]

lemma P_coeff_nonneg (r j d : ℕ) : 0 ≤ (P r j).coeff d := by
  induction j generalizing d with
  | zero => simp only [P, range_zero, prod_empty, coeff_one]; split_ifs <;> simp
  | succ j ih =>
    rw [P, prod_range_succ, ← P, coeff_mul]
    refine sum_nonneg fun p _ => mul_nonneg (ih _) ?_
    simp only [coeff_add, finsetSum_coeff, coeff_X_pow, coeff_C_mul]
    refine add_nonneg (sum_nonneg fun i _ => ?_) (mul_nonneg (by positivity) ?_) <;>
      split_ifs <;> simp

lemma P_coeff_one_two_le {r : ℕ} (hr : 2 ≤ r) (j : ℕ) : (P r j).coeff 1 = j := by
  induction j with
  | zero => simp [P, coeff_one]
  | succ j ih =>
    rw [P, prod_range_succ, ← P, mul_coeff_one, ih, coeff_zero_factor (by omega),
      coeff_one_factor_two_le hr, P_coeff_zero (by omega)]
    push_cast; ring

lemma P_coeff_one_one (j : ℕ) : 2 * (P 1 j).coeff 1 = j * (j + 1) := by
  induction j with
  | zero => simp [P, coeff_one]
  | succ j ih =>
    rw [P, prod_range_succ, ← P, mul_coeff_one, coeff_zero_factor le_rfl,
      coeff_one_factor_one, P_coeff_zero le_rfl, mul_add, mul_one, ih]
    push_cast; ring

/-- Only the terms `j = n` and `j = n - 1` survive modulo `n (n - 1)`. -/
lemma c_modEq {r : ℕ} (hr : 1 ≤ r) (q : ℕ) :
    c r (q + 2) ≡ 1 + ((q : ℤ) + 2) * (P r (q + 1)).coeff 1 [ZMOD ((q : ℤ) + 2) * (q + 1)] := by
  have hlow : ((q : ℤ) + 2) * (q + 1) ∣ ∑ j ∈ range (q + 1),
      ((q + 2).descFactorial (q + 2 - j) : ℤ) * (P r j).coeff (q + 2 - j) := by
    refine dvd_sum fun j hj => Dvd.dvd.mul_right ?_ _
    have hj' := mem_range.1 hj
    have h := Nat.descFactorial_mul_descFactorial (n := q + 2) (k := 2) (m := q + 2 - j) (by omega)
    have h2 : (q + 2).descFactorial 2 = (q + 2) * (q + 1) := by
      simp [Nat.descFactorial_succ, Nat.mul_comm]
    rw [h2] at h
    exact_mod_cast Dvd.intro_left _ h
  rw [c, sum_range_succ, sum_range_succ]
  have e1 : q + 2 - (q + 1) = 1 := by omega
  rw [e1, Nat.sub_self, P_coeff_zero hr, Nat.descFactorial_one, Nat.descFactorial_zero]
  refine (Int.modEq_iff_dvd.2 ?_)
  have := (dvd_neg (α := ℤ)).2 hlow
  convert this using 1
  push_cast; ring

lemma c_zero {r : ℕ} (hr : 1 ≤ r) : c r 0 = 1 := by
  simp [c, P_coeff_zero hr]

lemma c_one {r : ℕ} (hr : 1 ≤ r) : c r 1 = 1 := by
  have : (P r 0).coeff 1 = 0 := by simp [P, coeff_one]
  simp [c, sum_range_succ, P_coeff_zero hr, this]

/-- General case: exponent `m = r + 1 ≥ 3`. -/
theorem c_modEq_one {r : ℕ} (hr : 2 ≤ r) (n : ℕ) : c r n ≡ 1 [ZMOD (n : ℤ) * (n - 1)] := by
  match n with
  | 0 => rw [c_zero (by omega)]
  | 1 => rw [c_one (by omega)]
  | q + 2 =>
    have h := c_modEq (r := r) (by omega) q
    rw [P_coeff_one_two_le hr] at h
    have e : ((q + 2 : ℕ) : ℤ) * ((q + 2 : ℕ) - 1) = ((q : ℤ) + 2) * (q + 1) := by push_cast; ring
    rw [e]
    refine h.trans (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩)
    push_cast; ring

/-- The exponent-2 case, with the exact defect. -/
lemma two_mul_c_one (q : ℕ) :
    ∃ t : ℤ, 2 * (c 1 (q + 2) - 1) = ((q : ℤ) + 2) * (q + 1) * (q + 2 + 2 * t) := by
  obtain ⟨t, ht⟩ := (Int.modEq_iff_dvd.1 (c_modEq (r := 1) le_rfl q).symm)
  refine ⟨t, ?_⟩
  have h := P_coeff_one_one (q + 1)
  push_cast at h
  linear_combination 2 * ht + ((q : ℤ) + 2) * h

theorem c_one_even {n : ℕ} (hn : Even n) : c 1 n ≡ 1 [ZMOD (n : ℤ) * (n - 1)] := by
  match n with
  | 0 => rw [c_zero le_rfl]
  | 1 => rw [c_one le_rfl]
  | q + 2 =>
    obtain ⟨t, ht⟩ := two_mul_c_one q
    obtain ⟨s, hs⟩ := hn
    have hs' : (q : ℤ) + 2 = 2 * s := by exact_mod_cast (by omega : q + 2 = 2 * s)
    refine (Int.modEq_iff_dvd.2 ⟨s + t, ?_⟩).symm
    push_cast
    apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
    linear_combination ht + ((q : ℤ) + 2) * (q + 1) * hs'

theorem c_one_odd {n : ℕ} (hn : Odd n) : c 1 n ≡ 1 [ZMOD (n : ℤ) * (n - 1) / 2] := by
  match n with
  | 0 => rw [c_zero le_rfl]
  | 1 => rw [c_one le_rfl]
  | q + 2 =>
    obtain ⟨t, ht⟩ := two_mul_c_one q
    obtain ⟨s, hs⟩ := hn
    have hs' : (q : ℤ) + 1 = 2 * s := by exact_mod_cast (by omega : q + 1 = 2 * s)
    have e : ((q + 2 : ℕ) : ℤ) * ((q + 2 : ℕ) - 1) / 2 = ((q : ℤ) + 2) * s := by
      apply Int.ediv_eq_of_eq_mul_left two_ne_zero
      push_cast
      linear_combination ((q : ℤ) + 2) * hs'
    rw [e]
    refine (Int.modEq_iff_dvd.2 ⟨q + 2 + 2 * t, ?_⟩).symm
    apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
    linear_combination ht + ((q : ℤ) + 2) * (q + 2 + 2 * t) * hs'

theorem c_one_odd_sharp {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) :
    ¬ c 1 n ≡ 1 [ZMOD (n : ℤ) * (n - 1)] := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  intro h
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.1 h.symm
  obtain ⟨t, ht⟩ := two_mul_c_one q
  obtain ⟨s, hs⟩ := hn
  have hne : ((q : ℤ) + 2) * (q + 1) ≠ 0 := by positivity
  push_cast at hu
  have : 2 * u = q + 2 + 2 * t := by
    apply mul_left_cancel₀ hne
    linear_combination ht - 2 * hu
  omega

/-! ### The explicit integers are the e.g.f. coefficients -/

lemma factorial_mul_choose (E : ℝ) (j : ℕ) :
    (j ! : ℝ) * Ring.choose (E + j - 1) j = ∏ k ∈ range j, (E + k) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer E j
  have e : E + j - 1 - j + 1 = E := by ring
  rw [Ring.choose, e, ← nsmul_eq_mul, h, ascPochhammer_smeval_eq_eval]
  clear h e
  induction j with
  | zero => simp
  | succ j ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

/-- The binomial series of `F r`, term by term. -/
lemma hasSum_binomial (r : ℕ) {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasSum (fun j => x ^ j / j ! * aeval x (P r j)) (F r x) := by
  set E : ℝ := ∑ i ∈ range (r + 1), (1 / x) ^ i with hE
  have ht : |x ^ (r + 1)| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hx (by omega)
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero E).hasSum
    (y := x ^ (r + 1)) (by
      rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
      exact ENNReal.ofReal_lt_one.2 ht)
  have hEr : ∀ k : ℕ, x ^ r * (E + k) = ∑ i ∈ range r, x ^ i + ((k : ℝ) + 1) * x ^ r := by
    intro k
    have : x ^ r * E = ∑ i ∈ range (r + 1), x ^ i := by
      rw [hE, mul_sum, ← sum_range_reflect]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.1 hi
      have : x ^ r = x ^ i * x ^ (r + 1 - 1 - i) := by rw [← pow_add]; congr 1; omega
      rw [this, one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx0), mul_one]
    rw [mul_add, this, sum_range_succ]; ring
  convert h using 1
  · funext j
    have hP : aeval x (P r j) = ∏ k ∈ range j, (x ^ r * (E + k)) := by
      simp only [P, map_prod]
      refine prod_congr rfl fun k _ => ?_
      rw [hEr]; simp
    have hj : (j ! : ℝ) ≠ 0 := by positivity
    rw [hP, prod_mul_distrib, ← factorial_mul_choose, prod_const, card_range]
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    field_simp
    ring
  · simp [F, hE]

theorem hasSum_c (r : ℕ) {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasSum (fun n => (c r n : ℝ) * x ^ n / n !) (F r x) := by
  have hfib : ∀ (y : ℝ) (j : ℕ), HasSum (fun d => y ^ j / j ! * ((P r j).coeff d * y ^ d))
      (y ^ j / j ! * aeval y (P r j)) := by
    intro y j
    refine HasSum.mul_left _ ?_
    rw [aeval_eq_sum_range]
    simp only [zsmul_eq_mul]
    refine hasSum_sum_of_ne_finset_zero fun d hd => ?_
    rw [coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hd)]
    simp
  set G : ℕ × ℕ → ℝ := fun p => x ^ p.1 / p.1 ! * ((P r p.1).coeff p.2 * x ^ p.2) with hG
  have hsum : Summable G := by
    refine Summable.of_norm ?_
    have hn : (fun p => ‖G p‖) =
        fun p : ℕ × ℕ => |x| ^ p.1 / p.1 ! * ((P r p.1).coeff p.2 * |x| ^ p.2) := by
      funext p
      have : (0 : ℝ) ≤ (P r p.1).coeff p.2 := by exact_mod_cast P_coeff_nonneg r p.1 p.2
      simp [hG, abs_of_nonneg this]
    rw [hn, summable_prod_of_nonneg]
    · refine ⟨fun j => (hfib |x| j).summable, ?_⟩
      simp only [fun j => (hfib |x| j).tsum_eq]
      exact (hasSum_binomial r (abs_ne_zero.2 hx0) (by rwa [abs_abs])).summable
    · intro p
      have : (0 : ℝ) ≤ (P r p.1).coeff p.2 := by exact_mod_cast P_coeff_nonneg r p.1 p.2
      simp only [Pi.zero_apply]
      positivity
  have htot : HasSum G (F r x) := by
    have h := hsum.hasSum
    rwa [(h.prod_fiberwise fun j => hfib x j).unique (hasSum_binomial r hx0 hx)] at h
  have h := ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 htot).sigma
    fun n => hasSum_fintype _
  convert h using 1
  funext n
  rw [Finset.univ_eq_attach]
  simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  rw [Finset.sum_attach (HasAntidiagonal.antidiagonal n) G,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, c]
  push_cast
  rw [sum_mul, sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := by have := mem_range.1 hj; omega
  have hf := Nat.factorial_mul_descFactorial (Nat.sub_le n j)
  rw [Nat.sub_sub_self hj'] at hf
  have hf' : (n ! : ℝ) = j ! * n.descFactorial (n - j) := by exact_mod_cast hf.symm
  have hx' : x ^ n = x ^ j * x ^ (n - j) := by rw [← pow_add]; congr 1; omega
  have h1 : (j ! : ℝ) ≠ 0 := by positivity
  have h2 : (n.descFactorial (n - j) : ℝ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hf'; exact (by positivity : (n ! : ℝ) ≠ 0) hf'
  simp only [hG]
  rw [hf', hx']
  field_simp

theorem isEgf_c (r : ℕ) : IsEgf (fun n => c r n) (F r) :=
  ⟨1, one_pos, fun _ h0 h1 => hasSum_c r h0 h1⟩

theorem IsEgf.unique {a b : ℕ → ℝ} {f : ℝ → ℝ} (ha : IsEgf a f) (hb : IsEgf b f) : a = b := by
  obtain ⟨ε, hε, ha⟩ := ha
  obtain ⟨δ, hδ, hb⟩ := hb
  set d : ℕ → ℝ := fun n => (a n - b n) / n ! with hd
  set g : ℝ → ℝ := fun x => if x = 0 then d 0 else 0 with hg
  have hp : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ d) 0 := by
    rw [hasFPowerSeriesAt_iff]
    have : Metric.ball (0 : ℝ) (min ε δ) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ (lt_min hε hδ)
    filter_upwards [this] with x hx
    have hx' : |x| < min ε δ := by simpa using hx
    simp only [FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul]
    by_cases h0 : x = 0
    · subst h0
      simp only [hg, ite_true]
      convert hasSum_ite_eq (0 : ℕ) (d 0) using 2 with n
      by_cases hn : n = 0 <;> simp [hn]
    · have := (ha x h0 (hx'.trans_le (min_le_left _ _))).sub
        (hb x h0 (hx'.trans_le (min_le_right _ _)))
      simp only [hg, h0, ite_false]
      rw [sub_self] at this
      convert this using 2 with n
      simp only [hd]; ring
  have h0 : d 0 = 0 := by
    have hc := hp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have hz : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : x ≠ 0 := hx
      simp [hg, hx']
    have := tendsto_nhds_unique hc hz
    simpa [hg] using this
  have hg0 : g = 0 := by funext x; simp [hg, h0]
  rw [hg0] at hp
  have hz := hp.eq_zero
  funext n
  have hn : d n = 0 := by
    exact congrFun ((FormalMultilinearSeries.ofScalars_series_eq_zero ℝ).1 hz) n
  have := (div_eq_zero_iff.1 hn).resolve_right (by positivity)
  linarith

/-! ### The OEIS statements -/

/-- **A193281** (Bala, Aug 31 2014), for every index `n`. -/
theorem A193281 (a : ℕ → ℝ) (ha : IsEgf a fun x => 1 / (1 - x ^ 2) ^ (1 + 1 / x)) (n : ℕ) :
    ∃ z : ℤ, a n = z ∧ (Even n → z ≡ 1 [ZMOD (n : ℤ) * (n - 1)]) ∧
      (Odd n → z ≡ 1 [ZMOD (n : ℤ) * (n - 1) / 2]) := by
  have hF : (fun x : ℝ => 1 / (1 - x ^ 2) ^ (1 + 1 / x)) = F 1 := by
    funext x; simp [F, sum_range_succ]
  rw [hF] at ha
  exact ⟨c 1 n, congrFun (ha.unique (isEgf_c 1)) n, c_one_even, c_one_odd⟩

/-- For odd `n ≥ 3` the modulus in A193281 cannot be raised to `n (n - 1)`. -/
theorem A193281_sharp (a : ℕ → ℝ) (ha : IsEgf a fun x => 1 / (1 - x ^ 2) ^ (1 + 1 / x))
    {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) (z : ℤ) (hz : a n = z) :
    ¬ z ≡ 1 [ZMOD (n : ℤ) * (n - 1)] := by
  have hF : (fun x : ℝ => 1 / (1 - x ^ 2) ^ (1 + 1 / x)) = F 1 := by
    funext x; simp [F, sum_range_succ]
  rw [hF] at ha
  have : z = c 1 n := by
    have := congrFun (ha.unique (isEgf_c 1)) n
    rw [hz] at this; exact_mod_cast this
  rw [this]; exact c_one_odd_sharp hn h3

/-- General theorem: exponent `m = r + 1 ≥ 3`, e.g.f. `1/(1 - x^m)^(1 + 1/x + ... + 1/x^(m-1))`. -/
theorem general {r : ℕ} (hr : 2 ≤ r) (a : ℕ → ℝ) (ha : IsEgf a (F r)) (n : ℕ) :
    ∃ z : ℤ, a n = z ∧ z ≡ 1 [ZMOD (n : ℤ) * (n - 1)] :=
  ⟨c r n, congrFun (ha.unique (isEgf_c r)) n, c_modEq_one hr n⟩

/-- **A246689** (Bala, Sep 01 2014), for every index `n`. -/
theorem A246689 (a : ℕ → ℝ) (ha : IsEgf a fun x => 1 / (1 - x ^ 3) ^ (1 + 1 / x + 1 / x ^ 2))
    (n : ℕ) : ∃ z : ℤ, a n = z ∧ z ≡ 1 [ZMOD (n : ℤ) * (n - 1)] := by
  have hF : (fun x : ℝ => 1 / (1 - x ^ 3) ^ (1 + 1 / x + 1 / x ^ 2)) = F 2 := by
    funext x; simp [F, sum_range_succ]
  rw [hF] at ha
  exact general le_rfl a ha n

/-- The hypotheses of the two theorems are satisfiable: the e.g.f. coefficients exist. -/
theorem exists_egf :
    (∃ a, IsEgf a fun x => 1 / (1 - x ^ 2) ^ (1 + 1 / x)) ∧
      ∃ a, IsEgf a fun x => 1 / (1 - x ^ 3) ^ (1 + 1 / x + 1 / x ^ 2) := by
  refine ⟨⟨fun n => c 1 n, ?_⟩, ⟨fun n => c 2 n, ?_⟩⟩
  · convert isEgf_c 1 using 1; funext x; simp [F, sum_range_succ]
  · convert isEgf_c 2 using 1; funext x; simp [F, sum_range_succ]

end BalaEgfCongruence

#print axioms BalaEgfCongruence.A193281
#print axioms BalaEgfCongruence.A193281_sharp
#print axioms BalaEgfCongruence.A246689
#print axioms BalaEgfCongruence.general
#print axioms BalaEgfCongruence.exists_egf
