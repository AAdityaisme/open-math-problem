-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
OEIS A306480: numbers k such that A054404(k) is not floor(k/e - 1/(2e) + 1/2).
Corbelli's 2021 formula line says that every term comes from the denominator d of a convergent
of 1/e, as "(2d+1)/2" (never an integer); the version that fits the listed terms is (d+1)/2.
This file proves that k = 69225339976850 is a term, that 2k - 1 is not the denominator of any
convergent of 1/e, and hence that the formula is false for every choice of convergent indices.
-/
import Mathlib

open Finset Real

namespace SecretaryExceptions

/-- Probability of picking the best of `n` candidates when the first `r` are skipped. -/
def P (n r : ℕ) : ℚ :=
  if r = 0 then 1 / n else (r : ℚ) / n * ∑ j ∈ Ico r n, (1 : ℚ) / j

/-- OEIS A054404: the `r < n` maximizing `P n r` (the largest one if there is a tie). -/
noncomputable def A054404 (n : ℕ) : ℕ := by
  classical exact Nat.findGreatest (fun r => r < n ∧ ∀ s < n, P n s ≤ P n r) n

/-- Membership in OEIS A306480. -/
def IsTerm (k : ℕ) : Prop :=
  1 ≤ k ∧ (A054404 k : ℤ) ≠ ⌊(k : ℝ) / exp 1 - 1 / (2 * exp 1) + 1 / 2⌋

/-- Denominator, in lowest terms, of the truncated continued fraction `[a_0; a_1, ..., a_m]` of
`1/e`. -/
noncomputable def d (m : ℕ) : ℕ := (Real.convergent (1 / exp 1) m).den

lemma A054404_spec {n : ℕ} (hn : 1 ≤ n) :
    A054404 n < n ∧ ∀ s < n, P n s ≤ P n (A054404 n) := by
  classical
  obtain ⟨r, hr, hmax⟩ := (range n).exists_max_image (P n) ⟨0, by simp; omega⟩
  have hr' : r < n ∧ ∀ s < n, P n s ≤ P n r :=
    ⟨by simpa using hr, fun s hs => hmax s (by simpa using hs)⟩
  unfold A054404
  exact Nat.findGreatest_spec (P := fun r => r < n ∧ ∀ s < n, P n s ≤ P n r) hr'.1.le hr'

lemma P_step {n r : ℕ} (hr : 2 ≤ r) (hrn : r < n) :
    P n r - P n (r - 1) = (∑ j ∈ Ico r n, (1 : ℚ) / j - 1) / n := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hs : (s : ℚ) ≠ 0 := by have : s ≠ 0 := by omega
                              exact_mod_cast this
  have hn : (n : ℚ) ≠ 0 := by have : n ≠ 0 := by omega
                              exact_mod_cast this
  have h0 : s ≠ 0 := by omega
  simp only [P, Nat.add_sub_cancel, h0, ite_false, Nat.succ_ne_zero]
  rw [sum_eq_sum_Ico_succ_bot (show s < n by omega)]
  push_cast
  field_simp
  ring

/-- If the harmonic block starting at `r` is below one, `r` is not the optimal threshold. -/
lemma not_optimal {n r : ℕ} (hr : 2 ≤ r) (hrn : r < n)
    (h : ∑ j ∈ Ico r n, (1 : ℝ) / j < 1) : A054404 n ≠ r := by
  intro he
  have hs := (A054404_spec (show 1 ≤ n by omega)).2 (r - 1) (by omega)
  rw [he] at hs
  have hq : ∑ j ∈ Ico r n, (1 : ℚ) / j < 1 := by
    have h' : ((∑ j ∈ Ico r n, (1 : ℚ) / j : ℚ) : ℝ) < 1 := by push_cast; exact h
    exact_mod_cast h'
  have hn : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have := P_step hr hrn
  have h2 : (∑ j ∈ Ico r n, (1 : ℚ) / j - 1) / n < 0 := div_neg_of_neg_of_pos (by linarith) hn
  linarith

noncomputable def g (x : ℝ) : ℝ := log x + 1 / (24 * x ^ 2) - 1 / (100 * x ^ 4)

lemma inv_le_g {x : ℝ} (hx : 2 ≤ x) : 1 / x ≤ g (x + 1 / 2) - g (x - 1 / 2) := by
  have hx0 : 0 < x := by linarith
  have h1 : 0 < x - 1 / 2 := by linarith
  have h2 : 0 < x + 1 / 2 := by linarith
  have hl := Real.sum_range_le_log_div (x := 1 / (2 * x)) (by positivity)
    (by rw [div_lt_one (by positivity)]; linarith) 3
  have hq : (1 + 1 / (2 * x)) / (1 - 1 / (2 * x)) = (x + 1 / 2) / (x - 1 / 2) := by
    have : 1 - 1 / (2 * x) ≠ 0 := by
      have : 1 / (2 * x) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    field_simp
    try ring
  rw [hq, Real.log_div h2.ne' h1.ne'] at hl
  simp only [sum_range_succ, sum_range_zero] at hl
  norm_num at hl
  have key : 1 / x ≤ 2 * (1 / (2 * x) + (1 / (2 * x)) ^ 3 / 3 + (1 / (2 * x)) ^ 5 / 5)
      + (1 / (24 * (x + 1 / 2) ^ 2) - 1 / (24 * (x - 1 / 2) ^ 2))
      - (1 / (100 * (x + 1 / 2) ^ 4) - 1 / (100 * (x - 1 / 2) ^ 4)) := by
    rw [← sub_nonneg]
    obtain ⟨y, hy, rfl⟩ : ∃ y, 0 ≤ y ∧ x = y + 2 := ⟨x - 2, by linarith, by ring⟩
    have e1 : y + 2 - 1 / 2 = y + 3 / 2 := by ring
    have e2 : y + 2 + 1 / 2 = y + 5 / 2 := by ring
    rw [e1, e2]
    field_simp
    ring_nf
    positivity
  unfold g
  have hl' : 2 * (1 / (2 * x) + (1 / (2 * x)) ^ 3 / 3 + (1 / (2 * x)) ^ 5 / 5)
      ≤ log (x + 1 / 2) - log (x - 1 / 2) := by
    have e : (1 / (2 * x) + (1 / (2 * x)) ^ 3 / 3 + (1 / (2 * x)) ^ 5 / 5)
      = x⁻¹ * (1 / 2) + (x⁻¹ * (1 / 2)) ^ 3 / 3 + (x⁻¹ * (1 / 2)) ^ 5 / 5 := by
      field_simp
    rw [e]
    linarith
  linarith

lemma sum_le_g {r n : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) :
    ∑ j ∈ Ico r n, (1 : ℝ) / j ≤ g (n - 1 / 2) - g (r - 1 / 2) := by
  induction n, hrn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn]
    have := inv_le_g (x := n) (by exact_mod_cast hr.trans hn)
    push_cast
    have e : (n : ℝ) + 1 - 1 / 2 = n + 1 / 2 := by ring
    rw [e]
    linarith

/-- The unlisted term. -/
def k₀ : ℕ := 69225339976850
/-- The value of the floor formula at `k₀`. -/
def r₀ : ℕ := 25466579385587

lemma e_lower : (∑ i ∈ range 34, (1 : ℝ) / (i.factorial : ℝ)) ≤ exp 1 := by
  simpa using Real.sum_le_exp_of_nonneg (zero_le_one (α := ℝ)) 34

lemma e_upper : exp 1 ≤ (∑ i ∈ range 34, (1 : ℝ) / (i.factorial : ℝ))
    + 35 / ((34 : ℕ).factorial * 34 : ℝ) := by
  have := Real.exp_bound' (x := 1) zero_le_one le_rfl (n := 34) (by norm_num)
  norm_num at this ⊢
  linarith

lemma block_lt_one : ∑ j ∈ Ico r₀ k₀, (1 : ℝ) / j < 1 := by
  refine (sum_le_g (by norm_num [r₀]) (by norm_num [r₀, k₀])).trans_lt ?_
  have he := e_lower
  have hepos := exp_pos (1 : ℝ)
  have hlog : log ((k₀ : ℝ) - 1 / 2) - log ((r₀ : ℝ) - 1 / 2)
      ≤ ((k₀ : ℝ) - 1 / 2) / ((r₀ : ℝ) - 1 / 2) / exp 1 := by
    have hk : (0 : ℝ) < (k₀ : ℝ) - 1 / 2 := by norm_num [k₀]
    have hr : (0 : ℝ) < (r₀ : ℝ) - 1 / 2 := by norm_num [r₀]
    have h := Real.log_le_sub_one_of_pos
      (x := ((k₀ : ℝ) - 1 / 2) / ((r₀ : ℝ) - 1 / 2) / exp 1) (by positivity)
    rw [Real.log_div (by positivity) hepos.ne', Real.log_div hk.ne' hr.ne', Real.log_exp] at h
    linarith
  have hq : ((k₀ : ℝ) - 1 / 2) / ((r₀ : ℝ) - 1 / 2) / exp 1
      ≤ ((k₀ : ℝ) - 1 / 2) / ((r₀ : ℝ) - 1 / 2) / (∑ i ∈ range 34, (1 : ℝ) / (i.factorial : ℝ)) := by
    apply div_le_div_of_nonneg_left _ _ he
    · norm_num [k₀, r₀]
    · norm_num [sum_range_succ, Nat.factorial]
  have hnum : ((k₀ : ℝ) - 1 / 2) / ((r₀ : ℝ) - 1 / 2) / (∑ i ∈ range 34, (1 : ℝ) / (i.factorial : ℝ))
      + 1 / (24 * ((k₀ : ℝ) - 1 / 2) ^ 2) - 1 / (100 * ((k₀ : ℝ) - 1 / 2) ^ 4)
      - 1 / (24 * ((r₀ : ℝ) - 1 / 2) ^ 2) + 1 / (100 * ((r₀ : ℝ) - 1 / 2) ^ 4) < 1 := by
    norm_num [k₀, r₀, sum_range_succ, Nat.factorial]
  unfold g
  linarith

lemma floor_eq : ⌊(k₀ : ℝ) / exp 1 - 1 / (2 * exp 1) + 1 / 2⌋ = (r₀ : ℤ) := by
  have hepos := exp_pos (1 : ℝ)
  have hu : exp 1 ≤ (138450679953699 : ℝ) / 50933158771173 :=
    e_upper.trans (by norm_num [sum_range_succ, Nat.factorial])
  have hl : (2.7 : ℝ) < exp 1 := lt_of_lt_of_le (by norm_num) Real.exp_one_gt_d9.le
  have hl2 : (138450679953699 : ℝ) / 50933158771175 < exp 1 :=
    lt_of_lt_of_le (by norm_num [sum_range_succ, Nat.factorial]) e_lower
  have e : (k₀ : ℝ) / exp 1 - 1 / (2 * exp 1) + 1 / 2
      = (138450679953699 : ℝ) / 2 / exp 1 + 1 / 2 := by
    norm_num [k₀]; field_simp; norm_num
  rw [e, Int.floor_eq_iff]
  rw [le_div_iff₀ (by norm_num)] at hu
  rw [div_lt_iff₀ (by norm_num)] at hl2
  constructor
  · have : (50933158771173 : ℝ) / 2 ≤ (138450679953699 : ℝ) / 2 / exp 1 := by
      rw [le_div_iff₀ hepos]; linarith
    norm_num [r₀] at this ⊢; linarith
  · have : (138450679953699 : ℝ) / 2 / exp 1 < (50933158771175 : ℝ) / 2 := by
      rw [div_lt_iff₀ hepos]; linarith
    norm_num [r₀] at this ⊢; linarith

/-- `69225339976850` belongs to A306480. -/
theorem k₀_isTerm : IsTerm k₀ := by
  refine ⟨by norm_num [k₀], ?_⟩
  rw [floor_eq]
  exact_mod_cast not_optimal (by norm_num [r₀]) (by norm_num [r₀, k₀]) block_lt_one

section convergents
open GenContFract

lemma int_nums_dens (v : ℝ) (n : ℕ) :
    ((∃ a : ℤ, (GenContFract.of v).nums n = a) ∧ ∃ b : ℤ, (GenContFract.of v).dens n = b) ∧
    ((∃ a : ℤ, (GenContFract.of v).nums (n + 1) = a) ∧ ∃ b : ℤ, (GenContFract.of v).dens (n + 1) = b) := by
  induction n with
  | zero =>
    refine ⟨⟨⟨⌊v⌋, by simp [zeroth_num_eq_h, of_h_eq_floor]⟩, ⟨1, by simp [zeroth_den_eq_one]⟩⟩, ?_⟩
    cases hs : (GenContFract.of v).s.get? 0 with
    | none =>
      have ht : (GenContFract.of v).TerminatedAt 0 := hs
      rw [nums_stable_of_terminated (Nat.le_succ 0) ht, dens_stable_of_terminated (Nat.le_succ 0) ht]
      exact ⟨⟨⌊v⌋, by simp [zeroth_num_eq_h, of_h_eq_floor]⟩, ⟨1, by simp [zeroth_den_eq_one]⟩⟩
    | some gp =>
      have ha := of_partNum_eq_one (partNum_eq_s_a hs)
      obtain ⟨z, hz⟩ := exists_int_eq_of_partDen (partDen_eq_s_b hs)
      rw [first_num_eq hs, first_den_eq hs, ha, hz, of_h_eq_floor]
      exact ⟨⟨z * ⌊v⌋ + 1, by push_cast; ring⟩, ⟨z, rfl⟩⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩⟩ := ih
    cases hs : (GenContFract.of v).s.get? (n + 1) with
    | none =>
      have ht : (GenContFract.of v).TerminatedAt (n + 1) := hs
      rw [nums_stable_of_terminated (Nat.le_succ (n + 1)) ht,
        dens_stable_of_terminated (Nat.le_succ (n + 1)) ht]
      exact ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
    | some gp =>
      have h1 := of_partNum_eq_one (partNum_eq_s_a hs)
      obtain ⟨z, hz⟩ := exists_int_eq_of_partDen (partDen_eq_s_b hs)
      rw [nums_recurrence hs ha ha', dens_recurrence hs hb hb', h1, hz]
      exact ⟨⟨z * a' + a, by push_cast; ring⟩, ⟨z * b' + b, by push_cast; ring⟩⟩

/-- A convergent `c` of `v` satisfies `|v - c| ≤ 1 / den(c)²`. -/
lemma abs_sub_convergent_le (v : ℝ) (n : ℕ) :
    |v - (v.convergent n : ℝ)| ≤ 1 / ((v.convergent n).den : ℝ) ^ 2 := by
  by_cases ht : (GenContFract.of v).TerminatedAt n
  · have := of_correctness_of_terminatedAt ht
    rw [Real.convs_eq_convergent] at this
    rw [← this]; simp
  · have h := abs_sub_convs_le ht
    rw [Real.convs_eq_convergent] at h
    refine h.trans ?_
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, -⟩ := int_nums_dens v n
    have hmono : (GenContFract.of v).dens n ≤ (GenContFract.of v).dens (n + 1) := of_den_mono
    have hfib := succ_nth_fib_le_of_nth_den (v := v) (n := n)
      (Or.inr fun h => ht (terminated_stable (Nat.sub_le n 1) h))
    have hpos : (0 : ℝ) < (GenContFract.of v).dens n :=
      lt_of_lt_of_le (by exact_mod_cast Nat.fib_pos.2 (Nat.succ_pos n)) hfib
    have hbpos : 0 < b := by rw [hb] at hpos; exact_mod_cast hpos
    have hc : ((v.convergent n : ℚ)) = (a : ℚ) / b := by
      have : ((v.convergent n : ℚ) : ℝ) = (a : ℝ) / b := by
        rw [← Real.convs_eq_convergent, conv_eq_num_div_den, ha, hb]
      exact_mod_cast this
    have hdvd : ((v.convergent n).den : ℤ) ∣ b := by
      rw [hc, ← Rat.divInt_eq_div]; exact Rat.den_dvd a b
    have hle : ((v.convergent n).den : ℝ) ≤ (GenContFract.of v).dens n := by
      rw [hb]; exact_mod_cast Int.le_of_dvd hbpos hdvd
    have hdpos : (0 : ℝ) < (v.convergent n).den := by exact_mod_cast (v.convergent n).pos
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith

end convergents

/-- `2 k₀ - 1` is not the denominator of any convergent of `1/e`. -/
theorem d_ne (m : ℕ) : d m + 1 ≠ 2 * k₀ := by
  intro h
  have hd : d m = 138450679953699 := by norm_num [k₀] at h; omega
  unfold d at hd
  set c := Real.convergent (1 / exp 1) m with hc
  have hepos := exp_pos (1 : ℝ)
  have hbd := abs_sub_convergent_le (1 / exp 1) m
  rw [← hc, hd] at hbd
  have hcq : (c : ℝ) = (c.num : ℝ) / 138450679953699 := by
    have := Rat.num_div_den c
    rw [hd] at this
    have h' : ((c : ℚ) : ℝ) = (((c.num : ℚ) / ((138450679953699 : ℕ) : ℚ) : ℚ) : ℝ) := by rw [this]
    rw [h']; push_cast; rfl
  have hu : exp 1 ≤ (138450679953699 : ℝ) / 50933158771173 :=
    e_upper.trans (by norm_num [sum_range_succ, Nat.factorial])
  have hl : (138450679953699 : ℝ) / 50933158771173 - 1 / 10 ^ 20 ≤ exp 1 :=
    le_trans (by norm_num [sum_range_succ, Nat.factorial]) e_lower
  have h1 : (50933158771173 : ℝ) ≤ 138450679953699 * (1 / exp 1) := by
    rw [mul_one_div, le_div_iff₀ hepos]
    rw [le_div_iff₀ (by norm_num)] at hu; linarith
  have h2 : 138450679953699 * (1 / exp 1) ≤ (50933158771173 : ℝ) + 1 / 100 := by
    rw [mul_one_div, div_le_iff₀ hepos]
    nlinarith
  rw [hcq, abs_le] at hbd
  norm_num at hbd
  have hlt : ((c.num : ℝ)) < 50933158771173 + 1 := by
    norm_num at h1 h2; linarith [hbd.1, hbd.2]
  have hgt : (50933158771173 : ℝ) - 1 < c.num := by
    norm_num at h1 h2; linarith [hbd.1, hbd.2]
  have hnum : c.num = 50933158771173 := by
    have a1 : c.num < 50933158771173 + 1 := by exact_mod_cast hlt
    have a2 : 50933158771173 - 1 < c.num := by exact_mod_cast hgt
    omega
  have hcop := c.reduced
  rw [hnum, hd] at hcop
  norm_num at hcop

/-- As printed, `(2 d + 1) / 2` is never an integer. -/
theorem printed_not_integer (m : ℕ) (k : ℤ) : (2 * (d m : ℚ) + 1) / 2 ≠ k := by
  intro h
  have : 2 * (d m : ℤ) + 1 = 2 * k := by
    have : 2 * (d m : ℚ) + 1 = 2 * k := by linarith
    exact_mod_cast this
  omega

/-- The set of terms is not `{(d (φ n) + 1) / 2}`, for any choice of indices `φ`. -/
theorem formula_false (φ : ℕ → ℕ) :
    {k : ℕ | IsTerm k} ≠ {k : ℕ | ∃ n, 2 * k = d (φ n) + 1} := by
  intro h
  have : k₀ ∈ {k : ℕ | ∃ n, 2 * k = d (φ n) + 1} := h ▸ k₀_isTerm
  obtain ⟨n, hn⟩ := this
  exact d_ne _ hn.symm

/-- Same statement for the increasing enumeration `a(1), a(2), ...` of A306480: no choice of
convergent indices gives `a(n) = (d + 1) / 2` for all `n`. -/
theorem sequence_formula_false (φ : ℕ → ℕ) :
    ¬ ∀ n, 1 ≤ n → 2 * Nat.nth IsTerm (n - 1) = d (φ n) + 1 := by
  classical
  intro h
  have h1 := h (Nat.count IsTerm k₀ + 1) (by omega)
  rw [Nat.add_sub_cancel, Nat.nth_count k₀_isTerm] at h1
  exact d_ne _ h1.symm

/-- The repaired claim with indices `6 n + 3` counted from 1, i.e. `[a_0; ...; a_(6n+2)]`. -/
theorem corbelli_repaired_false :
    ¬ ∀ n, 1 ≤ n → 2 * Nat.nth IsTerm (n - 1) = d (6 * n + 2) + 1 :=
  sequence_formula_false fun n => 6 * n + 2

end SecretaryExceptions

#print axioms SecretaryExceptions.k₀_isTerm
#print axioms SecretaryExceptions.d_ne
#print axioms SecretaryExceptions.printed_not_integer
#print axioms SecretaryExceptions.formula_false
#print axioms SecretaryExceptions.sequence_formula_false
#print axioms SecretaryExceptions.corbelli_repaired_false
