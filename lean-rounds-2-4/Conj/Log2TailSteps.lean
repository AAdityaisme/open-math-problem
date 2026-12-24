-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
OEIS A247983 (Kimberling, 2014): `a n` is the least `k` with `log 2 - ∑_{h=1..k} 1/(h 2^h) < 1/2^n`.
Question on A083706 (`2^(j+1) + j - 1`, offset 0): is `a (n+1) = a n` iff `n` is in A083706? Proved: yes.
-/

open Real Filter Topology

namespace Log2TailSteps

/-- Remainder `log 2 - ∑_{h=1..k} 1/(h 2^h)`. -/
noncomputable def w (k : ℕ) : ℝ := log 2 - ∑ h ∈ Finset.Icc 1 k, 1 / ((h : ℝ) * 2 ^ h)

/-- OEIS A247983: least number `k` such that `log 2 - ∑_{h=1..k} 1/(h 2^h) < 1/2^n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ w k < 1 / 2 ^ n}

theorem w_succ (k : ℕ) : w (k + 1) = w k - 1 / (((k : ℝ) + 1) * 2 ^ (k + 1)) := by
  unfold w
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast
  ring

theorem w_tendsto : Tendsto w atTop (𝓝 0) := by
  have h := hasSum_pow_div_log_of_abs_lt_one (x := (1 / 2 : ℝ)) (by rw [abs_of_pos] <;> norm_num)
  have e : -log (1 - 1 / 2 : ℝ) = log 2 := by
    rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, log_inv, neg_neg]
  rw [e] at h
  have h2 := h.tendsto_sum_nat
  have h3 : ∀ k : ℕ, ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)
      = ∑ h ∈ Finset.Icc 1 k, 1 / ((h : ℝ) * 2 ^ h) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
      push_cast
      rw [one_div_pow]
      field_simp
  simp only [h3] at h2
  have h4 := (tendsto_const_nhds (x := log 2)).sub h2
  rw [sub_self] at h4
  exact h4

theorem pos_of_anti {f : ℕ → ℝ} (hf : ∀ k, f (k + 1) < f k) (h0 : Tendsto f atTop (𝓝 0)) (k : ℕ) :
    0 < f k :=
  ((strictAnti_nat_of_succ_lt hf).antitone.le_of_tendsto h0 (k + 1)).trans_lt (hf k)

theorem aux_tendsto (c : ℝ) (hc : 1 ≤ c) :
    Tendsto (fun k : ℕ => 1 / (((k : ℝ) + c) * 2 ^ k)) atTop (𝓝 0) := by
  have hg : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) hg
  rw [one_div_pow]
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  apply one_div_le_one_div_of_le (by positivity)
  exact le_mul_of_one_le_left (by positivity) (by linarith)

theorem w_gt (k : ℕ) : 1 / (((k : ℝ) + 2) * 2 ^ k) < w k := by
  have := pos_of_anti (f := fun k : ℕ => w k - 1 / (((k : ℝ) + 2) * 2 ^ k)) (fun k => ?_) ?_ k
  · linarith
  · have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have key : 1 / (((k : ℝ) + 2) * 2 ^ k) - 1 / (((k : ℝ) + 1 + 2) * 2 ^ (k + 1))
        < 1 / (((k : ℝ) + 1) * 2 ^ (k + 1)) := by
      rw [← sub_pos]
      have : 1 / (((k : ℝ) + 1) * 2 ^ (k + 1)) - (1 / (((k : ℝ) + 2) * 2 ^ k)
          - 1 / (((k : ℝ) + 1 + 2) * 2 ^ (k + 1)))
          = 2 / (((k : ℝ) + 1) * (k + 2) * (k + 1 + 2) * 2 ^ (k + 1)) := by
        rw [pow_succ]; field_simp; ring
      rw [this]; positivity
    simp only [w_succ]
    push_cast
    linarith
  · simpa using w_tendsto.sub (aux_tendsto 2 (by norm_num))

theorem w_lt (k : ℕ) : w k < 1 / (((k : ℝ) + 1) * 2 ^ k) := by
  have := pos_of_anti (f := fun k : ℕ => 1 / (((k : ℝ) + 1) * 2 ^ k) - w k) (fun k => ?_) ?_ k
  · linarith
  · have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have key : 1 / (((k : ℝ) + 1) * 2 ^ (k + 1))
        < 1 / (((k : ℝ) + 1) * 2 ^ k) - 1 / (((k : ℝ) + 1 + 1) * 2 ^ (k + 1)) := by
      rw [← sub_pos]
      have : 1 / (((k : ℝ) + 1) * 2 ^ k) - 1 / (((k : ℝ) + 1 + 1) * 2 ^ (k + 1))
          - 1 / (((k : ℝ) + 1) * 2 ^ (k + 1))
          = 1 / (((k : ℝ) + 1) * (k + 1 + 1) * 2 ^ (k + 1)) := by
        rw [pow_succ]; field_simp; ring
      rw [this]; positivity
    simp only [w_succ]
    push_cast
    linarith
  · simpa using (aux_tendsto 1 le_rfl).sub w_tendsto

/-- The defining inequality is the integer inequality `2^n ≤ (k+1) 2^k`. -/
theorem cond_iff (k n : ℕ) : w k < 1 / 2 ^ n ↔ 2 ^ n ≤ (k + 1) * 2 ^ k := by
  constructor
  · intro h
    by_contra hc
    rw [not_le] at hc
    have hkn : k < n := by
      by_contra hc'
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.1 hc')
      nlinarith [Nat.zero_le (k * 2 ^ k)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hkn
    have h1 : k + 2 ≤ 2 ^ (m + 1) := by
      have : (k + 1) * 2 ^ k < 2 ^ (m + 1) * 2 ^ k := by rw [← pow_add]; convert hc using 2; ring
      exact Nat.lt_of_mul_lt_mul_right this
    have h2 : (k + 2) * 2 ^ k ≤ 2 ^ (k + m + 1) := by
      calc (k + 2) * 2 ^ k ≤ 2 ^ (m + 1) * 2 ^ k := Nat.mul_le_mul_right _ h1
        _ = 2 ^ (k + m + 1) := by ring
    have h3 : ((k : ℝ) + 2) * 2 ^ k ≤ 2 ^ (k + m + 1) := by exact_mod_cast h2
    have := one_div_le_one_div_of_le (by positivity) h3
    linarith [w_gt k]
  · intro h
    have h3 : (2 : ℝ) ^ n ≤ ((k : ℝ) + 1) * 2 ^ k := by exact_mod_cast h
    exact (w_lt k).trans_le (one_div_le_one_div_of_le (by positivity) h3)

theorem a_spec {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ a n ∧ 2 ^ n ≤ (a n + 1) * 2 ^ a n ∧ ∀ j, 1 ≤ j → j < a n → (j + 1) * 2 ^ j < 2 ^ n := by
  have hne : {k : ℕ | 1 ≤ k ∧ w k < 1 / 2 ^ n}.Nonempty :=
    ⟨n, hn, (cond_iff n n).2 (Nat.le_mul_of_pos_left _ (by omega))⟩
  have hm : 1 ≤ a n ∧ _ := Nat.sInf_mem hne
  refine ⟨hm.1, (cond_iff _ _).1 hm.2, fun j hj hlt => ?_⟩
  by_contra hcon
  exact Nat.notMem_of_lt_sInf hlt ⟨hj, (cond_iff _ _).2 (not_lt.1 hcon)⟩

theorem mono {i j : ℕ} (h : i ≤ j) : (i + 1) * 2 ^ i ≤ (j + 1) * 2 ^ j :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) h)

theorem a_eq_iff {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    a n = k ↔ k * 2 ^ (k - 1) < 2 ^ n ∧ 2 ^ n ≤ (k + 1) * 2 ^ k := by
  obtain ⟨h1, h2, h3⟩ := a_spec hn
  constructor
  · rintro rfl
    refine ⟨?_, h2⟩
    have := h3 (a n - 1) (by omega) (by omega)
    rwa [Nat.sub_add_cancel h1] at this
  · rintro ⟨h4, h5⟩
    apply le_antisymm
    · by_contra hc
      exact absurd (h3 k (by omega) (by omega)) (by omega)
    · by_contra hc
      have := mono (by omega : a n ≤ k - 1)
      rw [Nat.sub_add_cancel (by omega)] at this
      omega

/-- Kimberling's question on A083706 (garbled on A247983): the repeats of A247983 occur
exactly at the terms `2^(j+1) + j - 1` of A083706. -/
theorem kimberling_A247983 (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = a n ↔ ∃ j : ℕ, n = 2 ^ (j + 1) + j - 1 := by
  constructor
  · intro h
    obtain ⟨h1, -, h3⟩ := a_spec hn
    obtain ⟨-, h2, -⟩ := a_spec (n := n + 1) (by omega)
    rw [h] at h2
    set k := a n with hk
    have hle : (k + 1) * 2 ^ k ≤ 2 ^ (n + 1) := by
      rcases Nat.lt_or_ge k 2 with hs | hs
      · have : k = 1 := by omega
        rw [this]
        calc (1 + 1) * 2 ^ 1 = 2 ^ (1 + 1) := by norm_num
          _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      · have h4 := h3 (k - 1) (by omega) (by omega)
        rw [Nat.sub_add_cancel h1] at h4
        have hkn : k ≤ n := by
          by_contra hc
          have h5 : 2 ^ n ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          nlinarith [Nat.one_le_two_pow (n := k - 1)]
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkn
        have h6 : k < 2 ^ (m + 1) := by
          have : k * 2 ^ (k - 1) < 2 ^ (m + 1) * 2 ^ (k - 1) := by
            rw [← pow_add, show m + 1 + (k - 1) = n by omega]; exact h4
          exact Nat.lt_of_mul_lt_mul_right this
        calc (k + 1) * 2 ^ k ≤ 2 ^ (m + 1) * 2 ^ k := Nat.mul_le_mul_right _ h6
          _ = 2 ^ (n + 1) := by rw [hm]; ring
    have heq := le_antisymm h2 hle
    have hkn : k ≤ n + 1 := by
      by_contra hc
      have h5 : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith [Nat.one_le_two_pow (n := k)]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hkn
    have h7 : 2 ^ m = k + 1 := by
      have : 2 ^ m * 2 ^ k = (k + 1) * 2 ^ k := by rw [← heq, hm]; ring
      exact Nat.eq_of_mul_eq_mul_right (by positivity) this
    have hm0 : m ≠ 0 := by rintro rfl; simp at h7; omega
    refine ⟨m - 1, ?_⟩
    rw [Nat.sub_add_cancel (by omega), h7]
    omega
  · rintro ⟨j, hj⟩
    have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hj2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have hn1 : n = 1 := by simpa using hj
      subst hn1
      have key : ∀ m, 1 ≤ m → m ≤ 2 → a m = 1 := by
        intro m hm hm2
        obtain ⟨h1, -, h3⟩ := a_spec hm
        by_contra hc
        have h4 := h3 1 le_rfl (by omega)
        have : 2 ^ m ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hm2
        omega
      rw [key _ (by norm_num) (by norm_num), key _ le_rfl (by norm_num)]
    · have hp2 : 2 ≤ 2 ^ j := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj0
      obtain ⟨k, hk⟩ : ∃ k, 2 ^ (j + 1) = k + 1 := ⟨2 ^ (j + 1) - 1, by omega⟩
      have hk2 : 2 ≤ k := by omega
      have hnk : n = (k - 1) + (j + 1) := by omega
      have e1 : 2 ^ n = (k + 1) * 2 ^ (k - 1) := by rw [hnk, pow_add, hk]; ring
      have e2 : 2 ^ (n + 1) = (k + 1) * 2 ^ k := by
        rw [show n + 1 = k + (j + 1) by omega, pow_add, hk]; ring
      have hpk : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      have hkk : 2 ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [(a_eq_iff (by omega) hk2).2 ⟨by rw [e2, hkk]; nlinarith, e2.le⟩,
        (a_eq_iff hn hk2).2 ⟨by rw [e1]; nlinarith, by rw [e1, hkk]; nlinarith⟩]

end Log2TailSteps

#print axioms Log2TailSteps.kimberling_A247983
