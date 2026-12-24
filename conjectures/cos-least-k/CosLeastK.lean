-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
OEIS A248359 (Kimberling, 2014): `a n` is the least `k` with `cos (π / k) + 1 / (k * n) > 1`.
Conjecture on the entry: `a (n + 1) - a n ∈ {4, 5}` for all `n ≥ 1`. Proved here.
-/

open Real

namespace CosLeastK

/-- OEIS A248359: least number `k` such that `cos (π / k) + 1 / (k * n) > 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ cos (π / k) + 1 / ((k : ℝ) * n) > 1}

/-- `h k = 1 / (k (1 - cos (π / k)))`; the defining condition is `n < h k`. -/
noncomputable def h (k : ℕ) : ℝ := 1 / ((k : ℝ) * (1 - cos (π / k)))

theorem one_sub_cos_pos {k : ℕ} (hk : 1 ≤ k) : 0 < 1 - cos (π / k) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : 0 < π / k := by positivity
  have hle : π / k ≤ π := div_le_self pi_pos.le hk'
  have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hle hx
  rw [cos_zero] at this
  linarith

theorem cond_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    cos (π / k) + 1 / ((k : ℝ) * n) > 1 ↔ (n : ℝ) < h k := by
  have hc := one_sub_cos_pos hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold h
  rw [lt_div_iff₀ (by positivity), gt_iff_lt, ← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]
  constructor <;> intro H <;> nlinarith

theorem A_lo : (0.2026 : ℝ) < 2 / π ^ 2 := by
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [pi_lt_d4, pi_gt_d4]

theorem A_hi : 2 / π ^ 2 < (0.2027 : ℝ) := by
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [pi_lt_d4, pi_gt_d4]

theorem h_lower {k : ℕ} (hk : 1 ≤ k) : 2 / π ^ 2 * k < h k := by
  have hc := one_sub_cos_pos hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : π / k ≠ 0 := by positivity
  have h1 := one_sub_sq_div_two_lt_cos hx
  unfold h
  rw [lt_div_iff₀ (by positivity)]
  have h2 : 1 - cos (π / k) < (π / k) ^ 2 / 2 := by linarith
  calc 2 / π ^ 2 * k * (k * (1 - cos (π / k)))
      < 2 / π ^ 2 * k * (k * ((π / k) ^ 2 / 2)) := by gcongr
    _ = 1 := by field_simp

theorem h_upper {k : ℕ} (hk : 4 ≤ k) : h k ≤ 2 / π ^ 2 * k + 0.23 / k := by
  have hc := one_sub_cos_pos (by omega : 1 ≤ k)
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk' : (0 : ℝ) < k := by linarith
  set x := π / k with hxdef
  have hx0 : 0 < x := by positivity
  have hxk : x * k = π := by rw [hxdef]; field_simp
  have hx1 : x ≤ 0.7854 := by
    rw [hxdef, div_le_iff₀ hk']; nlinarith [pi_lt_d4]
  have hb := (abs_le.mp (cos_bound (x := x) (by rw [abs_of_pos hx0]; linarith))).2
  rw [abs_of_pos hx0] at hb
  have h1 : x ^ 2 / 2 * (1 - 5 / 48 * x ^ 2) ≤ 1 - cos x := by nlinarith
  have hsq : x ^ 2 ≤ 0.61686 := by nlinarith
  have hk_eq : (k : ℝ) = π / x := by field_simp; linarith
  have hu : 0 < 1 - 5 / 48 * x ^ 2 := by nlinarith
  have hpos : 0 < (k : ℝ) * (x ^ 2 / 2 * (1 - 5 / 48 * x ^ 2)) := by positivity
  have hpi : π ^ 2 < 9.8697 := by nlinarith [pi_lt_d4, pi_gt_d4]
  calc h k ≤ 1 / ((k : ℝ) * (x ^ 2 / 2 * (1 - 5 / 48 * x ^ 2))) := by
        unfold h; rw [← hxdef]; gcongr
    _ ≤ 2 / π ^ 2 * k + 0.23 / k := by
        rw [div_le_iff₀ hpos]
        have e : (2 / π ^ 2 * k + 0.23 / k) * ((k : ℝ) * (x ^ 2 / 2 * (1 - 5 / 48 * x ^ 2)))
            = (1 + 0.115 * x ^ 2) * (1 - 5 / 48 * x ^ 2) := by
          rw [← hxk]; field_simp; ring
        rw [e]
        nlinarith [sq_nonneg x]

theorem h_small {k : ℕ} (hk : 1 ≤ k) (hk4 : k ≤ 4) : h k ≤ 1 := by
  have hpi := pi_pos
  interval_cases k
  · simp [h]; norm_num
  · simp [h]; norm_num
  · simp [h, cos_pi_div_three]; norm_num
  · refine (h_upper le_rfl).trans ?_
    have := A_hi
    push_cast; linarith

theorem a_spec {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ a n ∧ (n : ℝ) < h (a n) ∧ ∀ j, 1 ≤ j → j < a n → h j ≤ n := by
  have hne : {k : ℕ | 1 ≤ k ∧ cos (π / k) + 1 / ((k : ℝ) * n) > 1}.Nonempty := by
    refine ⟨5 * n, by omega, (cond_iff (by omega) hn).2 ?_⟩
    refine lt_trans ?_ (h_lower (by omega))
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := A_lo
    push_cast; nlinarith
  have hm : 1 ≤ a n ∧ _ := Nat.sInf_mem hne
  refine ⟨hm.1, (cond_iff hm.1 hn).1 hm.2, fun j hj hlt => ?_⟩
  by_contra hcon
  exact Nat.notMem_of_lt_sInf hlt ⟨hj, (cond_iff hj hn).2 (not_le.1 hcon)⟩

theorem step_lower {n : ℕ} (hn : 1 ≤ n) : a n + 4 ≤ a (n + 1) := by
  obtain ⟨h1, -, hmin⟩ := a_spec hn
  obtain ⟨h1', hlt, -⟩ := a_spec (n := n + 1) (by omega)
  by_contra hcon
  rcases Nat.lt_or_ge 4 (a (n + 1)) with hb | hs
  · obtain ⟨i, hi⟩ : ∃ i, a (n + 1) = i + 4 := ⟨a (n + 1) - 4, by omega⟩
    rw [hi] at hlt
    have h3 := hmin i (by omega) (by omega)
    have h4 := h_lower (by omega : 1 ≤ i)
    have h5 := h_upper (by omega : 4 ≤ i + 4)
    have h6 := A_hi
    have h7 : (0.23 : ℝ) / ((i + 4 : ℕ) : ℝ) ≤ 0.046 := by
      have : (5 : ℝ) ≤ ((i + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ i + 4)
      rw [div_le_iff₀ (by linarith)]; linarith
    push_cast at hlt h5 h7
    linarith
  · have := h_small h1' hs
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at hlt
    linarith

theorem step_upper {n : ℕ} (hn : 1 ≤ n) : a (n + 1) ≤ a n + 5 := by
  obtain ⟨h1, hlt, -⟩ := a_spec hn
  obtain ⟨-, -, hmin⟩ := a_spec (n := n + 1) (by omega)
  by_contra hcon
  have h3 := hmin (a n + 5) (by omega) (by omega)
  have h4 := h_lower (by omega : 1 ≤ a n + 5)
  have hA := A_lo
  have hA' := A_hi
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases Nat.lt_or_ge (a n) 4 with hs | hb
  · have := h_small h1 (by omega)
    linarith
  have h5 := h_upper hb
  have hk' : (4 : ℝ) ≤ a n := by exact_mod_cast hb
  push_cast at h3 h4
  rcases Nat.lt_or_ge (a n) (5 * n) with hs | hl
  · have hs' : (a n : ℝ) ≤ 5 * n - 1 := by
      have : a n + 1 ≤ 5 * n := hs
      have : ((a n + 1 : ℕ) : ℝ) ≤ ((5 * n : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    have h18 : (18 : ℝ) ≤ a n := by
      by_contra hc
      have hlt18 : a n < 18 := by
        by_contra h'; exact hc (by exact_mod_cast not_lt.1 h')
      have hd : (0.23 : ℝ) / (a n) ≤ 0.0575 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have : (a n : ℝ) < 18 := not_le.1 hc
      nlinarith
    have hd : (0.23 : ℝ) / (a n) ≤ 0.0128 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  · have hl' : 5 * (n : ℝ) ≤ a n := by exact_mod_cast hl
    nlinarith

/-- Kimberling's conjecture on A248359. -/
theorem kimberling_A248359 (n : ℕ) (hn : 1 ≤ n) :
    (a (n + 1) : ℤ) - a n ∈ ({4, 5} : Set ℤ) := by
  have h1 := step_lower hn
  have h2 := step_upper hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Sanity check against the entry: `a 1 = 5`. -/
theorem a_one : a 1 = 5 := by
  obtain ⟨h1, hlt, hmin⟩ := a_spec (n := 1) le_rfl
  apply le_antisymm
  · by_contra hc
    have h3 := hmin 5 (by norm_num) (by omega)
    have h4 := h_lower (by norm_num : 1 ≤ 5)
    have := A_lo
    push_cast at h3 h4
    linarith
  · by_contra hc
    have := h_small h1 (by omega)
    push_cast at hlt
    linarith

end CosLeastK

#print axioms CosLeastK.kimberling_A248359
#print axioms CosLeastK.a_one
