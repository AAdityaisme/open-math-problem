-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
OEIS A247971 and A247973 (Clark Kimberling, 2014): both sequences "appear" to have
a(n+1) - a(n) in {0,1} for n >= 2. This file proves both statements (in fact for n >= 1).

  v(1) = 0, v(2) = 1, v(n) = v(n-1)/(n-2) + v(n-2)
  A247971(n) = least k such that 4k/v(2k)^2 - Pi < 1/n
  A247973(n) = least k such that Pi - (4k+2)/v(2k+2)^2 < 1/n

Idea: the reciprocal of each error grows by at least 1 when k grows by 1.
-/
import Mathlib

open Filter Topology Real

namespace WallisLeastK

/-- Kimberling's `v`. The value at the unused index `0` is a dummy. -/
noncomputable def v : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => v (n + 2) / (n + 1) + v (n + 1)

/-- `v` satisfies the defining lines of the OEIS comment, word for word. -/
theorem v_spec : v 1 = 0 ∧ v 2 = 1 ∧
    ∀ n : ℕ, 3 ≤ n → v n = v (n - 1) / ((n : ℝ) - 2) + v (n - 2) := by
  refine ⟨by simp [v], by simp [v], fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : m + 3 - 1 = m + 2 := by omega
  have h2 : m + 3 - 2 = m + 1 := by omega
  rw [h1, h2, v]
  push_cast
  ring_nf

/-- The indices `k ≥ 1` with `4k/v(2k)^2 - π < 1/n`. -/
def S971 (n : ℕ) : Set ℕ := {k | 1 ≤ k ∧ 4 * (k : ℝ) / v (2 * k) ^ 2 - π < 1 / (n : ℝ)}

/-- The indices `k ≥ 1` with `π - (4k+2)/v(2k+2)^2 < 1/n`. -/
def S973 (n : ℕ) : Set ℕ :=
  {k | 1 ≤ k ∧ π - (4 * (k : ℝ) + 2) / v (2 * k + 2) ^ 2 < 1 / (n : ℝ)}

/-- OEIS A247971: least `k` such that `4k/v(2k)^2 - π < 1/n`. -/
noncomputable def A247971 (n : ℕ) : ℕ := sInf (S971 n)

/-- OEIS A247973: least `k` such that `π - (4k+2)/v(2k+2)^2 < 1/n`. -/
noncomputable def A247973 (n : ℕ) : ℕ := sInf (S973 n)

/-- `4k/v(2k)^2`, indexed from `k = 1`. -/
noncomputable def U (m : ℕ) : ℝ := 4 * ((m + 1 : ℕ) : ℝ) / v (2 * (m + 1)) ^ 2

/-- `(4k+2)/v(2k+2)^2`, indexed from `k = 1`. -/
noncomputable def L (m : ℕ) : ℝ := (4 * ((m + 1 : ℕ) : ℝ) + 2) / v (2 * (m + 1) + 2) ^ 2

theorem v_even (m : ℕ) : 0 < v (2 * m + 2) ∧ v (2 * m + 3) = v (2 * m + 2) := by
  induction m with
  | zero => simp [v]
  | succ m ih =>
    obtain ⟨hp, he⟩ := ih
    have h4 : v (2 * (m + 1) + 2) = v (2 * m + 3) / ((2 * m + 1 : ℕ) + 1) + v (2 * m + 2) := by
      rw [show 2 * (m + 1) + 2 = (2 * m + 1) + 3 by ring, v,
        show 2 * m + 1 + 2 = 2 * m + 3 by ring, show 2 * m + 1 + 1 = 2 * m + 2 by ring]
    have h5 : v (2 * (m + 1) + 3) =
        v (2 * (m + 1) + 2) / ((2 * m + 2 : ℕ) + 1) + v (2 * m + 3) := by
      rw [show 2 * (m + 1) + 3 = (2 * m + 2) + 3 by ring, v,
        show 2 * m + 2 + 2 = 2 * (m + 1) + 2 by ring, show 2 * m + 2 + 1 = 2 * m + 3 by ring]
    have hpos : 0 < v (2 * (m + 1) + 2) := by rw [h4, he]; positivity
    refine ⟨hpos, ?_⟩
    rw [h5, h4, he]
    push_cast
    field_simp
    ring

theorem v_step (m : ℕ) :
    v (2 * (m + 1) + 2) = v (2 * m + 2) * ((2 * m + 3) / (2 * m + 2)) := by
  rw [show 2 * (m + 1) + 2 = (2 * m + 1) + 3 by ring, v,
    show 2 * m + 1 + 2 = 2 * m + 3 by ring, show 2 * m + 1 + 1 = 2 * m + 2 by ring,
    (v_even m).2]
  push_cast
  field_simp
  ring

theorem L_eq (m : ℕ) : L m = U m * ((2 * m + 2) / (2 * m + 3)) := by
  have h := (v_even m).1.ne'
  rw [L, U, v_step, show 2 * (m + 1) = 2 * m + 2 by ring]
  push_cast
  field_simp
  ring

theorem U_step (m : ℕ) : U (m + 1) = U m * (4 * (m + 1) * (m + 2) / (2 * m + 3) ^ 2) := by
  have h := (v_even m).1.ne'
  rw [U, U, show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by ring, v_step,
    show 2 * (m + 1) = 2 * m + 2 by ring]
  push_cast
  field_simp
  ring

theorem L_step (m : ℕ) :
    L (m + 1) = L m * ((2 * m + 4) ^ 2 / ((2 * m + 3) * (2 * m + 5))) := by
  rw [L_eq, L_eq, U_step]
  push_cast
  field_simp
  ring

theorem U_pos (m : ℕ) : 0 < U m := by
  have h := (v_even m).1
  rw [U, show 2 * (m + 1) = 2 * m + 2 by ring]
  positivity

theorem L_pos (m : ℕ) : 0 < L m := by
  rw [L_eq]
  have := U_pos m
  positivity

theorem L_wallis (m : ℕ) : L m = 2 * Wallis.W (m + 1) := by
  induction m with
  | zero =>
    have : v 4 = 3 / 2 := by simp [v]; norm_num
    simp [L, Wallis.W, this]
    norm_num
  | succ m ih =>
    rw [L_step, ih, Wallis.W_succ (m + 1)]
    push_cast
    field_simp
    ring

theorem L_tendsto : Tendsto L atTop (𝓝 π) := by
  have h := (Wallis.tendsto_W_nhds_pi_div_two.comp (tendsto_add_atTop_nat 1)).const_mul 2
  rw [show 2 * (π / 2) = π by ring] at h
  exact h.congr fun m => (L_wallis m).symm

theorem tendsto_const_div (c d : ℝ) :
    Tendsto (fun m : ℕ => c / (8 * (m : ℝ) + d)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))

theorem U_tendsto : Tendsto U atTop (𝓝 π) := by
  have h := L_tendsto.mul ((tendsto_const_div 4 8).const_add 1)
  rw [add_zero, mul_one] at h
  refine h.congr fun m => ?_
  rw [L_eq]
  field_simp
  ring

/-- `U` decreases to `π`. -/
theorem pi_le_U (m : ℕ) : π ≤ U m := by
  refine (antitone_nat_of_succ_le fun m => ?_).le_of_tendsto U_tendsto m
  rw [U_step]
  refine mul_le_of_le_one_right (U_pos m).le ?_
  rw [div_le_one (by positivity)]
  nlinarith

/-- `L` increases to `π`. -/
theorem L_le_pi (m : ℕ) : L m ≤ π := by
  refine (monotone_nat_of_le_succ fun m => ?_).ge_of_tendsto L_tendsto m
  rw [L_step]
  refine le_mul_of_one_le_right (L_pos m).le ?_
  rw [one_le_div (by positivity)]
  nlinarith

/-- Sharp upper bound `4k/v(2k)^2 ≤ π (8k+1)/(8k-1)`, with `k = m + 1`. -/
theorem U_le (m : ℕ) : U m * ((8 * m + 7) / (8 * m + 9)) ≤ π := by
  have hm : Monotone fun m : ℕ => U m * ((8 * (m : ℝ) + 7) / (8 * m + 9)) := by
    refine monotone_nat_of_le_succ fun m => ?_
    rw [U_step, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (U_pos m).le
    push_cast
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    nlinarith
  refine hm.ge_of_tendsto ?_ m
  have h := U_tendsto.mul ((tendsto_const_div 2 9).const_sub 1)
  rw [sub_zero, mul_one] at h
  refine h.congr fun m => ?_
  field_simp
  ring

/-- Sharp lower bound `(4k+2)/v(2k+2)^2 ≥ π (8k+3)/(8k+5)`, with `k = m + 1`. -/
theorem le_L (m : ℕ) : π ≤ L m * ((8 * m + 13) / (8 * m + 11)) := by
  have hm : Antitone fun m : ℕ => L m * ((8 * (m : ℝ) + 13) / (8 * m + 11)) := by
    refine antitone_nat_of_succ_le fun m => ?_
    rw [L_step, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (L_pos m).le
    push_cast
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    nlinarith
  refine hm.le_of_tendsto ?_ m
  have h := L_tendsto.mul ((tendsto_const_div 2 11).const_add 1)
  rw [add_zero, mul_one] at h
  refine h.congr fun m => ?_
  field_simp
  ring

/-- One step in `k` lowers the first error `e` to `e'` with `e e' ≤ e - e'`. -/
theorem U_gap (m : ℕ) : (U m - π) * (U (m + 1) - π) ≤ U m - U (m + 1) := by
  have hp : π < 3.15 := pi_lt_d2
  have hq : 3.14 < π := pi_gt_d2
  have hU := pi_le_U m
  have hs := U_step m
  rcases m with _ | m
  · have h0 : U 0 = 4 := by simp [U, v]
    rw [h0] at hs ⊢
    norm_num at hs ⊢
    rw [hs]
    nlinarith
  have hd : U (m + 1) - U (m + 1 + 1) = U (m + 1) / (2 * m + 5) ^ 2 := by
    rw [hs]
    push_cast
    field_simp
    ring
  have h1 : U (m + 1) - π ≤ π * (2 / (8 * m + 15)) := by
    have h := U_le (m + 1)
    push_cast at h
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have h2 : U (m + 1 + 1) - π ≤ π * (2 / (8 * m + 23)) := by
    have h := U_le (m + 1 + 1)
    push_cast at h
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  calc (U (m + 1) - π) * (U (m + 1 + 1) - π)
      ≤ (π * (2 / (8 * m + 15))) * (π * (2 / (8 * m + 23))) :=
        mul_le_mul h1 h2 (sub_nonneg.2 (pi_le_U _)) (by positivity)
    _ = π * (π * 4 / ((8 * m + 15) * (8 * m + 23))) := by field_simp; ring
    _ ≤ π * (1 / (2 * m + 5) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ pi_pos.le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : π * (4 * (2 * (m : ℝ) + 5) ^ 2) ≤ 3.15 * (4 * (2 * (m : ℝ) + 5) ^ 2) :=
          mul_le_mul_of_nonneg_right hp.le (by positivity)
        nlinarith
    _ ≤ U (m + 1) / (2 * m + 5) ^ 2 := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hU (by positivity)
    _ = _ := hd.symm

/-- One step in `k` lowers the second error `e` to `e'` with `e e' ≤ e - e'`. -/
theorem L_gap (m : ℕ) : (π - L m) * (π - L (m + 1)) ≤ L (m + 1) - L m := by
  have hp : π < 3.15 := pi_lt_d2
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have hl := le_L m
  have hd : L (m + 1) - L m = L m / ((2 * m + 3) * (2 * m + 5)) := by
    rw [L_step]
    field_simp
    ring
  have h0 : π * ((8 * m + 11) / (8 * m + 13)) ≤ L m := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at hl
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have h1 : π - L m ≤ π * (2 / (8 * m + 13)) := by
    have : π * (2 / (8 * m + 13)) = π - π * ((8 * m + 11) / (8 * m + 13)) := by field_simp; ring
    linarith
  have h2 : π - L (m + 1) ≤ π * (2 / (8 * m + 21)) := by
    have h := le_L (m + 1)
    push_cast at h
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  calc (π - L m) * (π - L (m + 1))
      ≤ (π * (2 / (8 * m + 13))) * (π * (2 / (8 * m + 21))) :=
        mul_le_mul h1 h2 (sub_nonneg.2 (L_le_pi _)) (by positivity)
    _ = π * (π * 4 / ((8 * m + 13) * (8 * m + 21))) := by field_simp; ring
    _ ≤ π * ((8 * m + 11) / ((8 * m + 13) * ((2 * m + 3) * (2 * m + 5)))) := by
        refine mul_le_mul_of_nonneg_left ?_ pi_pos.le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : π * (4 * ((8 * (m : ℝ) + 13) * ((2 * m + 3) * (2 * m + 5)))) ≤
            3.15 * (4 * ((8 * (m : ℝ) + 13) * ((2 * m + 3) * (2 * m + 5)))) :=
          mul_le_mul_of_nonneg_right hp.le (by positivity)
        have h3 : 3.15 * (4 * ((2 * (m : ℝ) + 3) * (2 * m + 5))) ≤ (8 * m + 11) * (8 * m + 21) := by
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 8 * m + 13)]
    _ = π * ((8 * m + 11) / (8 * m + 13)) / ((2 * m + 3) * (2 * m + 5)) := by field_simp
    _ ≤ L m / ((2 * m + 3) * (2 * m + 5)) := div_le_div_of_nonneg_right h0 (by positivity)
    _ = _ := hd.symm

/-- If `e ≥ 0`, `e e' ≤ e - e'` and `e < 1/n`, then `e' < 1/(n+1)`. -/
theorem step_lt {e e' : ℝ} (he0 : 0 ≤ e) (h : e * e' ≤ e - e') {n : ℕ}
    (hn : 1 ≤ n) (hlt : e < 1 / (n : ℝ)) : e' < 1 / ((n + 1 : ℕ) : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hn'] at hlt
  rw [lt_div_iff₀ (by positivity)]
  push_cast
  have h1 : e' < 1 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right h hn'.le
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hlt)]

/-- Least-index sequences of an error whose reciprocal grows by at least 1 have steps in `{0,1}`. -/
theorem least_step {S : ℕ → Set ℕ} {e : ℕ → ℝ}
    (hS : ∀ n k, k ∈ S n ↔ 1 ≤ k ∧ e (k - 1) < 1 / (n : ℝ))
    (h0 : ∀ m, 0 ≤ e m) (hgap : ∀ m, e m * e (m + 1) ≤ e m - e (m + 1))
    (hlim : Tendsto e atTop (𝓝 0)) (n : ℕ) (hn : 1 ≤ n) :
    IsLeast (S n) (sInf (S n)) ∧
      (((sInf (S (n + 1)) : ℕ) : ℤ) - (sInf (S n) : ℕ) = 0 ∨
        ((sInf (S (n + 1)) : ℕ) : ℤ) - (sInf (S n) : ℕ) = 1) := by
  have hne : ∀ n : ℕ, 1 ≤ n → (S n).Nonempty := fun n hn => by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨m, hm⟩ := (hlim.eventually_lt_const (by positivity : (0 : ℝ) < 1 / n)).exists
    exact ⟨m + 1, (hS n _).2 ⟨by omega, hm⟩⟩
  have hmem := Nat.sInf_mem (hne n hn)
  have hmem' := Nat.sInf_mem (hne (n + 1) (by omega))
  have hle : sInf (S n) ≤ sInf (S (n + 1)) := by
    refine Nat.sInf_le ((hS n _).2 ⟨((hS _ _).1 hmem').1, ((hS _ _).1 hmem').2.trans_le ?_⟩)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact one_div_le_one_div_of_le hn' (by push_cast; linarith)
  have hge : sInf (S (n + 1)) ≤ sInf (S n) + 1 := by
    obtain ⟨h1, h2⟩ := (hS _ _).1 hmem
    refine Nat.sInf_le ((hS _ _).2 ⟨by omega, ?_⟩)
    have h3 := step_lt (h0 _) (hgap (sInf (S n) - 1)) hn h2
    rwa [show sInf (S n) - 1 + 1 = sInf (S n) + 1 - 1 by omega] at h3
  exact ⟨⟨hmem, fun k hk => Nat.sInf_le hk⟩, by omega⟩

theorem main971 (n : ℕ) (hn : 1 ≤ n) :
    IsLeast (S971 n) (A247971 n) ∧
      ((A247971 (n + 1) : ℤ) - A247971 n = 0 ∨ (A247971 (n + 1) : ℤ) - A247971 n = 1) := by
  refine least_step (e := fun m => U m - π) (fun n k => ?_) (fun m => sub_nonneg.2 (pi_le_U m))
    (fun m => by have := U_gap m; linarith) ?_ n hn
  · refine and_congr_right fun hk => ?_
    rw [U, Nat.sub_add_cancel hk]
  · simpa using U_tendsto.sub_const π

theorem main973 (n : ℕ) (hn : 1 ≤ n) :
    IsLeast (S973 n) (A247973 n) ∧
      ((A247973 (n + 1) : ℤ) - A247973 n = 0 ∨ (A247973 (n + 1) : ℤ) - A247973 n = 1) := by
  refine least_step (e := fun m => π - L m) (fun n k => ?_) (fun m => sub_nonneg.2 (L_le_pi m))
    (fun m => by have := L_gap m; linarith) ?_ n hn
  · refine and_congr_right fun hk => ?_
    rw [L, Nat.sub_add_cancel hk]
  · simpa using L_tendsto.const_sub π

/-- `A247971 n` is a genuine least element: the set in its definition is never empty. -/
theorem A247971_isLeast (n : ℕ) (hn : 1 ≤ n) : IsLeast (S971 n) (A247971 n) := (main971 n hn).1

/-- `A247973 n` is a genuine least element: the set in its definition is never empty. -/
theorem A247973_isLeast (n : ℕ) (hn : 1 ≤ n) : IsLeast (S973 n) (A247973 n) := (main973 n hn).1

/-- Kimberling's conjecture on A247971: `a(n+1) - a(n)` is in `{0,1}` for `n ≥ 2`. -/
theorem A247971_conjecture (n : ℕ) (hn : 2 ≤ n) :
    (A247971 (n + 1) : ℤ) - A247971 n ∈ ({0, 1} : Set ℤ) := by
  simpa using (main971 n (by omega)).2

/-- Kimberling's conjecture on A247973: `a(n+1) - a(n)` is in `{0,1}` for `n ≥ 2`. -/
theorem A247973_conjecture (n : ℕ) (hn : 2 ≤ n) :
    (A247973 (n + 1) : ℤ) - A247973 n ∈ ({0, 1} : Set ℤ) := by
  simpa using (main973 n (by omega)).2

/-- Check against the OEIS data: `A247971(1) = 1`. -/
theorem A247971_one : A247971 1 = 1 := by
  have h : 1 ∈ S971 1 := by
    refine ⟨le_rfl, ?_⟩
    have := pi_gt_three
    simp [v]
    linarith
  exact le_antisymm (Nat.sInf_le h) (A247971_isLeast 1 le_rfl).1.1

/-- Check against the OEIS data: `A247973(1) = 1`. -/
theorem A247973_one : A247973 1 = 1 := by
  have h : 1 ∈ S973 1 := by
    refine ⟨le_rfl, ?_⟩
    have := pi_lt_d2
    have hv : v 4 = 3 / 2 := by simp [v]; norm_num
    norm_num [hv]
    linarith
  exact le_antisymm (Nat.sInf_le h) (A247973_isLeast 1 le_rfl).1.1

end WallisLeastK

#print axioms WallisLeastK.A247971_conjecture
#print axioms WallisLeastK.A247973_conjecture
#print axioms WallisLeastK.A247971_isLeast
#print axioms WallisLeastK.A247973_isLeast
#print axioms WallisLeastK.v_spec
