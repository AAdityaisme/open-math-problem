/-
Copyright 2026 The crx-erdos-881 Authors.
SPDX-License-Identifier: Apache-2.0

Adapted for general `w ≥ 5` from `Erdos881/Core17.lean`, `Erdos881/Core_BEL.lean`,
and Appendix `rem:const` of `lower-orders-proof.tex`.
-/
module

public import Mathlib

/-!
# Parameters, levels, forbidden sums, and numerical inequalities for `w ≥ 5`

This module formalizes the general-`w` (`5 ≤ w`) parameters, level functions (`lo`, `hi`, `nu`, `K`),
the forbidden-sum predicate `FF`, `oldU`, and all numerical inequalities from Appendix `rem:const`
used in `Phase`, `Level`, and `Run` (`(N1)`–`(N6)`, `(St1)(i)–(ii)`, step `(a)`, and `E`/`J` bounds).
-/

@[expose] public section

open Finset

namespace Erdos881Low.Five

/-! ## Parameters and levels -/

def beta : ℕ := 10

def theta : ℕ := 11

def gamma (w : ℕ) : ℕ := 10 * w - 2

def Lambda (w : ℕ) : ℕ := 2 ^ gamma w

def D_E (w : ℕ) : ℕ := 2 ^ Nat.clog 2 (8 * w)

def M_Q (w : ℕ) : ℕ := 2 ^ (Nat.clog 2 (8 * w) - 1)

def D_mul (w : ℕ) : ℕ := max 64 (2 * w + 4)

def c_star (w : ℕ) : ℕ := D_E w * Lambda w

def A1 (w : ℕ) : ℕ := w * (gamma w + 1)

def A2 (w : ℕ) : ℕ := 2 * A1 w

def i0 (w : ℕ) : ℕ := 3 * w ^ 2 + 8 * w + 20

def C1 (w : ℕ) : ℕ := 2 ^ i0 w

def lo (w i : ℕ) : ℕ := (Lambda w) ^ i

def hi (w i : ℕ) : ℕ := lo w (i + 1)

def nu (i : ℕ) : ℕ := 2 ^ i

def K (i : ℕ) : ℕ := 2 ^ (beta * i)

def E_param (w i : ℕ) : ℕ := lo w i / D_E w

/-- The set `Old ∪ Q • X`. -/
def oldU (Q : ℕ) (Old X : Finset ℕ) : Finset ℕ := Old ∪ X.image (Q * ·)

/-- Definition `def:ff`: no nonempty multiset of `< w` elements of `G` sums into `T`,
and no multiset of `w` elements of `G` sums into `H`. -/
def FF (w : ℕ) (H T G : Finset ℕ) : Prop :=
  ∀ s : Multiset ℕ, (∀ x ∈ s, x ∈ G) →
    (s ≠ 0 → s.card < w → s.sum ∉ T) ∧ (s.card = w → s.sum ∉ H)

/-! ## Basic algebraic identities and monotonicity -/

lemma gamma_add_one {w : ℕ} (hw : 1 ≤ w) : gamma w + 1 = 10 * w - 1 := by
  unfold gamma
  omega

lemma A1_eq {w : ℕ} (hw : 1 ≤ w) : A1 w = w * (10 * w - 1) := by
  unfold A1
  rw [gamma_add_one hw]

lemma lo_eq_pow (w i : ℕ) : lo w i = 2 ^ (gamma w * i) := by
  unfold lo Lambda
  rw [← pow_mul]

lemma hi_eq_Lambda_lo (w i : ℕ) : hi w i = Lambda w * lo w i := by
  unfold hi lo
  rw [pow_succ']

lemma hi_eq_pow (w i : ℕ) : hi w i = 2 ^ (gamma w * (i + 1)) := by
  unfold hi lo Lambda
  rw [← pow_mul]

lemma lo_mono {w i j : ℕ} (hij : i ≤ j) : lo w i ≤ lo w j := by
  unfold lo Lambda
  exact Nat.pow_le_pow_right (by positivity) hij

lemma hi_mono {w i j : ℕ} (hij : i ≤ j) : hi w i ≤ hi w j := by
  rw [hi_eq_Lambda_lo, hi_eq_Lambda_lo]
  exact Nat.mul_le_mul_left _ (lo_mono hij)

lemma K_eq_nu_pow (i : ℕ) : K i = (nu i) ^ 10 := by
  unfold K beta nu
  rw [← pow_mul, mul_comm, pow_mul]

lemma K_eq_1024_pow (i : ℕ) : K i = 1024 ^ i := by
  unfold K beta
  rw [pow_mul]
  norm_num

lemma nu_pow_11_eq_2048_pow (i : ℕ) : (nu i) ^ 11 = 2048 ^ i := by
  unfold nu
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma K_pos (i : ℕ) : 0 < K i := by
  unfold K
  positivity

lemma nu_pos (i : ℕ) : 0 < nu i := by
  unfold nu
  positivity

lemma C1_le_nu_iff (w i : ℕ) : C1 w ≤ nu i ↔ i0 w ≤ i := by
  unfold C1 nu
  exact Nat.pow_le_pow_iff_right (by norm_num)

lemma i0_le_of_C1_mul {w i σ : ℕ} (h : C1 w * (σ + 1) ≤ nu i) : i0 w ≤ i :=
  (C1_le_nu_iff w i).mp ((Nat.le_mul_of_pos_right (C1 w) (Nat.succ_pos σ)).trans h)

lemma oldU_union (Q : ℕ) (Old X Y : Finset ℕ) :
    oldU Q Old (X ∪ Y) = oldU Q (oldU Q Old X) Y := by
  simp [oldU, image_union, union_assoc]

lemma card_oldU_le (Q : ℕ) (Old X : Finset ℕ) : #(oldU Q Old X) ≤ #Old + #X := by
  unfold oldU
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

lemma FF_empty_G {w : ℕ} (hw : 1 ≤ w) (H T : Finset ℕ) : FF w H T ∅ := by
  intro s hs
  have hs0 : s = 0 := Multiset.eq_zero_of_forall_notMem fun x hx => by simpa using hs x hx
  subst hs0
  exact ⟨fun h => absurd rfl h, fun h => by simp at h; omega⟩

/-! ## Elementary power bounds and `D_E`, `M_Q` -/

lemma lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h2 : n + 1 ≤ 2 * n := by omega
      have h3 : 2 * n < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      rw [← pow_succ'] at h3
      exact lt_of_le_of_lt h2 h3

lemma clog_8w_pos {w : ℕ} (hw : 1 ≤ w) : 0 < Nat.clog 2 (8 * w) :=
  Nat.clog_pos (by norm_num) (by omega)

lemma D_E_eq_two_mul_M_Q {w : ℕ} (hw : 1 ≤ w) : D_E w = 2 * M_Q w := by
  unfold D_E M_Q
  have hpos := clog_8w_pos hw
  rw [← pow_succ', Nat.sub_add_cancel hpos]

lemma M_Q_pos {w : ℕ} : 0 < M_Q w := by
  unfold M_Q
  positivity

lemma D_E_pos {w : ℕ} : 0 < D_E w := by
  unfold D_E
  positivity

lemma eight_w_le_D_E {w : ℕ} : 8 * w ≤ D_E w := by
  unfold D_E
  exact Nat.le_pow_clog (by norm_num) (8 * w)

lemma M_Q_lt_eight_w {w : ℕ} (hw : 1 ≤ w) : M_Q w < 8 * w := by
  unfold M_Q
  by_contra h
  push Not at h
  have h1 : Nat.clog 2 (8 * w) ≤ Nat.clog 2 (8 * w) - 1 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr h
  have hpos := clog_8w_pos hw
  omega

lemma D_E_lt_sixteen_w {w : ℕ} (hw : 1 ≤ w) : D_E w < 16 * w := by
  rw [D_E_eq_two_mul_M_Q hw]
  have := M_Q_lt_eight_w hw
  omega

lemma four_w_le_M_Q {w : ℕ} (hw : 1 ≤ w) : 4 * w ≤ M_Q w := by
  have h1 := eight_w_le_D_E (w := w)
  rw [D_E_eq_two_mul_M_Q hw] at h1
  omega

lemma D_E_lt_two_pow_w_add_4 {w : ℕ} (hw : 1 ≤ w) : D_E w < 2 ^ (w + 4) := by
  have h1 := D_E_lt_sixteen_w hw
  have h2 := lt_two_pow w
  have h3 : 16 * w < 16 * 2 ^ w := Nat.mul_lt_mul_of_pos_left h2 (by norm_num)
  have h4 : 16 * 2 ^ w = 2 ^ (w + 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, add_comm]
  omega

lemma clog_8w_lt_w_add_4 {w : ℕ} (hw : 1 ≤ w) : Nat.clog 2 (8 * w) < w + 4 := by
  have h1 := D_E_lt_two_pow_w_add_4 hw
  unfold D_E at h1
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1

/-! ## Concrete values at `w = 4` -/

lemma D_E_four : D_E 4 = 32 := by
  unfold D_E
  rw [show 8 * 4 = 2 ^ 5 by norm_num, Nat.clog_pow 2 5 (by norm_num)]
  norm_num

lemma M_Q_four : M_Q 4 = 16 := by
  unfold M_Q
  rw [show 8 * 4 = 2 ^ 5 by norm_num, Nat.clog_pow 2 5 (by norm_num)]
  norm_num

lemma lo_four (i : ℕ) : lo 4 i = 2 ^ (38 * i) := lo_eq_pow 4 i

lemma hi_four (i : ℕ) : hi 4 i = 2 ^ (38 * i + 38) := by
  rw [hi_eq_pow]
  congr 1

lemma A1_four : A1 4 = 156 := rfl

lemma i0_four : i0 4 = 100 := rfl

lemma C1_four : C1 4 = 2 ^ 100 := rfl

lemma K_eq_two_pow (i : ℕ) : K i = 2 ^ (10 * i) := rfl

lemma E_param_four {i : ℕ} (hi_pos : 1 ≤ i) : E_param 4 i = 2 ^ (38 * i - 5) := by
  unfold E_param
  rw [lo_four, D_E_four, show (32 : ℕ) = 2 ^ 5 by norm_num, Nat.pow_div (by omega) (by norm_num)]

lemma sigma_le_of_C1 {i σ : ℕ} (hC : C1 4 * (σ + 1) ≤ nu i) :
    100 ≤ i ∧ σ + 1 ≤ 2 ^ (i - 100) := by
  have hi : 100 ≤ i := by
    have := i0_le_of_C1_mul hC
    rwa [i0_four] at this
  refine ⟨hi, ?_⟩
  rw [C1_four, nu, show i = 100 + (i - 100) by omega, pow_add] at hC
  exact Nat.le_of_mul_le_mul_left hC (by positivity)

lemma D_E_dvd_lo {w i : ℕ} (hw : w = 4) (hi_pos : 1 ≤ i) : D_E w ∣ lo w i := by
  subst hw
  rw [D_E_four, lo_four, show (32 : ℕ) = 2 ^ 5 by norm_num]
  exact Nat.pow_dvd_pow 2 (by omega)

lemma D_E_mul_E_param {w i : ℕ} (hw : w = 4) (hi_pos : 1 ≤ i) :
    D_E w * E_param w i = lo w i :=
  Nat.mul_div_cancel' (D_E_dvd_lo hw hi_pos)

lemma E_param_pos {w i : ℕ} (hw : w = 4) (hi_pos : 1 ≤ i) : 0 < E_param w i := by
  subst hw
  rw [E_param_four hi_pos]
  positivity

lemma C1_le_lo {w i : ℕ} (hw : w = 4) (hi_ge : i0 w ≤ i) :
    C1 w ≤ lo w i := by
  subst hw
  rw [C1_four, lo_four]
  rw [i0_four] at hi_ge
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma E_param_gt_512 {w i : ℕ} (hw : w = 4) (hi_ge : i0 w ≤ i) : 512 < E_param w i := by
  subst hw
  rw [i0_four] at hi_ge
  rw [E_param_four (by omega), show (512 : ℕ) = 2 ^ 9 by norm_num]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

lemma N_gt_512 {w i : ℕ} (hw : w = 4) (hi_ge : i0 w ≤ i) : 512 < (K i) ^ (w - 1) := by
  subst hw
  rw [i0_four] at hi_ge
  rw [K_eq_two_pow, ← pow_mul, show (512 : ℕ) = 2 ^ 9 by norm_num]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

lemma four_w_E_add_two_E_le_hi {w i : ℕ} (hw : w = 4) (hi_ge : i0 w ≤ i) :
    4 * w * E_param w i + 2 * E_param w i ≤ hi w i := by
  have hi_pos : 1 ≤ i := by unfold i0 at hi_ge; omega
  have hDE_mul := D_E_mul_E_param hw hi_pos
  have h8w : 8 * w ≤ D_E w := eight_w_le_D_E
  have hlo : 4 * w * E_param w i + 2 * E_param w i ≤ lo w i := by
    have h1 : 4 * w + 2 ≤ 8 * w := by omega
    calc 4 * w * E_param w i + 2 * E_param w i
        = (4 * w + 2) * E_param w i := by ring
      _ ≤ D_E w * E_param w i := Nat.mul_le_mul_right _ (h1.trans h8w)
      _ = lo w i := hDE_mul
  have hlam : 1 ≤ Lambda w := by unfold Lambda; exact Nat.one_le_pow _ _ (by norm_num)
  rw [hi_eq_Lambda_lo]
  exact hlo.trans (Nat.le_mul_of_pos_left (lo w i) hlam)

lemma two_mul_E_le_hi_sub_4wE {w i : ℕ} (hw : w = 4) (hi_ge : i0 w ≤ i) :
    2 * E_param w i ≤ hi w i - 4 * w * E_param w i := by
  have h := four_w_E_add_two_E_le_hi hw hi_ge
  omega

lemma four_le_hi_sub_4wE {w i : ℕ} (hw : w = 4) (hi_ge : i0 w ≤ i) :
    4 ≤ hi w i - 4 * w * E_param w i := by
  have h1 := two_mul_E_le_hi_sub_4wE hw hi_ge
  have h2 := E_param_gt_512 hw hi_ge
  omega

/-! ## Appendix `rem:const` inequalities at `w = 4` -/

/-- `(N1)` at `w = 4` (event `P_c`): the defect-witness count is small. -/
theorem ineq_Nc {w i σ o p : ℕ} (hw : w = 4) (hC : C1 w * (σ + 1) ≤ nu i)
    (ho : o ≤ (nu i) ^ 11) (hp : p ≤ σ) :
    32 * (nu i * (w * (K i) ^ w * (o + 4 * (o + w * K i + 1) ^ 3 * (1 + p)))) ≤
      E_param w i * E_param w i := by
  subst hw
  obtain ⟨hi, hσ⟩ := sigma_le_of_C1 hC
  rw [E_param_four (by omega), K_eq_two_pow, ← sq]
  rw [nu, ← pow_mul] at ho
  have hK : 4 * 2 ^ (10 * i) + 1 ≤ 2 ^ (i * 11) := by
    have h1 : 2 ^ (i * 11) = 2 ^ i * 2 ^ (10 * i) := by rw [← pow_add]; congr 1; ring
    have h2 : 8 ≤ 2 ^ i := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hi)
    have h3 : 1 ≤ 2 ^ (10 * i) := Nat.one_le_two_pow
    rw [h1]
    nlinarith
  have hX : o + 4 * 2 ^ (10 * i) + 1 ≤ 2 ^ (11 * i + 1) := by
    rw [pow_succ, show 11 * i = i * 11 by ring]
    omega
  have hX1 : 1 ≤ o + 4 * 2 ^ (10 * i) + 1 := by omega
  have hX3 : o ≤ (o + 4 * 2 ^ (10 * i) + 1) ^ 3 :=
    (by omega : o ≤ o + 4 * 2 ^ (10 * i) + 1).trans (Nat.le_self_pow (by norm_num) _)
  have hinner : o + 4 * (o + 4 * 2 ^ (10 * i) + 1) ^ 3 * (1 + p) ≤
      8 * (2 ^ (11 * i + 1)) ^ 3 * 2 ^ (i - 100) := by
    have h1 : 1 + p ≤ 2 ^ (i - 100) := by omega
    have h2 : (o + 4 * 2 ^ (10 * i) + 1) ^ 3 ≤ (2 ^ (11 * i + 1)) ^ 3 := Nat.pow_le_pow_left hX 3
    have h3 : 1 ≤ 1 + p := by omega
    calc o + 4 * (o + 4 * 2 ^ (10 * i) + 1) ^ 3 * (1 + p)
        ≤ (o + 4 * 2 ^ (10 * i) + 1) ^ 3 * (1 + p) +
            4 * (o + 4 * 2 ^ (10 * i) + 1) ^ 3 * (1 + p) :=
          Nat.add_le_add_right (hX3.trans (Nat.le_mul_of_pos_right _ (by omega))) _
      _ = 5 * ((o + 4 * 2 ^ (10 * i) + 1) ^ 3 * (1 + p)) := by ring
      _ ≤ 8 * ((2 ^ (11 * i + 1)) ^ 3 * 2 ^ (i - 100)) := by gcongr; omega
      _ = 8 * (2 ^ (11 * i + 1)) ^ 3 * 2 ^ (i - 100) := by ring
  calc 32 * (nu i * (4 * (2 ^ (10 * i)) ^ 4 *
        (o + 4 * (o + 4 * 2 ^ (10 * i) + 1) ^ 3 * (1 + p))))
      ≤ 32 * (2 ^ i * (4 * (2 ^ (10 * i)) ^ 4 *
          (8 * (2 ^ (11 * i + 1)) ^ 3 * 2 ^ (i - 100)))) := by
        rw [nu]
        gcongr
    _ = 2 ^ (5 + i + 2 + 10 * i * 4 + 3 + (11 * i + 1) * 3 + (i - 100)) := by
        simp only [← pow_mul]
        ring_nf
    _ ≤ (2 ^ (38 * i - 5)) ^ 2 := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `(N2)`: `32 * (K i)^(w - 1) ≤ E_param w i`. -/
theorem ineq_N2 {w i : ℕ} (hw : w = 4) (hi_ge : i0 w ≤ i) :
    32 * (K i) ^ (w - 1) ≤ E_param w i := by
  subst hw
  rw [i0_four] at hi_ge
  rw [E_param_four (by omega), K_eq_two_pow, show (32 : ℕ) = 2 ^ 5 by norm_num,
    show 4 - 1 = 3 by rfl, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `(N3)`. -/
theorem ineq_N3 {w i c : ℕ} (hw : w = 4) (hi_ge : i0 w ≤ i)
    (hc : c ≤ 2 * E_param w i / 1024 + 1) :
    128 * ((K i) ^ (w - 1) * E_param w i + ((K i) ^ (w - 1)) ^ 2 * c) ≤
      ((K i) ^ (w - 1)) ^ 2 * E_param w i := by
  set N := (K i) ^ (w - 1)
  set E := E_param w i
  have hN : 512 ≤ N := (N_gt_512 hw hi_ge).le
  have hE : 512 ≤ E := (E_param_gt_512 hw hi_ge).le
  have h1 : 512 * N ≤ N ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right N hN
  have h2 : 512 * c ≤ 2 * E := by
    have hdiv : 2 * E / 1024 = E / 512 := by omega
    have hm : 512 * (E / 512) ≤ E := Nat.mul_div_le E 512
    have hmul : 512 * c ≤ 512 * (E / 512 + 1) := Nat.mul_le_mul_left 512 (hdiv ▸ hc)
    omega
  have h3 : 512 * N * E ≤ N ^ 2 * E := Nat.mul_le_mul_right E h1
  have h4 : N ^ 2 * (512 * c) ≤ N ^ 2 * (2 * E) := Nat.mul_le_mul_left (N ^ 2) h2
  have h5 : 4 * (128 * (N * E + N ^ 2 * c)) ≤ 4 * (N ^ 2 * E) := by
    calc 4 * (128 * (N * E + N ^ 2 * c))
        = 512 * N * E + N ^ 2 * (512 * c) := by ring
      _ ≤ N ^ 2 * E + N ^ 2 * (2 * E) := Nat.add_le_add h3 h4
      _ = 3 * (N ^ 2 * E) := by ring
      _ ≤ 4 * (N ^ 2 * E) := by omega
  omega

/-- `(N4)` at `w = 4`, with the factor `64` used by the four-way split of event `B_4`. -/
theorem ineq_N4 {w i : ℕ} (hw : w = 4) (hi_ge : i0 w ≤ i) :
    64 * nu i * hi w i ≤ (K i) ^ w := by
  subst hw
  rw [i0_four] at hi_ge
  rw [hi_four, K_eq_two_pow, nu, show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_add,
    ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `(N5)`/`(N6)`. -/
theorem ineq_N56 {w i σ g : ℕ} (hw : w = 4) (hC : C1 w * (σ + 1) ≤ nu i)
    (hg : g ≤ 2 * A1 w * K i) :
    32 * nu i * w * (K i) ^ w * (g + w * K i + 1) ^ (w - 1) * σ ≤ (E_param w i) ^ 2 := by
  subst hw
  obtain ⟨hi, hσ⟩ := sigma_le_of_C1 hC
  rw [E_param_four (by omega)]
  rw [A1_four, K_eq_two_pow] at hg
  rw [K_eq_two_pow]
  have hG : g + 4 * 2 ^ (10 * i) + 1 ≤ 2 ^ (10 * i + 9) := by
    rw [pow_add]
    have h3 : 1 ≤ 2 ^ (10 * i) := Nat.one_le_two_pow
    omega
  have hS : σ ≤ 2 ^ (i - 100) := by omega
  calc 32 * nu i * 4 * (2 ^ (10 * i)) ^ 4 * (g + 4 * 2 ^ (10 * i) + 1) ^ (4 - 1) * σ
      ≤ 2 ^ 5 * 2 ^ i * 2 ^ 2 * (2 ^ (10 * i)) ^ 4 * (2 ^ (10 * i + 9)) ^ 3 *
          2 ^ (i - 100) := by
        rw [nu]
        gcongr
        · norm_num
        · norm_num
    _ = 2 ^ (5 + i + 2 + 10 * i * 4 + (10 * i + 9) * 3 + (i - 100)) := by
        simp only [← pow_mul, ← pow_add]
    _ ≤ (2 ^ (38 * i - 5)) ^ 2 := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `(St1)` helper: `8 * A2 w ≤ C1 w`. -/
lemma eight_A2_le_C1 {w : ℕ} (hw : w = 4) : 8 * A2 w ≤ C1 w := by
  subst hw
  rw [C1_four]
  unfold A2
  rw [A1_four]
  norm_num

/-- `(St1)(i)`: `o + A1 w * 1024 ^ j ≤ 2048 ^ j` whenever `2 * o ≤ 2048 ^ j` and `j ≥ i0 w`. -/
theorem ineq_St1_i {w j o : ℕ} (hw : w = 4) (hj : i0 w ≤ j) (ho : 2 * o ≤ 2048 ^ j) :
    o + A1 w * 1024 ^ j ≤ 2048 ^ j := by
  have h8 : 8 * A2 w ≤ 2 ^ j :=
    (eight_A2_le_C1 hw).trans ((C1_le_nu_iff w j).mpr hj)
  have h2A1 : 2 * A1 w ≤ 2 ^ j := by unfold A2 at h8; omega
  have hmul : 2 * (A1 w * 1024 ^ j) ≤ 2048 ^ j := by
    calc 2 * (A1 w * 1024 ^ j) = (2 * A1 w) * 1024 ^ j := by ring
      _ ≤ 2 ^ j * 1024 ^ j := Nat.mul_le_mul_right _ h2A1
      _ = 2048 ^ j := by rw [← mul_pow]; norm_num
  omega

/-- `(St1)(ii)`: `4 * A1 w ≤ 1023 * 2 ^ j` for `j ≥ i0 w`. -/
theorem ineq_St1_ii {w j : ℕ} (hw : w = 4) (hj : i0 w ≤ j) :
    4 * A1 w ≤ 1023 * 2 ^ j := by
  have h8 : 8 * A2 w ≤ 2 ^ j :=
    (eight_A2_le_C1 hw).trans ((C1_le_nu_iff w j).mpr hj)
  unfold A2 at h8
  omega

/-- Step `(a)` in `prop:lev`: `hi w i < (nu i) ^ (gamma w + 1)` for `i ≥ i0 w`. -/
theorem ineq_step_a {w i : ℕ} (hw : w = 4) (hi_ge : i0 w ≤ i) :
    hi w i < (nu i) ^ (gamma w + 1) := by
  subst hw
  rw [i0_four] at hi_ge
  rw [hi_four, nu, ← pow_mul]
  exact Nat.pow_lt_pow_right (by norm_num) (by unfold gamma; omega)

end Erdos881Low.Five

end
