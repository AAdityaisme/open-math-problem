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

namespace Erdos881Low

/-! ## Parameters and levels -/

def beta : ℕ := 8

def theta : ℕ := 9

def gamma (w : ℕ) : ℕ := 8 * w - 2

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

lemma gamma_add_one {w : ℕ} (hw : 1 ≤ w) : gamma w + 1 = 8 * w - 1 := by
  unfold gamma
  omega

lemma A1_eq {w : ℕ} (hw : 1 ≤ w) : A1 w = w * (8 * w - 1) := by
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

lemma K_eq_nu_pow (i : ℕ) : K i = (nu i) ^ 8 := by
  unfold K beta nu
  rw [← pow_mul, mul_comm, pow_mul]

lemma K_eq_256_pow (i : ℕ) : K i = 256 ^ i := by
  unfold K beta
  rw [pow_mul]
  norm_num

lemma nu_pow_9_eq_512_pow (i : ℕ) : (nu i) ^ 9 = 512 ^ i := by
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

lemma D_E_dvd_lo {w i : ℕ} (hw : 5 ≤ w) (hi_pos : 1 ≤ i) : D_E w ∣ lo w i := by
  unfold D_E
  rw [lo_eq_pow]
  refine Nat.pow_dvd_pow 2 ?_
  have h1 := clog_8w_lt_w_add_4 (by omega : 1 ≤ w)
  have h2 : w + 4 ≤ gamma w := by unfold gamma; omega
  have h3 : gamma w ≤ gamma w * i := Nat.le_mul_of_pos_right _ hi_pos
  omega

lemma D_E_mul_E_param {w i : ℕ} (hw : 5 ≤ w) (hi_pos : 1 ≤ i) :
    D_E w * E_param w i = lo w i :=
  Nat.mul_div_cancel' (D_E_dvd_lo hw hi_pos)

lemma E_param_pos {w i : ℕ} (hw : 5 ≤ w) (hi_pos : 1 ≤ i) : 0 < E_param w i := by
  have hmul := D_E_mul_E_param hw hi_pos
  have hlo : 0 < lo w i := by unfold lo Lambda; positivity
  nlinarith

lemma C1_le_lo {w i : ℕ} (hw : 5 ≤ w) (hi_ge : i0 w ≤ i) :
    C1 w ≤ lo w i := by
  unfold C1
  rw [lo_eq_pow]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have hg : 1 ≤ gamma w := by unfold gamma; omega
  calc i0 w ≤ i := hi_ge
    _ ≤ gamma w * i := Nat.le_mul_of_pos_left i hg

lemma E_param_gt_512 {w i : ℕ} (hw : 5 ≤ w) (hi_ge : i0 w ≤ i) : 512 < E_param w i := by
  have hi_pos : 1 ≤ i := by unfold i0 at hi_ge; omega
  have hmul := D_E_mul_E_param hw hi_pos
  have hDE := D_E_lt_two_pow_w_add_4 (by omega : 1 ≤ w)
  have hpow : 512 * D_E w < lo w i := by
    have h1 : 512 * D_E w < 2 ^ 9 * 2 ^ (w + 4) := by
      rw [show (512 : ℕ) = 2 ^ 9 by norm_num]
      exact Nat.mul_lt_mul_of_pos_left hDE (by norm_num)
    have h2 : 2 ^ 9 * 2 ^ (w + 4) = 2 ^ (w + 13) := by rw [← pow_add]; ring_nf
    have h3 : w + 13 ≤ i0 w := by unfold i0; nlinarith
    have h4 : 2 ^ (w + 13) ≤ C1 w := Nat.pow_le_pow_right (by norm_num) h3
    exact lt_of_lt_of_le (h2 ▸ h1) (h4.trans (C1_le_lo hw hi_ge))
  nlinarith

lemma N_gt_512 {w i : ℕ} (hw : 5 ≤ w) (hi_ge : i0 w ≤ i) : 512 < (K i) ^ (w - 1) := by
  unfold K beta
  rw [← pow_mul, show (512 : ℕ) = 2 ^ 9 by norm_num]
  refine Nat.pow_lt_pow_right (by norm_num) ?_
  have hi0 : 135 ≤ i := le_trans (by unfold i0; nlinarith) hi_ge
  have hw1 : 4 ≤ w - 1 := by omega
  nlinarith

lemma four_w_E_add_two_E_le_hi {w i : ℕ} (hw : 5 ≤ w) (hi_ge : i0 w ≤ i) :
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

lemma two_mul_E_le_hi_sub_4wE {w i : ℕ} (hw : 5 ≤ w) (hi_ge : i0 w ≤ i) :
    2 * E_param w i ≤ hi w i - 4 * w * E_param w i := by
  have h := four_w_E_add_two_E_le_hi hw hi_ge
  omega

lemma four_le_hi_sub_4wE {w i : ℕ} (hw : 5 ≤ w) (hi_ge : i0 w ≤ i) :
    4 ≤ hi w i - 4 * w * E_param w i := by
  have h1 := two_mul_E_le_hi_sub_4wE hw hi_ge
  have h2 := E_param_gt_512 hw hi_ge
  omega

/-! ## Appendix `rem:const` inequalities -/

/-- `(N1)`: `8 * (o + w * K i + 1)^4 * (σ + 1) ≤ E_param w i`. -/
theorem ineq_N1 {w i σ o : ℕ} (hw : 5 ≤ w) (hC : C1 w * (σ + 1) ≤ nu i)
    (ho : o ≤ (nu i) ^ 9) :
    8 * (o + w * K i + 1) ^ 4 * (σ + 1) ≤ E_param w i := by
  have hi_ge : i0 w ≤ i := i0_le_of_C1_mul hC
  have hi_pos : 1 ≤ i := by unfold i0 at hi_ge; omega
  have hnu_pos : 0 < nu i := nu_pos i
  have hw_le_C1 : w ≤ C1 w := by
    have h1 := lt_two_pow w
    have h2 : w ≤ i0 w := by unfold i0; nlinarith
    have h3 : 2 ^ w ≤ C1 w := Nat.pow_le_pow_right (by norm_num) h2
    omega
  have hw_le_nu : w ≤ nu i := hw_le_C1.trans ((C1_le_nu_iff w i).mpr hi_ge)
  have hwK : w * K i ≤ (nu i) ^ 9 := by
    rw [K_eq_nu_pow, show (nu i) ^ 9 = nu i * (nu i) ^ 8 by ring]
    exact Nat.mul_le_mul_right _ hw_le_nu
  have h1_le : 1 ≤ (nu i) ^ 9 := Nat.one_le_pow _ _ hnu_pos
  have hsum : o + w * K i + 1 ≤ 3 * (nu i) ^ 9 := by omega
  have hcoeff : 648 * D_E w ≤ C1 w := by
    have hDE := D_E_lt_two_pow_w_add_4 (by omega : 1 ≤ w)
    have h648 : 648 < 2 ^ 10 := by norm_num
    have hmul : 648 * D_E w < 2 ^ 10 * 2 ^ (w + 4) := Nat.mul_lt_mul'' h648 hDE
    have hexp : 2 ^ 10 * 2 ^ (w + 4) = 2 ^ (w + 14) := by rw [← pow_add]; ring_nf
    have hle : w + 14 ≤ i0 w := by unfold i0; nlinarith
    have hC1 : 2 ^ (w + 14) ≤ C1 w := Nat.pow_le_pow_right (by norm_num) hle
    exact le_of_lt (lt_of_lt_of_le (hexp ▸ hmul) hC1)
  have h37 : (nu i) ^ 37 ≤ lo w i := by
    unfold nu
    rw [lo_eq_pow, ← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hgamma : 38 ≤ gamma w := by unfold gamma; omega
    nlinarith
  have hC1_pos : 0 < C1 w := by unfold C1; positivity
  have hDE_pos : 0 < D_E w := D_E_pos
  have hmain : C1 w * D_E w * (8 * (o + w * K i + 1) ^ 4 * (σ + 1)) ≤
      C1 w * D_E w * E_param w i := by
    calc C1 w * D_E w * (8 * (o + w * K i + 1) ^ 4 * (σ + 1))
        = (8 * D_E w * (o + w * K i + 1) ^ 4) * (C1 w * (σ + 1)) := by ring
      _ ≤ (8 * D_E w * (3 * (nu i) ^ 9) ^ 4) * nu i :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum 4)) hC
      _ = (648 * D_E w) * (nu i) ^ 37 := by ring
      _ ≤ C1 w * lo w i := Nat.mul_le_mul hcoeff h37
      _ = C1 w * (D_E w * E_param w i) := by rw [D_E_mul_E_param hw hi_pos]
      _ = C1 w * D_E w * E_param w i := by ring
  exact Nat.le_of_mul_le_mul_left hmain (Nat.mul_pos hC1_pos hDE_pos)

/-- `(N2)`: `32 * (K i) ^ (w - 1) ≤ E_param w i`. -/
theorem ineq_N2 {w i : ℕ} (hw : 5 ≤ w) (hi_ge : i0 w ≤ i) :
    32 * (K i) ^ (w - 1) ≤ E_param w i := by
  have hi_pos : 1 ≤ i := by unfold i0 at hi_ge; omega
  have hDE := D_E_lt_two_pow_w_add_4 (by omega : 1 ≤ w)
  have hcoeff : 32 * D_E w ≤ nu i := by
    have h1 : 32 * D_E w < 2 ^ 5 * 2 ^ (w + 4) := by
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num]
      exact Nat.mul_lt_mul_of_pos_left hDE (by norm_num)
    have h2 : 2 ^ 5 * 2 ^ (w + 4) = 2 ^ (w + 9) := by rw [← pow_add]; ring_nf
    have hle : w + 9 ≤ i0 w := by unfold i0; nlinarith
    have hC1 : 2 ^ (w + 9) ≤ C1 w := Nat.pow_le_pow_right (by norm_num) hle
    exact (le_of_lt (h2 ▸ h1)).trans (hC1.trans ((C1_le_nu_iff w i).mpr hi_ge))
  have hK : nu i * (K i) ^ (w - 1) ≤ lo w i := by
    rw [K_eq_nu_pow, ← pow_mul, ← pow_succ']
    unfold nu
    rw [lo_eq_pow, ← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h1 : 8 * (w - 1) + 1 ≤ gamma w := by unfold gamma; omega
    nlinarith
  have hDE_pos : 0 < D_E w := D_E_pos
  have hmain : D_E w * (32 * (K i) ^ (w - 1)) ≤ D_E w * E_param w i := by
    calc D_E w * (32 * (K i) ^ (w - 1))
        = (32 * D_E w) * (K i) ^ (w - 1) := by ring
      _ ≤ nu i * (K i) ^ (w - 1) := Nat.mul_le_mul_right _ hcoeff
      _ ≤ lo w i := hK
      _ = D_E w * E_param w i := (D_E_mul_E_param hw hi_pos).symm
  exact Nat.le_of_mul_le_mul_left hmain hDE_pos

/-- `(N3)`: `128 * (N * E + N^2 * c) ≤ N^2 * E` where `N = (K i)^(w - 1)` and `c ≤ 2 * E / 1024 + 1`. -/
theorem ineq_N3 {w i c : ℕ} (hw : 5 ≤ w) (hi_ge : i0 w ≤ i)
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

/-- `(N4)`: `32 * nu i * hi w i ≤ (K i) ^ w`. -/
theorem ineq_N4 {w i : ℕ} (hw : 5 ≤ w) (hi_ge : i0 w ≤ i) :
    32 * nu i * hi w i ≤ (K i) ^ w := by
  have hcoeff : 32 * Lambda w ≤ nu i := by
    unfold Lambda gamma
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]
    have hle : 5 + (8 * w - 2) ≤ i0 w := by
      unfold i0
      have : 8 * w - 2 ≤ 8 * w := by omega
      nlinarith
    have h1 : 2 ^ (5 + (8 * w - 2)) ≤ C1 w := Nat.pow_le_pow_right (by norm_num) hle
    exact h1.trans ((C1_le_nu_iff w i).mpr hi_ge)
  have hexp : (nu i) ^ 2 * lo w i ≤ (K i) ^ w := by
    rw [K_eq_nu_pow, ← pow_mul]
    unfold nu
    rw [lo_eq_pow, ← pow_mul, ← pow_add, ← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h1 : gamma w + 2 = 8 * w := by unfold gamma; omega
    nlinarith
  calc 32 * nu i * hi w i
      = (32 * Lambda w) * (nu i * lo w i) := by rw [hi_eq_Lambda_lo]; ring
    _ ≤ nu i * (nu i * lo w i) := Nat.mul_le_mul_right _ hcoeff
    _ = (nu i) ^ 2 * lo w i := by ring
    _ ≤ (K i) ^ w := hexp

/-- `(N5)` and `(N6)`: `32 * nu i * w * (K i)^w * (g + w * K i + 1)^(w - 1) * σ ≤ (E_param w i)^2`. -/
theorem ineq_N56 {w i σ g : ℕ} (hw : 5 ≤ w) (hC : C1 w * (σ + 1) ≤ nu i)
    (hg : g ≤ 2 * A1 w * K i) :
    32 * nu i * w * (K i) ^ w * (g + w * K i + 1) ^ (w - 1) * σ ≤ (E_param w i) ^ 2 := by
  have hi_ge : i0 w ≤ i := i0_le_of_C1_mul hC
  have hi_pos : 1 ≤ i := by unfold i0 at hi_ge; omega
  have hK_pos : 1 ≤ K i := K_pos i
  have hbase : g + w * K i + 1 ≤ 16 * w ^ 2 * K i := by
    have h1 : g + w * K i + 1 ≤ (2 * A1 w + w + 1) * K i := by
      calc g + w * K i + 1 ≤ 2 * A1 w * K i + w * K i + K i := by omega
        _ = (2 * A1 w + w + 1) * K i := by ring
    have h2 : 2 * A1 w + w + 1 ≤ 16 * w ^ 2 := by
      rw [A1_eq (by omega : 1 ≤ w)]
      zify [show 1 ≤ 8 * w by omega]
      nlinarith
    exact h1.trans (Nat.mul_le_mul_right (K i) h2)
  have hcoeff : 32 * w * (D_E w) ^ 2 * (16 * w ^ 2) ^ (w - 1) ≤ C1 w := by
    have hw2 : w < 2 ^ w := lt_two_pow w
    have hDE : D_E w < 2 ^ (w + 4) := D_E_lt_two_pow_w_add_4 (by omega : 1 ≤ w)
    have hDE2 : (D_E w) ^ 2 < (2 ^ (w + 4)) ^ 2 := Nat.pow_lt_pow_left hDE (by norm_num)
    have h16 : (16 * w ^ 2) ^ (w - 1) < (16 * (2 ^ w) ^ 2) ^ (w - 1) := by
      refine Nat.pow_lt_pow_left ?_ (by omega)
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hw2 (by norm_num)) (by norm_num)
    have hlt1 : 32 * w * (D_E w) ^ 2 * (16 * w ^ 2) ^ (w - 1) <
        32 * 2 ^ w * (2 ^ (w + 4)) ^ 2 * (16 * (2 ^ w) ^ 2) ^ (w - 1) := by
      have hm1 : 32 * w * (D_E w) ^ 2 < 32 * 2 ^ w * (2 ^ (w + 4)) ^ 2 :=
        Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_left hw2 (by norm_num)) hDE2
      exact Nat.mul_lt_mul'' hm1 h16
    have hexp : 32 * 2 ^ w * (2 ^ (w + 4)) ^ 2 * (16 * (2 ^ w) ^ 2) ^ (w - 1) =
        2 ^ (2 * w ^ 2 + 5 * w + 9) := by
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, show (16 : ℕ) = 2 ^ 4 by norm_num, mul_pow]
      simp only [← pow_mul, ← pow_add]
      congr 1
      zify [show 1 ≤ w by omega]
      ring
    have hle : 2 * w ^ 2 + 5 * w + 9 ≤ i0 w := by unfold i0; nlinarith
    have hC1 : 2 ^ (2 * w ^ 2 + 5 * w + 9) ≤ C1 w := Nat.pow_le_pow_right (by norm_num) hle
    exact le_of_lt (lt_of_lt_of_le (hexp ▸ hlt1) hC1)
  have hσ : C1 w * σ ≤ nu i := (Nat.mul_le_mul_left (C1 w) (Nat.le_succ σ)).trans hC
  have hnu_pow : (nu i) ^ (16 * w - 6) ≤ (lo w i) ^ 2 := by
    unfold nu
    rw [lo_eq_pow, ← pow_mul, ← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h1 : 16 * w - 6 ≤ 2 * gamma w := by unfold gamma; omega
    nlinarith
  have hpow_comb : (K i) ^ w * (K i) ^ (w - 1) * (nu i) ^ 2 = (nu i) ^ (16 * w - 6) := by
    rw [K_eq_nu_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have hC1_pos : 0 < C1 w := by unfold C1; positivity
  have hDE_pos : 0 < D_E w := D_E_pos
  have hmain : C1 w * (D_E w) ^ 2 *
      (32 * nu i * w * (K i) ^ w * (g + w * K i + 1) ^ (w - 1) * σ) ≤
      C1 w * (D_E w) ^ 2 * (E_param w i) ^ 2 := by
    calc C1 w * (D_E w) ^ 2 *
          (32 * nu i * w * (K i) ^ w * (g + w * K i + 1) ^ (w - 1) * σ)
        ≤ C1 w * (D_E w) ^ 2 *
            (32 * nu i * w * (K i) ^ w * (16 * w ^ 2 * K i) ^ (w - 1) * σ) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase (w - 1))))
      _ = (32 * w * (D_E w) ^ 2 * (16 * w ^ 2) ^ (w - 1)) *
            ((K i) ^ w * (K i) ^ (w - 1) * nu i * (C1 w * σ)) := by
          rw [mul_pow]; ring
      _ ≤ C1 w * ((K i) ^ w * (K i) ^ (w - 1) * nu i * nu i) :=
          Nat.mul_le_mul hcoeff (Nat.mul_le_mul_left _ hσ)
      _ = C1 w * ((K i) ^ w * (K i) ^ (w - 1) * (nu i) ^ 2) := by ring
      _ = C1 w * (nu i) ^ (16 * w - 6) := by rw [hpow_comb]
      _ ≤ C1 w * (lo w i) ^ 2 := Nat.mul_le_mul_left _ hnu_pow
      _ = C1 w * (D_E w * E_param w i) ^ 2 := by rw [D_E_mul_E_param hw hi_pos]
      _ = C1 w * (D_E w) ^ 2 * (E_param w i) ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_left hmain (Nat.mul_pos hC1_pos (pow_pos hDE_pos 2))

/-- `(St1)` helper: `8 * A2 w ≤ C1 w`, and hence `8 * A2 w ≤ 2 ^ j` for `j ≥ i0 w`. -/
lemma eight_A2_le_C1 {w : ℕ} (hw : 5 ≤ w) : 8 * A2 w ≤ C1 w := by
  have hw2 : w < 2 ^ w := lt_two_pow w
  have h1 : 8 * A2 w < 128 * w ^ 2 := by
    unfold A2
    rw [A1_eq (by omega : 1 ≤ w)]
    have hsub : 8 * w - 1 < 8 * w := by omega
    nlinarith
  have h2 : 128 * w ^ 2 < 2 ^ (2 * w + 7) := by
    have hsq : w ^ 2 < (2 ^ w) ^ 2 := Nat.pow_lt_pow_left hw2 (by norm_num)
    have hmul : 128 * w ^ 2 < 128 * (2 ^ w) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq (by norm_num)
    have hexp : 128 * (2 ^ w) ^ 2 = 2 ^ (2 * w + 7) := by
      rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_mul, ← pow_add]
      congr 1; ring
    exact hexp ▸ hmul
  have hle : 2 * w + 7 ≤ i0 w := by unfold i0; nlinarith
  have hC1 : 2 ^ (2 * w + 7) ≤ C1 w := Nat.pow_le_pow_right (by norm_num) hle
  exact (le_of_lt (h1.trans h2)).trans hC1

/-- `(St1)(i)`: `o + A1 w * 256 ^ j ≤ 512 ^ j` whenever `2 * o ≤ 512 ^ j` and `j ≥ i0 w`. -/
theorem ineq_St1_i {w j o : ℕ} (hw : 5 ≤ w) (hj : i0 w ≤ j) (ho : 2 * o ≤ 512 ^ j) :
    o + A1 w * 256 ^ j ≤ 512 ^ j := by
  have h8 : 8 * A2 w ≤ 2 ^ j :=
    (eight_A2_le_C1 hw).trans ((C1_le_nu_iff w j).mpr hj)
  have h2A1 : 2 * A1 w ≤ 2 ^ j := by unfold A2 at h8; omega
  have hmul : 2 * (A1 w * 256 ^ j) ≤ 512 ^ j := by
    calc 2 * (A1 w * 256 ^ j) = (2 * A1 w) * 256 ^ j := by ring
      _ ≤ 2 ^ j * 256 ^ j := Nat.mul_le_mul_right _ h2A1
      _ = 512 ^ j := by rw [← mul_pow]; norm_num
  omega

/-- `(St1)(ii)`: `4 * A1 w ≤ 255 * 2 ^ j` for `j ≥ i0 w`. -/
theorem ineq_St1_ii {w j : ℕ} (hw : 5 ≤ w) (hj : i0 w ≤ j) :
    4 * A1 w ≤ 255 * 2 ^ j := by
  have h8 : 8 * A2 w ≤ 2 ^ j :=
    (eight_A2_le_C1 hw).trans ((C1_le_nu_iff w j).mpr hj)
  unfold A2 at h8
  omega

/-- Step `(a)` in `prop:lev`: `hi w i < (nu i) ^ (gamma w + 1)` for `i ≥ i0 w`. -/
theorem ineq_step_a {w i : ℕ} (hw : 5 ≤ w) (hi_ge : i0 w ≤ i) :
    hi w i < (nu i) ^ (gamma w + 1) := by
  rw [hi_eq_pow]
  unfold nu
  rw [← pow_mul]
  refine Nat.pow_lt_pow_right (by norm_num) ?_
  have hgi : gamma w < i := by
    have h1 : gamma w ≤ 8 * w := by unfold gamma; omega
    have h2 : 8 * w < i0 w := by unfold i0; nlinarith
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hi_ge)
  nlinarith

end Erdos881Low

end
