-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
OEIS A359335 (A. Zabolotskii, 2022).  a(n) is the square root of the determinant of the
skew-symmetric 2n × 2n matrix with entries i XOR j for i < j, 1 ≤ i, j ≤ 2n.
Conjecture there: for n > 1, a(n)/a(n-1) = 2(4e(n)-1)/(2e(n)-1), e(n) = A006519(n).

Method: the family sgn(j-i)·(u·x + (u-1)·[x odd]), x = i XOR j, is stable under pairing
{2a, 2a+1}, with (u, 2m) ↦ (2u, m) for even m; the remaining sizes, and the shift from
0-based to 1-based indices, are read off single entries of the inverse matrix.
-/
import Mathlib

open Matrix Finset

namespace XorPfaffian

/-- The matrix of A359335, with row and column `i : Fin (2n)` standing for the OEIS index `i + 1`. -/
def M (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ :=
  of fun i j =>
    if i < j then (((i.val + 1) ^^^ (j.val + 1) : ℕ) : ℤ)
    else if j < i then -(((i.val + 1) ^^^ (j.val + 1) : ℕ) : ℤ)
    else 0

/-- A359335. -/
noncomputable def a (n : ℕ) : ℝ := Real.sqrt ((M n).det : ℝ)

/-- A006519: the highest power of 2 dividing `n`. -/
def e (n : ℕ) : ℕ := 2 ^ padicValNat 2 n

def sg (i j : ℕ) : ℚ := if i < j then 1 else if j < i then -1 else 0

def ent (u : ℚ) (i j : ℕ) : ℚ :=
  sg i j * (u * ((i ^^^ j : ℕ) : ℚ) + (u - 1) * (((i ^^^ j) % 2 : ℕ) : ℚ))

def K (u : ℚ) (N : ℕ) : Matrix (Fin N) (Fin N) ℚ := of fun i j => ent u i j
def S (m : ℕ) : Matrix (Fin m) (Fin m) ℚ := of fun i j => sg i j
def T (m : ℕ) : Matrix (Fin m) (Fin m) ℚ := of fun i j => (-1) ^ (i.val + j.val) * sg i j
def X (m : ℕ) : Matrix (Fin m) (Fin m) ℚ := of fun i j => sg i j * ((i.val ^^^ j.val : ℕ) : ℚ)
def chi (m : ℕ) : Fin m → ℚ := fun i => (-1) ^ i.val

lemma sg_self (i : ℕ) : sg i i = 0 := by simp [sg]
lemma sg_lt {i j : ℕ} (h : i < j) : sg i j = 1 := by simp [sg, h]
lemma sg_gt {i j : ℕ} (h : j < i) : sg i j = -1 := by simp [sg, h, not_lt.2 h.le]
lemma sg_swap (i j : ℕ) : sg j i = -sg i j := by
  rcases lt_trichotomy i j with h | h | h
  · rw [sg_lt h, sg_gt h]
  · subst h; simp [sg_self]
  · rw [sg_lt h, sg_gt h]; norm_num

lemma xor00 (a b : ℕ) : (2 * a) ^^^ (2 * b) = 2 * (a ^^^ b) := by
  have := Nat.xor_bit false a false b
  simpa [Nat.bit_val] using this
lemma xor01 (a b : ℕ) : (2 * a) ^^^ (2 * b + 1) = 2 * (a ^^^ b) + 1 := by
  have := Nat.xor_bit false a true b
  simpa [Nat.bit_val] using this
lemma xor10 (a b : ℕ) : (2 * a + 1) ^^^ (2 * b) = 2 * (a ^^^ b) + 1 := by
  have := Nat.xor_bit true a false b
  simpa [Nat.bit_val] using this
lemma xor11 (a b : ℕ) : (2 * a + 1) ^^^ (2 * b + 1) = 2 * (a ^^^ b) := by
  have := Nat.xor_bit true a true b
  simpa [Nat.bit_val] using this

lemma sg00 (a b : ℕ) : sg (2 * a) (2 * b) = sg a b := by
  unfold sg; split_ifs <;> first | rfl | omega
lemma sg11 (a b : ℕ) : sg (2 * a + 1) (2 * b + 1) = sg a b := by
  unfold sg; split_ifs <;> first | rfl | omega
lemma sg01 (a b : ℕ) : sg (2 * a) (2 * b + 1) = sg a b + if a = b then 1 else 0 := by
  unfold sg; split_ifs <;> first | omega | norm_num
lemma sg10 (a b : ℕ) : sg (2 * a + 1) (2 * b) = sg a b - if a = b then 1 else 0 := by
  unfold sg; split_ifs <;> first | omega | norm_num

lemma ent00 (u : ℚ) (a b : ℕ) :
    ent u (2 * a) (2 * b) = 2 * u * (sg a b * ((a ^^^ b : ℕ) : ℚ)) := by
  have h : 2 * (a ^^^ b) % 2 = 0 := by omega
  rw [ent, xor00, sg00, h]; push_cast; ring
lemma ent11 (u : ℚ) (a b : ℕ) :
    ent u (2 * a + 1) (2 * b + 1) = 2 * u * (sg a b * ((a ^^^ b : ℕ) : ℚ)) := by
  have h : 2 * (a ^^^ b) % 2 = 0 := by omega
  rw [ent, xor11, sg11, h]; push_cast; ring
lemma ent01 (u : ℚ) (a b : ℕ) :
    ent u (2 * a) (2 * b + 1) = 2 * u * (sg a b * ((a ^^^ b : ℕ) : ℚ)) + (2 * u - 1) * sg a b
      + (2 * u - 1) * if a = b then 1 else 0 := by
  have h : (2 * (a ^^^ b) + 1) % 2 = 1 := by omega
  rw [ent, xor01, sg01, h]
  by_cases hab : a = b
  · subst hab; simp [sg_self]; ring
  · simp [hab]; ring
lemma ent10 (u : ℚ) (a b : ℕ) :
    ent u (2 * a + 1) (2 * b) = 2 * u * (sg a b * ((a ^^^ b : ℕ) : ℚ)) + (2 * u - 1) * sg a b
      - (2 * u - 1) * if a = b then 1 else 0 := by
  have h : (2 * (a ^^^ b) + 1) % 2 = 1 := by omega
  rw [ent, xor10, sg10, h]
  by_cases hab : a = b
  · subst hab; simp [sg_self]; ring
  · simp [hab]; ring

lemma ent_swap (u : ℚ) (i j : ℕ) : ent u j i = -ent u i j := by
  simp only [ent, sg_swap i j, Nat.xor_comm j i]; ring

lemma K_skew (u : ℚ) (N : ℕ) : (K u N)ᵀ = -K u N := by
  ext i j; simp [K, ent_swap u i j]

/-- Interleaving `a ↦ 2a`, `a ↦ 2a + 1`. -/
def half (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun := Sum.elim (fun a => ⟨2 * a.val, by omega⟩) (fun a => ⟨2 * a.val + 1, by omega⟩)
  invFun i := if i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩ else Sum.inr ⟨i.val / 2, by omega⟩
  left_inv := by
    rintro (a | a)
    · simp
    · have h1 : (2 * a.val + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * a.val + 1) / 2 = a.val := by omega
      simp [h2]
  right_inv := by
    intro i
    by_cases h : i.val % 2 = 0
    · simp only [h, ite_true, Sum.elim_inl]; ext; simp; omega
    · simp only [h, ite_false, Sum.elim_inr]; ext; simp; omega

lemma K_blocks (u : ℚ) (m : ℕ) : (K u (2 * m)).submatrix (half m) (half m) =
    fromBlocks ((2 * u) • X m) ((2 * u) • X m + (2 * u - 1) • S m + (2 * u - 1) • 1)
      ((2 * u) • X m + (2 * u - 1) • S m - (2 * u - 1) • 1) ((2 * u) • X m) := by
  ext (i | i) (j | j)
  · simp [K, half, X, ent00]
  · simp [K, half, X, S, ent01, Matrix.one_apply, Fin.ext_iff]
  · simp [K, half, X, S, ent10, Matrix.one_apply, Fin.ext_iff]
  · simp [K, half, X, ent11]

/-! ### Alternating sums -/

lemma alt0 (r : ℕ) : ∑ b ∈ range (2 * r), (-1 : ℚ) ^ b = 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    simp [pow_succ, pow_mul]

lemma altsg (r c : ℕ) :
    ∑ b ∈ range (2 * r), sg c b * (-1 : ℚ) ^ b = if c < 2 * r then -1 else 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    have h1 : (-1 : ℚ) ^ (2 * r) = 1 := by simp [pow_mul]
    have h2 : (-1 : ℚ) ^ (2 * r + 1) = -1 := by simp [pow_succ, pow_mul]
    rw [h1, h2]
    unfold sg
    split_ifs <;> first | omega | norm_num

lemma altsgsg (r a c : ℕ) (ha : a < 2 * r) (hc : c < 2 * r) :
    ∑ b ∈ range (2 * r), sg a b * ((-1 : ℚ) ^ b * sg b c) = if a = c then (-1) ^ c else 0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, sum_range_succ, sum_range_succ]
    have h1 : (-1 : ℚ) ^ (2 * r) = 1 := by simp [pow_mul]
    have h2 : (-1 : ℚ) ^ (2 * r + 1) = -1 := by simp [pow_succ, pow_mul]
    have big : ∀ x, 2 * r ≤ x → ∀ b ∈ range (2 * r), sg b x = 1 := fun x hx b hb =>
      sg_lt (by have := mem_range.1 hb; omega)
    have big' : ∀ x, 2 * r ≤ x → ∀ b ∈ range (2 * r), sg x b = -1 := fun x hx b hb =>
      sg_gt (by have := mem_range.1 hb; omega)
    by_cases ha' : a < 2 * r
    · by_cases hc' : c < 2 * r
      · rw [ih ha' hc', h1, h2, sg_lt ha', sg_lt (show a < 2 * r + 1 by omega), sg_gt hc',
          sg_gt (show c < 2 * r + 1 by omega)]
        ring
      · have : ∑ b ∈ range (2 * r), sg a b * ((-1 : ℚ) ^ b * sg b c) = -1 := by
          rw [sum_congr rfl fun b hb => by rw [big c (by omega) b hb, mul_one], altsg, ite_eq_left ha']
        rw [this, h1, h2, ite_eq_right (by omega)]
        obtain rfl | rfl : c = 2 * r ∨ c = 2 * r + 1 := by omega
        · rw [sg_lt ha', sg_lt (show a < 2 * r + 1 by omega), sg_self, sg_gt (by omega)]; norm_num
        · rw [sg_lt ha', sg_lt (show a < 2 * r + 1 by omega), sg_self, sg_lt (by omega)]; norm_num
    · by_cases hc' : c < 2 * r
      · have : ∑ b ∈ range (2 * r), sg a b * ((-1 : ℚ) ^ b * sg b c) = -1 := by
          have h := altsg r c
          rw [ite_eq_left hc'] at h
          refine Eq.trans ?_ h
          refine sum_congr rfl fun b hb => ?_
          rw [big' a (by omega) b hb, sg_swap c b]; ring
        rw [this, h1, h2, ite_eq_right (by omega)]
        obtain rfl | rfl : a = 2 * r ∨ a = 2 * r + 1 := by omega
        · rw [sg_self, sg_lt (show 2 * r < 2 * r + 1 by omega), sg_gt (show c < 2 * r + 1 by omega)]
          norm_num
        · rw [sg_self, sg_gt (show 2 * r < 2 * r + 1 by omega), sg_gt hc']
          norm_num
      · have : ∑ b ∈ range (2 * r), sg a b * ((-1 : ℚ) ^ b * sg b c) = 0 := by
          rw [sum_congr rfl fun b hb => by
            rw [big c (by omega) b hb, big' a (by omega) b hb, mul_one], ← mul_sum, alt0, mul_zero]
        rw [this, h1, h2]
        have ea : a = 2 * r ∨ a = 2 * r + 1 := by omega
        have ec : c = 2 * r ∨ c = 2 * r + 1 := by omega
        rcases ea with rfl | rfl <;> rcases ec with rfl | rfl
        · simp [sg, h1]
        · simp [sg]
        · simp [sg]
        · simp [sg, h2]

lemma ST (r : ℕ) : S (2 * r) * T (2 * r) = 1 := by
  ext i k
  rw [mul_apply, one_apply]
  simp only [S, T, of_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun b => sg i.val b * ((-1 : ℚ) ^ (b + k.val) * sg b k.val)) (2 * r)]
  have h := altsgsg r i k i.2 k.2
  have : ∑ b ∈ range (2 * r), sg i.val b * ((-1 : ℚ) ^ (b + k.val) * sg b k.val)
      = (-1) ^ k.val * ∑ b ∈ range (2 * r), sg i.val b * ((-1 : ℚ) ^ b * sg b k.val) := by
    rw [mul_sum]; refine sum_congr rfl fun b _ => ?_; rw [pow_add]; ring
  rw [this, h]
  by_cases hik : i = k
  · subst hik; simp [← mul_pow]
  · simp [hik, Fin.val_inj]

lemma TS (r : ℕ) : T (2 * r) * S (2 * r) = 1 := mul_eq_one_comm.1 (ST r)

/-! ### A minor of a skew matrix from one entry of its inverse -/

lemma minor {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℚ) (hA : Aᵀ = -A) (hd : A.det ≠ 0) (f : ι ⊕ Fin 2 ≃ κ) (y : κ → ℚ)
    (hy : A *ᵥ y = Pi.single (f (Sum.inr 0)) 1) :
    (A.submatrix (f ∘ Sum.inl) (f ∘ Sum.inl)).det = A.det * y (f (Sum.inr 1)) ^ 2 := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hd
  have hskew : (A⁻¹)ᵀ = -A⁻¹ := by
    rw [transpose_nonsing_inv, hA]
    refine inv_eq_left_inv ?_
    rw [neg_mul_neg, nonsing_inv_mul _ hu]
  have hent : ∀ k, A⁻¹ k (f (Sum.inr 0)) = y k := by
    intro k
    have : A⁻¹ *ᵥ (A *ᵥ y) = y := by rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
    rw [hy, mulVec_single_one] at this
    exact congrFun this k
  have hsk : ∀ i j, A⁻¹ j i = -A⁻¹ i j := fun i j => congrFun (congrFun hskew i) j
  have hdiag : ∀ i, A⁻¹ i i = 0 := fun i => by have := hsk i i; linarith
  set B := A.submatrix f f with hB
  set C := A⁻¹.submatrix f f with hC
  have hBC : B * C = 1 := by
    rw [hB, hC, submatrix_mul_equiv, mul_nonsing_inv _ hu, submatrix_one_equiv]
  have hb : B = fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ :=
    (fromBlocks_toBlocks B).symm
  have hc : C = fromBlocks C.toBlocks₁₁ C.toBlocks₁₂ C.toBlocks₂₁ C.toBlocks₂₂ :=
    (fromBlocks_toBlocks C).symm
  rw [hb, hc, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hBC
  obtain ⟨-, h12, -, h22⟩ := hBC
  have hprod : B * fromBlocks 1 C.toBlocks₁₂ 0 C.toBlocks₂₂ =
      fromBlocks B.toBlocks₁₁ 0 B.toBlocks₂₁ 1 := by
    conv_lhs => rw [hb]
    rw [fromBlocks_multiply, h12, h22]; simp
  have hdet := congrArg det hprod
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, det_one, one_mul, mul_one,
    hB, det_submatrix_equiv_self] at hdet
  have hw : C.toBlocks₂₂.det = y (f (Sum.inr 1)) ^ 2 := by
    rw [det_fin_two]
    simp only [toBlocks₂₂, hC, of_apply, submatrix_apply, hdiag]
    rw [hsk (f (Sum.inr 1)) (f (Sum.inr 0)), hent]; ring
  rw [hw] at hdet
  rw [hdet]; rfl

/-- Splits off the last two indices. -/
def lastTwo {N M : ℕ} (h : N + 2 = M) : Fin N ⊕ Fin 2 ≃ Fin M := finSumFinEquiv.trans (finCongr h)

lemma lastTwo_inl {N M : ℕ} (h : N + 2 = M) (i : Fin N) :
    (lastTwo h (Sum.inl i)).val = i.val := by simp [lastTwo]
lemma lastTwo_inr {N M : ℕ} (h : N + 2 = M) (k : Fin 2) :
    (lastTwo h (Sum.inr k)).val = N + k.val := by simp [lastTwo]

lemma S_skew (m : ℕ) : (S m)ᵀ = -S m := by
  ext i j; simp [S, sg_swap i.val j.val]

lemma det_S (r : ℕ) : (S (2 * r)).det = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hd : (S (2 * r + 2)).det ≠ 0 := by
      intro h
      have := congrArg det (ST (r + 1))
      rw [det_mul, det_one, show 2 * (r + 1) = 2 * r + 2 by ring, h, zero_mul] at this
      exact zero_ne_one this
    have h := minor (S (2 * r + 2)) (S_skew _) hd finSumFinEquiv
      (fun k => T (2 * r + 2) k (finSumFinEquiv (Sum.inr 0))) (by
        have := ST (r + 1)
        rw [show 2 * (r + 1) = 2 * r + 2 by ring] at this
        ext k
        have h2 := congrFun (congrFun this k) (finSumFinEquiv (Sum.inr 0))
        rw [mul_apply, one_apply] at h2
        simp only [mulVec, dotProduct, Pi.single_apply]
        exact h2)
    have hsub : (S (2 * r + 2)).submatrix (finSumFinEquiv ∘ (Sum.inl : Fin (2 * r) → _ ⊕ Fin 2))
        (finSumFinEquiv ∘ Sum.inl) = S (2 * r) := by
      ext i j; simp [S]
    rw [hsub, ih] at h
    have hT : T (2 * r + 2) (finSumFinEquiv (Sum.inr 1)) (finSumFinEquiv (Sum.inr 0)) ^ 2 = 1 := by
      simp [T, sg, mul_pow, ← pow_mul, mul_comm _ 2]
    rw [hT, mul_one] at h
    exact h.symm

/-! ### The halving step -/

lemma R_eq (u : ℚ) (m : ℕ) :
    (4 * u) • X m + (2 * u - 1) • S m - (2 * u - 1) • T m = (2 : ℚ) • K (2 * u) m := by
  ext i j
  simp only [X, S, T, K, ent, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, of_apply,
    smul_eq_mul]
  have hp : (i.val ^^^ j.val) % 2 = (i.val + j.val) % 2 := Nat.xor_mod_two_eq
  rw [hp]
  rcases Nat.even_or_odd (i.val + j.val) with h | h
  · rw [h.neg_one_pow, Nat.even_iff.1 h]; push_cast; ring
  · rw [h.neg_one_pow, Nat.odd_iff.1 h]; push_cast; ring

lemma det_half (u : ℚ) (r : ℕ) :
    (K u (2 * (2 * r))).det = (2 * (2 * u - 1)) ^ (2 * r) * (K (2 * u) (2 * r)).det := by
  set m := 2 * r with hm
  set t := 2 * u - 1 with ht
  have hST : S m * T m = 1 := ST r
  let V : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ := fromBlocks 1 1 1 (-1)
  let L : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ := fromBlocks 1 0 (T m) 1
  have hV : V.det ^ 2 = 4 ^ m := by
    have : V.det = (-2) ^ m := by
      simp only [V]
      rw [det_fromBlocks_one₁₁, Matrix.mul_one,
        show (-1 : Matrix (Fin m) (Fin m) ℚ) - 1 = (-2 : ℚ) • 1 by ext i j; simp [one_apply]; split_ifs <;> norm_num,
        det_smul, det_one]
      simp
    rw [this, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
  have hL : L.det = 1 := by simp [L]
  have key : V * (K u (2 * m)).submatrix (half m) (half m) * V * L =
      fromBlocks ((4 : ℚ) • K (2 * u) m) ((-(2 * t)) • 1) 0 ((-(2 * t)) • S m) := by
    have hR := R_eq u m
    rw [K_blocks]
    simp only [V, L, fromBlocks_multiply]
    congr 1
    · have : (4 : ℚ) • K (2 * u) m = (2 : ℚ) • ((2 : ℚ) • K (2 * u) m) := by
        rw [smul_smul]; norm_num
      rw [this, ← hR]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.add_mul,
        Matrix.sub_mul, Matrix.smul_mul, smul_add, smul_sub, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    · ext i j
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_zero,
        Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply]
      ring
    · have h1 : (S m * T m) = 1 := hST
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.add_mul,
        Matrix.sub_mul, Matrix.smul_mul, h1]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply]
      ring
    · ext i j
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_zero,
        Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply]
      ring
  have hdet := congrArg det key
  rw [det_mul, det_mul, det_mul, hL, mul_one, det_submatrix_equiv_self, det_fromBlocks_zero₂₁,
    det_smul, det_smul, Fintype.card_fin, det_S r, mul_one,
    show V.det * (K u (2 * m)).det * V.det = V.det ^ 2 * (K u (2 * m)).det by ring, hV] at hdet
  have h4 : (4 : ℚ) ^ m ≠ 0 := by positivity
  apply mul_left_cancel₀ h4
  rw [hdet, neg_pow, hm, pow_mul (-1 : ℚ)]
  ring

/-! ### Solving `K y = b` through the halving -/

lemma solve (u : ℚ) (r : ℕ) (p g f q : Fin (2 * r) → ℚ)
    (ht : (2 * u - 1) ≠ 0) (hq : q = T (2 * r) *ᵥ (p - (1 / (2 * (2 * u - 1))) • g))
    (hp : (4 : ℚ) • (K (2 * u) (2 * r) *ᵥ p) = f - T (2 * r) *ᵥ g) :
    (K u (2 * (2 * r))).submatrix (half _) (half _) *ᵥ Sum.elim (p + q) (p - q) =
      Sum.elim ((1 / 2 : ℚ) • (f + g)) ((1 / 2 : ℚ) • (f - g)) := by
  have hSq : S (2 * r) *ᵥ q = p - (1 / (2 * (2 * u - 1))) • g := by
    rw [hq, mulVec_mulVec, ST r, one_mulVec]
  have hTp : T (2 * r) *ᵥ p = q + (1 / (2 * (2 * u - 1))) • (T (2 * r) *ᵥ g) := by
    rw [hq, mulVec_sub, mulVec_smul]; abel
  have hR : (4 * u) • (X (2 * r) *ᵥ p) + (2 * u - 1) • (S (2 * r) *ᵥ p) - (2 * u - 1) • (T (2 * r) *ᵥ p) = (2 : ℚ) • (K (2 * u) (2 * r) *ᵥ p) := by
    have := congrArg (· *ᵥ p) (R_eq u (2 * r))
    simpa only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec] using this
  rw [K_blocks, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hinv : (2 * u - 1) * (1 / (2 * (2 * u - 1))) = 1 / 2 := by field_simp
  ext (i | i)
  all_goals
    have h1 := congrFun hSq i
    have h2 := congrFun hTp i
    have h3 := congrFun hR i
    have h4 := congrFun hp i
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      mulVec_add, mulVec_sub, one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      at h1 h2 h3 h4 ⊢
    rw [h1]
    rw [h2] at h3
  · linear_combination h3 + h4 / 2 + (g i + (T (2 * r) *ᵥ g) i) * hinv
  · linear_combination h3 + h4 / 2 + ((T (2 * r) *ᵥ g) i - g i) * hinv

/-! ### Dropping the last pair -/

lemma T_col_last (r : ℕ) (i : Fin (2 * r + 2)) :
    T (2 * r + 2) i (Fin.last _) = -chi _ i - if i = Fin.last _ then 1 else 0 := by
  have ho : (-1 : ℚ) ^ (2 * r + 1) = -1 := by simp [pow_succ, pow_mul]
  simp only [T, chi, of_apply, Fin.val_last, pow_add _ i.val, ho]
  by_cases h : i = Fin.last _
  · subst h; simp [sg_self, ho]
  · have : i.val < 2 * r + 1 := by
      have := Fin.val_ne_iff.2 h; have := i.2; simp at *; omega
    rw [sg_lt this]; simp [h]

lemma K_diff (v : ℚ) (r : ℕ) (i : Fin (2 * r + 2)) :
    K v (2 * r + 2) i (Fin.last _) - K v (2 * r + 2) i ⟨2 * r, by omega⟩ =
      (2 * v - 1) * (chi _ i + 2 * if i = Fin.last _ then 1 else 0) := by
  have ho : (-1 : ℚ) ^ (2 * r + 1) = -1 := by simp [pow_succ, pow_mul]
  have hE : ∀ k, (-1 : ℚ) ^ (2 * k) = 1 := fun k => by simp [pow_mul]
  have hO : ∀ k, (-1 : ℚ) ^ (2 * k + 1) = -1 := fun k => by simp [pow_succ, pow_mul]
  obtain ⟨i, hi⟩ := i
  simp only [K, chi, of_apply, Fin.val_last, Fin.ext_iff]
  obtain ⟨k, rfl | rfl⟩ : ∃ k, i = 2 * k ∨ i = 2 * k + 1 := ⟨i / 2, by omega⟩
  · have hk : k ≤ r := by omega
    rw [ent01, ent00, hE, ite_eq_right (show ¬(2 * k = 2 * r + 1) by omega)]
    rcases hk.lt_or_eq with h | rfl
    · rw [sg_lt h, ite_eq_right h.ne]; ring
    · simp [sg_self]
  · have hk : k ≤ r := by omega
    rw [ent11, ent10, hO]
    rcases hk.lt_or_eq with h | rfl
    · rw [sg_lt h, ite_eq_right h.ne, ite_eq_right (by omega)]; ring
    · simp [sg_self]; ring

lemma det_drop (u : ℚ) (hu : 1 ≤ u) (r : ℕ) (hd : (K u (2 * (2 * r + 2))).det ≠ 0) :
    (K u (2 * (2 * r + 1))).det = (K u (2 * (2 * r + 2))).det * (1 / (2 * (4 * u - 1))) ^ 2 := by
  have ht : 2 * u - 1 ≠ 0 := by linarith
  have ht4 : 4 * u - 1 ≠ 0 := by linarith
  let l : Fin (2 * r + 2) := Fin.last _
  let l' : Fin (2 * r + 2) := ⟨2 * r, by omega⟩
  let c : ℚ := 1 / (4 * (4 * u - 1))
  let δ : Fin (2 * r + 2) → ℚ := Pi.single l 1
  let p : Fin (2 * r + 2) → ℚ := c • (δ - Pi.single l' 1)
  have hp : (4 : ℚ) • (K (2 * u) (2 * (r + 1)) *ᵥ p) = δ - T (2 * (r + 1)) *ᵥ δ := by
    change (4 : ℚ) • (K (2 * u) (2 * r + 2) *ᵥ p) = δ - T (2 * r + 2) *ᵥ δ
    simp only [p, δ, mulVec_smul, mulVec_sub, mulVec_single_one]
    ext i
    have h1 := K_diff (2 * u) r i
    have h2 := T_col_last r i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, col_apply, Pi.single_apply]
    change 4 * (c * (K (2 * u) (2 * r + 2) i (Fin.last _) - K (2 * u) (2 * r + 2) i ⟨2 * r, by omega⟩))
      = (if i = Fin.last _ then 1 else 0) - T (2 * r + 2) i (Fin.last _)
    rw [h1, h2]
    simp only [c]
    field_simp
    ring
  let q := T (2 * (r + 1)) *ᵥ (p - (1 / (2 * (2 * u - 1))) • δ)
  have hs := solve u (r + 1) p δ δ q ht rfl hp
  let F : Fin (2 * (2 * r + 1)) ⊕ Fin 2 ≃ Fin (2 * r + 2) ⊕ Fin (2 * r + 2) :=
    (lastTwo (by ring)).trans (half (2 * r + 2)).symm
  have hF0 : F (Sum.inr 0) = Sum.inl l := by
    simp only [F, Equiv.trans_apply, Equiv.symm_apply_eq]
    ext; simp [half, l, lastTwo_inr]; try ring
  have hF1 : F (Sum.inr 1) = Sum.inr l := by
    simp only [F, Equiv.trans_apply, Equiv.symm_apply_eq]
    ext; simp [half, l, lastTwo_inr]; try ring
  have hm := minor ((K u (2 * (2 * r + 2))).submatrix (half _) (half _))
    (by rw [transpose_submatrix, K_skew]; rfl) (by rwa [det_submatrix_equiv_self]) F
    (Sum.elim (p + q) (p - q)) (by
      refine Eq.trans hs ?_
      rw [hF0]
      ext (i | i)
      · simp [δ, Pi.single_apply]; split_ifs <;> norm_num
      · simp)
  rw [det_submatrix_equiv_self, hF1] at hm
  have hsub : ((K u (2 * (2 * r + 2))).submatrix (half _) (half _)).submatrix
      (F ∘ Sum.inl) (F ∘ Sum.inl) = K u (2 * (2 * r + 1)) := by
    ext i j
    simp [F, K, lastTwo_inl]
  rw [hsub] at hm
  rw [hm]
  congr 2
  have hll : l ≠ l' := by simp [l, l', Fin.ext_iff]
  have hql : q l = -c := by
    have h1 : T (2 * r + 2) l l = 0 := by simp [T, sg_self]
    have h2 : T (2 * r + 2) l l' = 1 := by
      simp only [T, of_apply, l, l', Fin.val_last]
      rw [sg_gt (by omega), show 2 * r + 1 + 2 * r = 2 * (2 * r) + 1 by ring]
      simp [pow_succ, pow_mul]
    change (T (2 * r + 2) *ᵥ (p - (1 / (2 * (2 * u - 1))) • δ)) l = -c
    simp only [p, δ, mulVec_smul, mulVec_sub, mulVec_single_one, Pi.sub_apply, Pi.smul_apply,
      col_apply, smul_eq_mul, h1, h2]
    ring
  have hpl : p l = c := by simp [p, δ, Pi.single_apply, hll]
  simp only [Sum.elim_inr, Pi.sub_apply, hql, hpl, c]
  field_simp
  norm_num

/-! ### From 0-based to 1-based indices -/

/-- The 1-based matrix over `ℚ`. -/
def J (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℚ := of fun i j => ent 1 (i.val + 1) (j.val + 1)

lemma J_skew (n : ℕ) : (J n)ᵀ = -J n := by
  ext i j; simp [J, ent_swap 1 (i.val + 1) (j.val + 1)]

/-- Splits `Fin (N + 2)` into its interior and its two ends (last first). -/
def ends (N : ℕ) : Fin N ⊕ Fin 2 ≃ Fin (N + 2) where
  toFun := Sum.elim (fun i => ⟨i.val + 1, by omega⟩) (fun k => if k = 0 then Fin.last _ else 0)
  invFun i := if h0 : i.val = 0 then Sum.inr 1 else
    if h : i.val = N + 1 then Sum.inr 0 else Sum.inl ⟨i.val - 1, by omega⟩
  left_inv := by
    rintro (i | k)
    · have := i.2
      have h : ¬ (i.val = N) := by omega
      simp [h]
    · fin_cases k <;> simp
  right_inv := by
    intro i
    by_cases h0 : i.val = 0
    · simp only [h0, dite_eq_left]; ext; simp [h0]
    · by_cases h : i.val = N + 1
      · simp only [h0, h, dite_eq_left]; ext; simp [h]
      · simp only [h0, h, dite_eq_right, not_false_iff]; ext; simp; omega

lemma det_ends (r : ℕ) (hd : (K 1 (2 * (2 * r + 2))).det ≠ 0) (hd2 : (K 2 (2 * r + 2)).det ≠ 0) :
    (J (2 * r + 1)).det = (K 1 (2 * (2 * r + 2))).det / 4 := by
  let l : Fin (2 * r + 2) := Fin.last _
  let δ : Fin (2 * r + 2) → ℚ := Pi.single l 1
  let R := K 2 (2 * r + 2)
  have hu : IsUnit R.det := isUnit_iff_ne_zero.2 hd2
  let p : Fin (2 * r + 2) → ℚ := R⁻¹ *ᵥ ((-1 / 4 : ℚ) • chi _)
  have hRp : R *ᵥ p = (-1 / 4 : ℚ) • chi _ := by
    simp only [p]; rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hTδ : T (2 * r + 2) *ᵥ δ = -chi _ - δ := by
    ext i
    simp only [δ, mulVec_single_one, col_apply, Pi.sub_apply, Pi.neg_apply, Pi.single_apply]
    exact T_col_last r i
  have hchi : chi _ ⬝ᵥ p = 0 := by
    have h1 : p ⬝ᵥ (R *ᵥ p) = 0 := by
      have h2 : p ⬝ᵥ (R *ᵥ p) = -(p ⬝ᵥ (R *ᵥ p)) := by
        conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
        rw [show Rᵀ = -R from K_skew 2 _, neg_mulVec, dotProduct_neg]
      linarith
    rw [hRp, dotProduct_smul, dotProduct_comm] at h1
    simpa using h1
  have hp : (4 : ℚ) • (K (2 * 1) (2 * (r + 1)) *ᵥ p) = δ - T (2 * (r + 1)) *ᵥ (-δ) := by
    change (4 : ℚ) • (K (2 * 1) (2 * r + 2) *ᵥ p) = δ - T (2 * r + 2) *ᵥ (-δ)
    rw [mulVec_neg, hTδ, show (2 * 1 : ℚ) = 2 by norm_num, show K 2 (2 * r + 2) = R from rfl, hRp,
      smul_smul]
    ext i; simp; try ring
  let q := T (2 * (r + 1)) *ᵥ (p - (1 / (2 * (2 * 1 - 1)) : ℚ) • (-δ))
  have hs := solve 1 (r + 1) p (-δ) δ q (by norm_num) rfl hp
  let F : Fin (2 * (2 * r + 1)) ⊕ Fin 2 ≃ Fin (2 * r + 2) ⊕ Fin (2 * r + 2) :=
    ((ends _).trans (finCongr (by ring))).trans (half (2 * r + 2)).symm
  have hF0 : F (Sum.inr 0) = Sum.inr l := by
    simp only [F, Equiv.trans_apply, Equiv.symm_apply_eq]
    ext; simp [half, l, ends]; try ring
  have hF1 : F (Sum.inr 1) = Sum.inl 0 := by
    simp only [F, Equiv.trans_apply, Equiv.symm_apply_eq]
    ext; simp [half, ends]
  have hm := minor ((K 1 (2 * (2 * r + 2))).submatrix (half _) (half _))
    (by rw [transpose_submatrix, K_skew]; rfl) (by rwa [det_submatrix_equiv_self]) F
    (Sum.elim (p + q) (p - q)) (by
      refine Eq.trans hs ?_
      rw [hF0]
      ext (i | i)
      · simp
      · simp [δ, Pi.single_apply]; split_ifs <;> norm_num)
  rw [det_submatrix_equiv_self, hF1] at hm
  have hsub : ((K 1 (2 * (2 * r + 2))).submatrix (half _) (half _)).submatrix
      (F ∘ Sum.inl) (F ∘ Sum.inl) = J (2 * r + 1) := by
    ext i j
    simp [F, K, J, ends]
  rw [hsub] at hm
  rw [hm]
  have hTp : (T (2 * r + 2) *ᵥ p) 0 = - p 0 := by
    have : (T (2 * r + 2) *ᵥ p) 0 = chi _ ⬝ᵥ p - p 0 := by
      simp only [mulVec, dotProduct]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (n := 2 * r + 1)]
      simp [T, chi, sg]
    rw [this, hchi, zero_sub]
  have hq0 : q 0 = -p 0 - 1 / 2 := by
    change (T (2 * r + 2) *ᵥ (p - (1 / (2 * (2 * 1 - 1)) : ℚ) • (-δ))) 0 = _
    have h0 : (0 : Fin (2 * r + 2)) ≠ l := by simp [l, Fin.ext_iff]
    rw [mulVec_sub, mulVec_smul, mulVec_neg, hTδ, Pi.sub_apply, hTp]
    simp [chi, δ, Pi.single_apply, h0]
    ring
  simp only [Sum.elim_inl, Pi.add_apply, hq0]
  ring

/-- The explicit solution of `J y = 6 e` for odd size, extended by zero to `0..2n+1`. -/
def z (r : ℕ) (j : ℕ) : ℚ :=
  if j = 0 ∨ j = 1 then 0 else if j < 4 * r then (if j % 2 = 0 then 2 else -2) * (-1) ^ (j / 2)
  else if j = 4 * r then -1 else if j = 4 * r + 2 then 1 else 0

lemma sum_pairs (f : ℕ → ℚ) (m : ℕ) :
    ∑ j ∈ range (2 * m), f j = ∑ b ∈ range m, (f (2 * b) + f (2 * b + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

lemma z_sum (r i : ℕ) (hr : 1 ≤ r) (h1 : 1 ≤ i) (h2 : i ≤ 4 * r + 2) :
    ∑ j ∈ range (2 * (2 * r + 2)), ent 1 i j * z r j = if i = 4 * r + 1 then 6 else 0 := by
  have hz : ∀ b, 1 ≤ b → b < 2 * r →
      z r (2 * b) = 2 * (-1) ^ b ∧ z r (2 * b + 1) = -2 * (-1) ^ b := by
    intro b hb hb'
    have e1 : 2 * b / 2 = b := by omega
    have e2 : (2 * b + 1) / 2 = b := by omega
    have e3 : 2 * b % 2 = 0 := by omega
    have e4 : ¬ (2 * b + 1) % 2 = 0 := by omega
    constructor
    · unfold z; rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left e3, e1]
    · unfold z; rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right e4, e2]
  have z0 : z r (2 * 0) = 0 ∧ z r (2 * 0 + 1) = 0 := by simp [z]
  have za : z r (2 * (2 * r)) = -1 := by
    unfold z; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have zb : z r (2 * (2 * r) + 1) = 0 := by
    unfold z; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have zc : z r (2 * (2 * r + 1)) = 1 := by
    unfold z; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have zd : z r (2 * (2 * r + 1) + 1) = 0 := by
    unfold z; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [sum_pairs, sum_range_succ, sum_range_succ, za, zb, zc, zd]
  have hmid : ∑ b ∈ range (2 * r), (ent 1 i (2 * b) * z r (2 * b) + ent 1 i (2 * b + 1) * z r (2 * b + 1))
      = 2 * ∑ b ∈ range (2 * r), (ent 1 i (2 * b) - ent 1 i (2 * b + 1)) * (-1) ^ b
        - 2 * (ent 1 i (2 * 0) - ent 1 i (2 * 0 + 1)) := by
    obtain ⟨k, hk⟩ : ∃ k, 2 * r = k + 1 := ⟨2 * r - 1, by omega⟩
    rw [hk, sum_range_succ', sum_range_succ', z0.1, z0.2]
    have : ∀ b ∈ range k, ent 1 i (2 * (b + 1)) * z r (2 * (b + 1))
        + ent 1 i (2 * (b + 1) + 1) * z r (2 * (b + 1) + 1)
        = 2 * ((ent 1 i (2 * (b + 1)) - ent 1 i (2 * (b + 1) + 1)) * (-1) ^ (b + 1)) := by
      intro b hb
      have hb := mem_range.1 hb
      obtain ⟨e1, e2⟩ := hz (b + 1) (by omega) (by omega)
      rw [e1, e2]; ring
    rw [sum_congr rfl this, ← mul_sum]; ring
  rw [hmid]
  obtain ⟨c, rfl | rfl⟩ : ∃ c, i = 2 * c ∨ i = 2 * c + 1 := ⟨i / 2, by omega⟩
  · have hc : 1 ≤ c := by omega
    have hdiff : ∀ b, ent 1 (2 * c) (2 * b) - ent 1 (2 * c) (2 * b + 1)
        = -sg c b - if c = b then 1 else 0 := fun b => by rw [ent00, ent01]; ring
    have hsum : ∑ b ∈ range (2 * r), (ent 1 (2 * c) (2 * b) - ent 1 (2 * c) (2 * b + 1)) * (-1) ^ b
        = -(if c < 2 * r then -1 else 0) - if c < 2 * r then (-1) ^ c else 0 := by
      rw [← altsg r c, ← sum_neg_distrib]
      have : (if c < 2 * r then (-1 : ℚ) ^ c else 0)
          = ∑ b ∈ range (2 * r), if c = b then (-1) ^ b else 0 := by
        rw [sum_ite_eq]; simp
      rw [this, ← sum_sub_distrib]
      refine sum_congr rfl fun b _ => ?_
      rw [hdiff]; split_ifs <;> ring
    rw [hsum, hdiff, sg_gt (show 0 < c by omega), ite_eq_right (show c ≠ 0 by omega), ite_eq_right (show ¬ 2 * c = 4 * r + 1 by omega)]
    by_cases h : c < 2 * r
    · have hpair := K_diff 1 r ⟨c, by omega⟩
      have h1 : ent 1 (2 * c) (2 * (2 * r + 1)) - ent 1 (2 * c) (2 * (2 * r)) = 2 * (-1) ^ c := by
        simp only [K, chi, of_apply, Fin.val_last, Fin.ext_iff, ite_eq_right (show c ≠ 2 * r + 1 by omega)]
          at hpair
        rw [ent00, ent00]
        simp only [ent] at hpair
        linear_combination 2 * hpair
      rw [ite_eq_left h, ite_eq_left h]
      linear_combination h1
    · rw [ite_eq_right h, ite_eq_right h]
      have x1 : (2 * r) ^^^ (2 * r + 1) = 1 := by rw [xor01]; simp
      have x2 : (2 * r + 1) ^^^ (2 * r) = 1 := by rw [xor10]; simp
      obtain rfl | rfl : c = 2 * r ∨ c = 2 * r + 1 := by omega
      · rw [ent00, ent00, sg_self, sg_lt (by omega), x1]; norm_num
      · rw [ent00, ent00, sg_self, sg_gt (by omega), x2]; norm_num
  · have hdiff : ∀ b, ent 1 (2 * c + 1) (2 * b) - ent 1 (2 * c + 1) (2 * b + 1)
        = sg c b - if c = b then 1 else 0 := fun b => by rw [ent10, ent11]; ring
    have hsum : ∑ b ∈ range (2 * r),
        (ent 1 (2 * c + 1) (2 * b) - ent 1 (2 * c + 1) (2 * b + 1)) * (-1) ^ b
        = (if c < 2 * r then -1 else 0) - if c < 2 * r then (-1) ^ c else 0 := by
      rw [← altsg r c]
      have : (if c < 2 * r then (-1 : ℚ) ^ c else 0)
          = ∑ b ∈ range (2 * r), if c = b then (-1) ^ b else 0 := by
        rw [sum_ite_eq]; simp
      rw [this, ← sum_sub_distrib]
      refine sum_congr rfl fun b _ => ?_
      rw [hdiff]; split_ifs <;> ring
    rw [hsum, hdiff]
    have x1 : (2 * r) ^^^ (2 * r + 1) = 1 := by rw [xor01]; simp
    by_cases h : c < 2 * r
    · have hpair := K_diff 1 r ⟨c, by omega⟩
      have h1 : ent 1 (2 * c + 1) (2 * (2 * r + 1)) - ent 1 (2 * c + 1) (2 * (2 * r))
          = 2 * (-1) ^ c := by
        simp only [K, chi, of_apply, Fin.val_last, Fin.ext_iff, ite_eq_right (show c ≠ 2 * r + 1 by omega)]
          at hpair
        rw [ent10, ent10, sg_lt h, sg_lt (show c < 2 * r + 1 by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        simp only [ent, sg_lt h, sg_lt (show c < 2 * r + 1 by omega)] at hpair
        linear_combination 2 * hpair
      rw [ite_eq_left h, ite_eq_left h, ite_eq_right (show ¬ 2 * c + 1 = 4 * r + 1 by omega)]
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · simp only [sg_self, ite_true]; simp at h1 ⊢; linear_combination h1
      · rw [sg_gt hc, ite_eq_right (show ¬ c = 0 by omega)]; linear_combination h1
    · obtain rfl : c = 2 * r := by omega
      rw [ite_eq_right h, ite_eq_right h, ite_eq_left (show 2 * (2 * r) + 1 = 4 * r + 1 by ring), sg_gt (show 0 < 2 * r by omega),
        ite_eq_right (show 2 * r ≠ 0 by omega), ent10, ent10, sg_self, sg_lt (by omega), x1,
        ite_eq_right (show 2 * r ≠ 2 * r + 1 by omega)]
      norm_num

lemma det_J_drop (r : ℕ) (hr : 1 ≤ r) (hd : (J (2 * r + 1)).det ≠ 0) :
    (J (2 * r)).det = (J (2 * r + 1)).det / 36 := by
  let F : Fin (2 * (2 * r)) ⊕ Fin 2 ≃ Fin (2 * (2 * r + 1)) :=
    lastTwo (by ring)
  have hF0 : (F (Sum.inr 0)).val = 4 * r := by simp [F, lastTwo_inr]; ring
  have hF1 : (F (Sum.inr 1)).val = 4 * r + 1 := by simp [F, lastTwo_inr]; ring
  have hm := minor (J (2 * r + 1)) (J_skew _) hd F (fun j => z r (j.val + 1) / 6) (by
    ext i
    have hi := i.2
    have h := z_sum r (i.val + 1) hr (by omega) (by omega)
    rw [show 2 * (2 * r + 2) = 2 * (2 * r + 1) + 1 + 1 by ring, sum_range_succ, sum_range_succ',
      show z r 0 = 0 by simp [z], show z r (2 * (2 * r + 1) + 1) = 0 by
        unfold z; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)],
      mul_zero, mul_zero, add_zero, add_zero] at h
    simp only [mulVec, dotProduct, J, of_apply, Pi.single_apply, Fin.ext_iff, hF0]
    rw [Fin.sum_univ_eq_sum_range (fun j => ent 1 (i.val + 1) (j + 1) * (z r (j + 1) / 6))]
    simp only [← mul_div_assoc]
    rw [← sum_div, h]
    by_cases hi4 : i.val = 4 * r
    · simp [hi4]
    · rw [ite_eq_right (by omega), ite_eq_right hi4]; norm_num)
  have hsub : (J (2 * r + 1)).submatrix (F ∘ Sum.inl) (F ∘ Sum.inl) = J (2 * r) := by
    ext i j; simp [F, J, lastTwo_inl]
  rw [hsub, hF1, show z r (4 * r + 1 + 1) = 1 by
    unfold z; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]] at hm
  rw [hm]; ring

/-! ### The closed product -/

lemma e_pos (n : ℕ) : (1 : ℚ) ≤ e n := by
  unfold e; push_cast; exact one_le_pow₀ (by norm_num)
lemma e_odd (n : ℕ) : e (2 * n + 1) = 1 := by
  unfold e; rw [padicValNat.eq_zero_of_not_dvd (by omega), pow_zero]
lemma e_two (n : ℕ) (hn : n ≠ 0) : e (2 * n) = 2 * e n := by
  unfold e; rw [padicValNat.mul (by norm_num) hn, padicValNat.self (by norm_num), pow_add, pow_one]

def g (u : ℚ) (j : ℕ) : ℚ :=
  if j = 0 then 2 * u - 1 else 2 * (2 * u - 1) * (4 * u * e j - 1) / (2 * u * e j - 1)
def P (u : ℚ) (n : ℕ) : ℚ := ∏ j ∈ range n, g u j

lemma g_pos (u : ℚ) (hu : 1 ≤ u) (j : ℕ) : 0 < g u j := by
  unfold g
  have h : 1 ≤ u * e j := one_le_mul_of_one_le_of_one_le hu (e_pos j)
  split_ifs
  · linarith
  · refine div_pos (mul_pos ?_ ?_) ?_ <;> nlinarith
lemma P_pos (u : ℚ) (hu : 1 ≤ u) (n : ℕ) : 0 < P u n := prod_pos fun j _ => g_pos u hu j

lemma g_odd (u : ℚ) (hu : 1 ≤ u) (i : ℕ) : g u (2 * i + 1) = 2 * (4 * u - 1) := by
  have : 2 * u - 1 ≠ 0 := by linarith
  unfold g; rw [ite_eq_right (by omega), e_odd]; push_cast; field_simp

lemma g_mul (u : ℚ) (hu : 1 ≤ u) (i : ℕ) :
    g u (2 * i) * g u (2 * i + 1) = 2 * (2 * u - 1) * g (2 * u) i := by
  rw [g_odd u hu]
  unfold g
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp; ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), e_two i (by omega)]
    have h : 1 ≤ u * e i := one_le_mul_of_one_le_of_one_le hu (e_pos i)
    have h1 : 4 * u * e i - 1 ≠ 0 := by nlinarith
    have h2 : 2 * u * (2 * e i) - 1 ≠ 0 := by nlinarith
    have h3 : 2 * (2 * u) * e i - 1 ≠ 0 := by nlinarith
    push_cast
    field_simp
    ring

lemma P_two (u : ℚ) (hu : 1 ≤ u) (i : ℕ) : P u (2 * i) = (2 * (2 * u - 1)) ^ i * P (2 * u) i := by
  induction i with
  | zero => simp [P]
  | succ i ih =>
    have h1 : P u (2 * (i + 1)) = P u (2 * i) * (g u (2 * i) * g u (2 * i + 1)) := by
      unfold P; rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, prod_range_succ, prod_range_succ]; ring
    have h2 : P (2 * u) (i + 1) = P (2 * u) i * g (2 * u) i := by unfold P; rw [prod_range_succ]
    rw [h1, h2, ih, g_mul u hu]; ring

theorem det_K (n : ℕ) : ∀ u : ℚ, 1 ≤ u → (K u (2 * n)).det = P u n ^ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu
    have even : ∀ i, i < n → (K u (2 * (2 * i))).det = P u (2 * i) ^ 2 := by
      intro i hi
      rw [det_half, ih i hi (2 * u) (by linarith), P_two u hu]; ring
    obtain ⟨i, rfl | rfl⟩ : ∃ i, n = 2 * i ∨ n = 2 * i + 1 := ⟨n / 2, by omega⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [P]
      · exact even i (by omega)
    · rcases Nat.eq_zero_or_pos i with rfl | hi
      · change (K u 2).det = _
        rw [det_fin_two]
        simp [K, ent, sg, P, g]; ring
      · have h := even (i + 1) (by omega)
        rw [show 2 * (i + 1) = 2 * i + 2 by ring] at h
        have hpos := P_pos u hu (2 * i + 2)
        have hP : P u (2 * i + 2) = P u (2 * i + 1) * (2 * (4 * u - 1)) := by
          unfold P; rw [prod_range_succ, g_odd u hu]
        rw [det_drop u hu i (by rw [h]; positivity), h, hP]
        have : 4 * u - 1 ≠ 0 := by linarith
        field_simp

theorem det_J (n : ℕ) (hn : 1 ≤ n) : (J n).det = (P 1 (n + 1) / 2) ^ 2 := by
  have odd : ∀ r, (J (2 * r + 1)).det = (P 1 (2 * r + 2) / 2) ^ 2 := by
    intro r
    have h1 := det_K (2 * r + 2) 1 le_rfl
    have h2 := det_K (r + 1) 2 (by norm_num)
    have p1 := P_pos 1 le_rfl (2 * r + 2)
    have p2 := P_pos 2 (by norm_num) (r + 1)
    rw [det_ends r (by rw [h1]; positivity)
      (by rw [show 2 * r + 2 = 2 * (r + 1) by ring, h2]; positivity), h1]
    ring
  obtain ⟨r, rfl | rfl⟩ : ∃ r, n = 2 * r ∨ n = 2 * r + 1 := ⟨n / 2, by omega⟩
  · have p1 := P_pos 1 le_rfl (2 * r + 2)
    rw [det_J_drop r (by omega) (by rw [odd]; positivity), odd]
    have hP : P 1 (2 * r + 2) = P 1 (2 * r + 1) * 6 := by
      unfold P; rw [prod_range_succ, g_odd 1 le_rfl]; norm_num
    rw [hP]; ring
  · exact odd r

lemma M_cast (n : ℕ) : ((M n).det : ℚ) = (J n).det := by
  have : J n = (M n).map (Int.castRingHom ℚ) := by
    ext i j
    simp only [J, M, ent, sg, of_apply, map_apply, Fin.lt_def]
    split_ifs <;> first | omega | simp
  rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl

theorem det_M (n : ℕ) (hn : 1 ≤ n) : ((M n).det : ℚ) = (P 1 (n + 1) / 2) ^ 2 := by
  rw [M_cast, det_J n hn]

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : a n = ((P 1 (n + 1) / 2 : ℚ) : ℝ) := by
  have h : ((M n).det : ℝ) = ((P 1 (n + 1) / 2 : ℚ) : ℝ) ^ 2 := by
    have h := congrArg (Rat.cast : ℚ → ℝ) (det_M n hn)
    rw [Rat.cast_pow] at h
    rw [← h]; norm_cast
  have hp := P_pos 1 le_rfl (n + 1)
  rw [a, h, Real.sqrt_sq (by exact_mod_cast (by positivity : (0 : ℚ) ≤ P 1 (n + 1) / 2))]

/-- The determinant is a perfect square of `a n`, which is positive. -/
theorem a_sq (n : ℕ) : 0 < a n ∧ a n ^ 2 = ((M n).det : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a]
  · have hp := P_pos 1 le_rfl (n + 1)
    have h : 0 < a n := by rw [a_eq n hn]; exact_mod_cast (by positivity : (0 : ℚ) < P 1 (n + 1) / 2)
    exact ⟨h, Real.sq_sqrt (Real.sqrt_pos.1 h).le⟩

/-- **The conjecture in A359335.** -/
theorem a359335 (n : ℕ) (hn : 1 < n) :
    a n / a (n - 1) = 2 * (4 * (e n : ℝ) - 1) / (2 * (e n : ℝ) - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, a_eq _ (by omega), a_eq k (by omega)]
  have hP : P 1 (k + 1 + 1) = P 1 (k + 1) * g 1 (k + 1) := by unfold P; rw [prod_range_succ]
  have hp := P_pos 1 le_rfl (k + 1)
  have h : (P 1 (k + 1 + 1) / 2) / (P 1 (k + 1) / 2) = 2 * (4 * (e (k + 1) : ℚ) - 1) / (2 * e (k + 1) - 1) := by
    rw [hP]
    have : g 1 (k + 1) = 2 * (4 * (e (k + 1) : ℚ) - 1) / (2 * e (k + 1) - 1) := by
      unfold g; rw [ite_eq_right (by omega)]; norm_num
    rw [← this]; field_simp
  exact_mod_cast h

/-- First terms, against the published data 1, 3, 14, 84. -/
theorem a_values : a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 14 ∧ a 3 = 84 := by
  have e2 : e 2 = 2 := by have := e_two 1 (by norm_num); have h := e_odd 0; simp at this h; rw [this, h]
  have e1 : e 1 = 1 := e_odd 0
  have e3 : e 3 = 1 := e_odd 1
  refine ⟨by simp [a], ?_, ?_, ?_⟩ <;> rw [a_eq _ (by norm_num)] <;>
    norm_num [P, g, prod_range_succ, e1, e2, e3]

end XorPfaffian

#print axioms XorPfaffian.a359335
#print axioms XorPfaffian.a_sq
#print axioms XorPfaffian.a_values
