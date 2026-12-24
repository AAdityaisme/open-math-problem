/-
  Exact-arithmetic certificate of Theorems H and I of proof.md, Sections 10.4-10.5
  (the Lean counterpart of scripts/anchor_a.py).

  * Lemma 7.1 of proof.md: `7 b_{2k} ≤ 19·2^k`, `7 b_{2k+1} ≤ 27·2^k`, via the recurrence (8.1)
    `b_j = b_{j-3} + g_j`, itself obtained by unfolding the mutual definitions of `b, c, d`.
  * The sub-solution `θ̃_m = (99/100) α*_θ 2^⌊m/2⌋` of the anchor system (10.3), scaled by 1200,
    proved below the exact values for every level `m ≥ 20` (base `m = 20` by evaluation,
    step by monotonicity of the recursion, i.e. `omega` on the unfolded step).
  * Small cases by kernel evaluation (`decide`).
-/
import Mehiri.Seqs

namespace Mehiri

/-! ## The candidate recurrences -/

theorem h3_add_one (k : ℕ) : h3 k + 1 = 2 ^ k := by
  unfold h3; have := Nat.one_le_two_pow (n := k); omega

theorem b_even_eq (k : ℕ) : b (2 * k + 2) = c (2 * k + 1) + h3 k + 1 := by
  have h : (2 * k + 1) / 2 = k := by omega
  rw [b, if_pos (by omega), h]

theorem b_odd_eq (k : ℕ) : b (2 * k + 3) = d (2 * k + 2) + h3 (k + 1) + 1 := by
  have h : (2 * k + 2) / 2 = k + 1 := by omega
  rw [b, if_neg (by omega), h]

theorem c_odd_eq (k : ℕ) : c (2 * k + 3) = b (2 * k + 1) + 2 * h3 (k + 1) + h3 k + 2 := by
  have h : (2 * k + 2) / 2 = k + 1 := by omega
  have h' : (2 * k + 1) / 2 = k := by omega
  rw [c, if_neg (by omega), h, h']

theorem d_even_eq (k : ℕ) : d (2 * k + 2) = b (2 * k) + 3 * h3 k + 2 := by
  have h : (2 * k) / 2 = k := by omega
  rw [d, if_pos (by omega), h]

/-- (8.1), even index: `b_{2k+4} = b_{2k+1} + 7·2^k - 1`. -/
theorem b_rec_even_aa (k : ℕ) : b (2 * k + 4) + 1 = b (2 * k + 1) + 7 * 2 ^ k := by
  have h1 := b_even_eq (k + 1)
  rw [show 2 * (k + 1) + 2 = 2 * k + 4 by ring, show 2 * (k + 1) + 1 = 2 * k + 3 by ring] at h1
  have h2 := c_odd_eq k
  have e1 := h3_add_one k
  have e2 := h3_add_one (k + 1)
  rw [pow_succ] at e2
  omega

/-- (8.1), odd index: `b_{2k+3} = b_{2k} + 5·2^k - 1`. -/
theorem b_rec_odd_aa (k : ℕ) : b (2 * k + 3) + 1 = b (2 * k) + 5 * 2 ^ k := by
  have h1 := b_odd_eq k
  have h2 := d_even_eq k
  have e1 := h3_add_one k
  have e2 := h3_add_one (k + 1)
  rw [pow_succ] at e2
  omega

/-- `c_{2k+3} = b_{2k+1} + 5·2^k - 1`. -/
theorem c_odd_rec (k : ℕ) : c (2 * k + 3) + 1 = b (2 * k + 1) + 5 * 2 ^ k := by
  have h2 := c_odd_eq k
  have e1 := h3_add_one k
  have e2 := h3_add_one (k + 1)
  rw [pow_succ] at e2
  omega

/-- `d_{2k+2} = b_{2k} + 3·2^k - 1`. -/
theorem d_even_rec (k : ℕ) : d (2 * k + 2) + 1 = b (2 * k) + 3 * 2 ^ k := by
  have h2 := d_even_eq k
  have e1 := h3_add_one k
  omega

/-- Lemma 7.1 of proof.md: `b_{2k} ≤ (19/7)·2^k` and `b_{2k+1} ≤ (27/7)·2^k`. -/
theorem b_upper (k : ℕ) : 7 * b (2 * k) ≤ 19 * 2 ^ k ∧ 7 * b (2 * k + 1) ≤ 27 * 2 ^ k := by
  have key : ∀ k, 7 * b (2 * k) ≤ 19 * 2 ^ k ∧ 7 * b (2 * k + 1) ≤ 27 * 2 ^ k ∧
      7 * b (2 * k + 2) ≤ 19 * 2 ^ (k + 1) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      have r1 := b_rec_odd_aa k
      have r2 := b_rec_even_aa k
      have p1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have p2 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by rw [pow_succ, pow_succ]; ring
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, show 2 * k + 2 + 1 = 2 * k + 3 by ring,
        show 2 * k + 2 + 2 = 2 * k + 4 by ring, p2]
      rw [p1] at h2 ⊢
      omega
  exact ⟨(key k).1, (key k).2.1⟩

/-! ## The anchor system: one step, and the sub-solution -/

theorem anc_step (j x y : ℕ) (hx : 2 ^ (j / 2) = x) (hy : 2 ^ ((j + 1) / 2) = y) :
    (anc (j + 2)).U = 1 + min (min ((anc (j + 1)).U + 2 * x - 1) ((anc (j + 1)).W + x - 1))
        (min ((anc (j + 1)).Y + x - 1) ((anc (j + 1)).Z + x)) ∧
    (anc (j + 2)).W = (anc (j + 1)).β + 2 * x ∧
    (anc (j + 2)).Y = y + 1 + min (min ((anc (j + 1)).U + 2 * x - 1) ((anc (j + 1)).W + x))
        (min ((anc (j + 1)).Y + x) ((anc (j + 1)).Z + x)) ∧
    (anc (j + 2)).Z = (anc (j + 1)).β + y + 2 * x ∧
    (anc (j + 2)).β = min (y + min (min ((anc (j + 1)).U + x - 1) ((anc (j + 1)).W + 2 * x - 1))
        (min ((anc (j + 1)).Y + x) ((anc (j + 1)).Z + x - 1))) ((anc (j + 1)).β + 2 * y) := by
  subst hx hy
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Sub-solution at an even level `2k`: `1200 θ_{2k} ≥ 1188 α*_θ(even) 2^k`. -/
def GE (k : ℕ) : Prop :=
  2772 * 2 ^ k ≤ 1200 * (anc (2 * k)).U ∧ 3465 * 2 ^ k ≤ 1200 * (anc (2 * k)).W ∧
  3366 * 2 ^ k ≤ 1200 * (anc (2 * k)).Y ∧ 4059 * 2 ^ k ≤ 1200 * (anc (2 * k)).Z ∧
  3168 * 2 ^ k ≤ 1200 * (anc (2 * k)).β

/-- Sub-solution at an odd level `2k+1`: `1200 θ_{2k+1} ≥ 1188 α*_θ(odd) 2^k`. -/
def GO (k : ℕ) : Prop :=
  3960 * 2 ^ k ≤ 1200 * (anc (2 * k + 1)).U ∧ 4356 * 2 ^ k ≤ 1200 * (anc (2 * k + 1)).W ∧
  5148 * 2 ^ k ≤ 1200 * (anc (2 * k + 1)).Y ∧ 5544 * 2 ^ k ≤ 1200 * (anc (2 * k + 1)).Z ∧
  4554 * 2 ^ k ≤ 1200 * (anc (2 * k + 1)).β

set_option maxRecDepth 100000 in
theorem GE_base : GE 10 := by unfold GE; decide

theorem pow_ge_1024 {i : ℕ} (hi : 10 ≤ i) : 1024 ≤ 2 ^ i :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hi)

/-- The step of the anchor recursion, abstractly, odd level → even level (`x = y = Q`). -/
theorem step_odd_even (U W Y Z β Q : ℕ) (hQ : 1024 ≤ Q)
    (hU : 3960 * Q ≤ 1200 * U) (hW : 4356 * Q ≤ 1200 * W) (hY : 5148 * Q ≤ 1200 * Y)
    (hZ : 5544 * Q ≤ 1200 * Z) (hB : 4554 * Q ≤ 1200 * β) :
    2772 * (2 * Q) ≤ 1200 * (1 + min (min (U + 2 * Q - 1) (W + Q - 1)) (min (Y + Q - 1) (Z + Q))) ∧
    3465 * (2 * Q) ≤ 1200 * (β + 2 * Q) ∧
    3366 * (2 * Q) ≤ 1200 * (Q + 1 + min (min (U + 2 * Q - 1) (W + Q)) (min (Y + Q) (Z + Q))) ∧
    4059 * (2 * Q) ≤ 1200 * (β + Q + 2 * Q) ∧
    3168 * (2 * Q) ≤ 1200 * min (Q + min (min (U + Q - 1) (W + 2 * Q - 1)) (min (Y + Q) (Z + Q - 1)))
      (β + 2 * Q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The step of the anchor recursion, abstractly, even level → odd level (`x = Q`, `y = 2Q`). -/
theorem step_even_odd (U W Y Z β Q : ℕ) (hQ : 512 ≤ Q)
    (hU : 2772 * (2 * Q) ≤ 1200 * U) (hW : 3465 * (2 * Q) ≤ 1200 * W) (hY : 3366 * (2 * Q) ≤ 1200 * Y)
    (hZ : 4059 * (2 * Q) ≤ 1200 * Z) (hB : 3168 * (2 * Q) ≤ 1200 * β) :
    3960 * (2 * Q) ≤ 1200 * (1 + min (min (U + 2 * Q - 1) (W + Q - 1)) (min (Y + Q - 1) (Z + Q))) ∧
    4356 * (2 * Q) ≤ 1200 * (β + 2 * Q) ∧
    5148 * (2 * Q) ≤ 1200 * (2 * Q + 1 + min (min (U + 2 * Q - 1) (W + Q)) (min (Y + Q) (Z + Q))) ∧
    5544 * (2 * Q) ≤ 1200 * (β + 2 * Q + 2 * Q) ∧
    4554 * (2 * Q) ≤ 1200 * min (2 * Q + min (min (U + Q - 1) (W + 2 * Q - 1)) (min (Y + Q) (Z + Q - 1)))
      (β + 2 * (2 * Q)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Odd level `2i+1` → even level `2i+2`. -/
theorem GO_to_GE (i : ℕ) (hi : 10 ≤ i) (h : GO i) : GE (i + 1) := by
  obtain ⟨hU, hW, hY, hZ, hB⟩ := h
  obtain ⟨eU, eW, eY, eZ, eB⟩ := anc_step (2 * i) (2 ^ i) (2 ^ i)
    (by rw [show 2 * i / 2 = i by omega]) (by rw [show (2 * i + 1) / 2 = i by omega])
  have p : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  unfold GE
  rw [show 2 * (i + 1) = 2 * i + 2 by ring, p, eU, eW, eY, eZ, eB]
  exact step_odd_even _ _ _ _ _ _ (pow_ge_1024 hi) hU hW hY hZ hB

/-- Even level `2j+2` → odd level `2j+3`. -/
theorem GE_to_GO (j : ℕ) (hj : 9 ≤ j) (h : GE (j + 1)) : GO (j + 1) := by
  have hQ : 512 ≤ 2 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj)
  have p : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  obtain ⟨hU, hW, hY, hZ, hB⟩ := h
  obtain ⟨eU, eW, eY, eZ, eB⟩ := anc_step (2 * j + 1) (2 ^ j) (2 ^ (j + 1))
    (by rw [show (2 * j + 1) / 2 = j by omega]) (by rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega])
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, p] at hU hW hY hZ hB
  unfold GO
  rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, eU, eW, eY, eZ, eB, p]
  exact step_even_odd _ _ _ _ _ _ hQ hU hW hY hZ hB

/-- Step (ii) of Theorem H: the scaled sub-solution lies below the anchor system at every level `m ≥ 20`. -/
theorem sub_solution (k : ℕ) (hk : 10 ≤ k) : GE k ∧ GO k := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨GE_base, GE_to_GO 9 le_rfl GE_base⟩
  | succ k hk ih =>
    have h1 := GO_to_GE k hk ih.2
    exact ⟨h1, GE_to_GO k (by omega) h1⟩

/-! ## Theorem H, arithmetic part -/

theorem lt_detAlb (m X P t : ℕ) (hX : 2 ^ ((m + 1) / 2 - 1) = X) (hP : 2 ^ (m / 2) = P)
    (h : t < 1 + P + min (min (min ((anc m).U + (anc m).Z) ((anc m).U + (anc m).Y + 1))
        (min (2 * (anc m).U + X - 1) ((anc m).U + (anc m).W + X)))
      (min (min (2 * (anc m).W + 1) ((anc m).W + (anc m).Y + X))
        (min (min ((anc m).W + (anc m).Z + X) (2 * (anc m).Y + X))
          (min ((anc m).Y + (anc m).Z + X) (2 * (anc m).Z + X - 1))))) :
    t < detAlb m := by
  subst hX hP; exact h

theorem thmH_small : ∀ m < 21, 1 ≤ m → 2 * b m + 1 < detAlb m := by decide

theorem thmH_arith : ∀ m, 1 ≤ m → 2 * b m + 1 < detAlb m := by
  intro m hm
  by_cases hs : m < 21
  · exact thmH_small m hs hm
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · -- m = 2k = 2(j+1)
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hQ := pow_ge_1024 (show 10 ≤ j by omega)
    have p : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    obtain ⟨hU, hW, hY, hZ, -⟩ := (sub_solution (j + 1) (by omega)).1
    have hb := (b_upper (j + 1)).1
    rw [p] at hU hW hY hZ hb
    refine lt_detAlb _ (2 ^ j) (2 * 2 ^ j) _
      (by rw [show (2 * (j + 1) + 1) / 2 - 1 = j by omega])
      (by rw [show 2 * (j + 1) / 2 = j + 1 by omega, p]) ?_
    generalize anc (2 * (j + 1)) = s at *
    omega
  · -- m = 2k+1
    have hQ := pow_ge_1024 (show 10 ≤ k by omega)
    obtain ⟨hU, hW, hY, hZ, -⟩ := (sub_solution k (by omega)).2
    have hb := (b_upper k).2
    refine lt_detAlb _ (2 ^ k) (2 ^ k) _
      (by rw [show (2 * k + 1 + 1) / 2 - 1 = k by omega])
      (by rw [show (2 * k + 1) / 2 = k by omega]) ?_
    generalize anc (2 * k + 1) = s at *
    omega

/-! ## Theorem I, arithmetic part -/

theorem thmI_b_small : ∀ n < 22, 2 ≤ n → b n < beta (n - 1) + 2 ^ ((n - 1) / 2 + 1) := by decide

theorem thmI_arith_b : ∀ n, 2 ≤ n → b n < beta (n - 1) + 2 ^ ((n - 1) / 2 + 1) := by
  intro n hn
  by_cases hs : n < 22
  · exact thmI_b_small n hs hn
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hQ := pow_ge_1024 (show 10 ≤ j by omega)
    have p : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    have hB := (sub_solution j (by omega)).2.2.2.2.2
    have hb := (b_upper (j + 1)).1
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show (2 * j + 1) / 2 + 1 = j + 1 by omega, beta]
    rw [p] at hb ⊢
    omega
  · have hQ := pow_ge_1024 (show 10 ≤ k by omega)
    have p : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hB := (sub_solution k (by omega)).1.2.2.2.2
    have hb := (b_upper k).2
    rw [show 2 * k + 1 - 1 = 2 * k by omega, show 2 * k / 2 + 1 = k + 1 by omega, beta, p]
    omega

theorem thmI_c_small : ∀ k < 10, 1 ≤ k → c (2 * k + 1) + 1 < beta (2 * k) + 3 * 2 ^ k := by decide

theorem thmI_arith_c : ∀ k, 1 ≤ k → c (2 * k + 1) + 1 < beta (2 * k) + 3 * 2 ^ k := by
  intro k hk
  by_cases hs : k < 10
  · exact thmI_c_small k hs hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hQ := Nat.one_le_two_pow (n := j)
  have p : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have hB := (sub_solution (j + 1) (by omega)).1.2.2.2.2
  have hb := (b_upper j).2
  have hc := c_odd_rec j
  rw [show 2 * (j + 1) + 1 = 2 * j + 3 by ring, beta]
  rw [p] at hB ⊢
  omega

theorem thmI_d_small : ∀ k < 11, 1 ≤ k → d (2 * k) + 1 < beta (2 * k - 1) + 2 ^ (k + 1) := by decide

theorem thmI_arith_d : ∀ k, 1 ≤ k → d (2 * k) + 1 < beta (2 * k - 1) + 2 ^ (k + 1) := by
  intro k hk
  by_cases hs : k < 11
  · exact thmI_d_small k hs hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hQ := pow_ge_1024 (show 10 ≤ j by omega)
  have p : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have p2 : 2 ^ (j + 1 + 1) = 4 * 2 ^ j := by rw [pow_succ, pow_succ]; ring
  have hB := (sub_solution j (by omega)).2.2.2.2.2
  have hb := (b_upper j).1
  have hd := d_even_rec j
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) = 2 * j + 2 by ring, beta, p2]
  omega

#print axioms thmH_arith
#print axioms thmI_arith_b
#print axioms thmI_arith_c
#print axioms thmI_arith_d

end Mehiri
