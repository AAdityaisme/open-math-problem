/-
  Theorem E (Conjecture 3 of Mehiri, arXiv:2510.22361v2) and the arithmetic of Lemma 7.1 /
  Theorem G of proof.md, Sections 7 and 8.  Pure arithmetic on the sequences of `Mehiri.Seqs`.
-/
import Mehiri.Seqs

namespace Mehiri

private lemma h3_add_one (k : ℕ) : h3 k + 1 = 2 ^ k := by
  unfold h3; have : 0 < 2 ^ k := by positivity
  omega

/-! ## Step 0 of Section 8: simplified recurrences (shifted to avoid subtraction in indices) -/

/-- `b_{2k+2} = c_{2k+1} + 2^k`. -/
theorem b_even (k : ℕ) : b (2 * k + 2) = c (2 * k + 1) + 2 ^ k := by
  rw [b, if_pos (by omega), show (2 * k + 1) / 2 = k by omega]
  have := h3_add_one k; omega

/-- `b_{2k+3} = d_{2k+2} + 2^(k+1)`. -/
theorem b_odd (k : ℕ) : b (2 * k + 3) = d (2 * k + 2) + 2 ^ (k + 1) := by
  rw [show 2 * k + 3 = 2 * k + 1 + 2 by omega, b, if_neg (by omega),
    show (2 * k + 1 + 1) / 2 = k + 1 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega]
  have := h3_add_one (k + 1); omega

/-- `c_{2k+2} = b_{2k+1} + 2^k`. -/
theorem c_even (k : ℕ) : c (2 * k + 2) = b (2 * k + 1) + 2 ^ k := by
  rw [c, if_pos (by omega), show (2 * k + 1) / 2 = k by omega]
  have := h3_add_one k; omega

/-- `c_{2k+3} = b_{2k+1} + 5·2^k - 1`. -/
theorem c_odd (k : ℕ) : c (2 * k + 3) = b (2 * k + 1) + 5 * 2 ^ k - 1 := by
  rw [show 2 * k + 3 = 2 * k + 1 + 2 by omega, c, if_neg (by omega),
    show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
  have h1 := h3_add_one (k + 1); have h2 := h3_add_one k
  rw [pow_succ] at h1
  omega

/-- `d_{2k+2} = b_{2k} + 3·2^k - 1`. -/
theorem d_even (k : ℕ) : d (2 * k + 2) = b (2 * k) + 3 * 2 ^ k - 1 := by
  rw [d, if_pos (by omega), show 2 * k / 2 = k by omega]
  have := h3_add_one k; omega

/-- `d_{2k+3} = b_{2k+2} + 2^(k+1)`. -/
theorem d_odd (k : ℕ) : d (2 * k + 3) = b (2 * k + 2) + 2 ^ (k + 1) := by
  rw [show 2 * k + 3 = 2 * k + 1 + 2 by omega, d, if_neg (by omega),
    show (2 * k + 1 + 1) / 2 = k + 1 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega]
  have := h3_add_one (k + 1); omega

/-- (8.1), even case: `b_{2t+4} = b_{2t+1} + 7·2^t - 1`. -/
theorem b_rec_even (t : ℕ) : b (2 * t + 4) = b (2 * t + 1) + 7 * 2 ^ t - 1 := by
  have e1 := b_even (t + 1)
  rw [show 2 * (t + 1) + 2 = 2 * t + 4 by ring, show 2 * (t + 1) + 1 = 2 * t + 3 by ring] at e1
  rw [e1, c_odd, pow_succ]
  have : 0 < 2 ^ t := by positivity
  omega

/-- (8.1), odd case: `b_{2t+3} = b_{2t} + 5·2^t - 1`. -/
theorem b_rec_odd (t : ℕ) : b (2 * t + 3) = b (2 * t) + 5 * 2 ^ t - 1 := by
  rw [b_odd, d_even, pow_succ]
  have : 0 < 2 ^ t := by positivity
  omega

/-- (8.1): `b_j = b_{j-3} + g_j` for `j ≥ 3`. -/
theorem b_rec (j : ℕ) (hj : 3 ≤ j) : b j = b (j - 3) +
    (if j % 2 = 0 then 7 * 2 ^ (j / 2 - 2) - 1 else 5 * 2 ^ (j / 2 - 1) - 1) := by
  obtain ⟨t, rfl | rfl⟩ : ∃ t, j = 2 * t + 4 ∨ j = 2 * t + 3 := ⟨(j - 3) / 2, by omega⟩
  · rw [if_pos (by omega), show (2 * t + 4) / 2 - 2 = t by omega,
      show 2 * t + 4 - 3 = 2 * t + 1 by omega]
    rw [b_rec_even]; have : 0 < 2 ^ t := by positivity
    omega
  · rw [if_neg (by omega), show (2 * t + 3) / 2 - 1 = t by omega,
      show 2 * t + 3 - 3 = 2 * t by omega]
    rw [b_rec_odd]; have : 0 < 2 ^ t := by positivity
    omega

/-! ## Lemma 7.1 and the arithmetic of Theorem G -/

theorem lemma71 (k : ℕ) : b (2 * k) + 3 ≤ 3 * 2 ^ k ∧ b (2 * k + 1) + 3 ≤ 2 ^ (k + 2) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => decide
    | 1, _ => decide
    | t + 2, ih =>
      rw [show 2 * (t + 2) = 2 * t + 4 by ring, show 2 * t + 4 + 1 = 2 * t + 5 by ring]
      have e1 := b_rec_even t
      have e2 := b_rec_odd (t + 1)
      rw [show 2 * (t + 1) + 3 = 2 * t + 5 by ring, show 2 * (t + 1) = 2 * t + 2 by ring] at e2
      have i0 := ih t (by omega)
      have i1 := (ih (t + 1) (by omega)).1
      rw [show 2 * (t + 1) = 2 * t + 2 by ring] at i1
      have p1 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
      have p2 : 2 ^ (t + 2) = 4 * 2 ^ t := by ring
      have p4 : 2 ^ (t + 2 + 2) = 16 * 2 ^ t := by ring
      have : 0 < 2 ^ t := by positivity
      omega

/-- Theorem G(1) arithmetic: `c_{2k+2} + 2 < 5·2^k`, i.e. `c_{2k+2} ≤ 5·2^k - 3`. -/
theorem thmG1_arith (k : ℕ) : c (2 * k + 2) + 2 < 5 * 2 ^ k := by
  have := (lemma71 k).2
  have p2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  rw [c_even]; omega

/-- Theorem G(2) arithmetic: `d_{2k+1} + 2 < 2^(k+2)`. -/
theorem thmG2_arith (k : ℕ) : d (2 * k + 1) + 2 < 2 ^ (k + 2) := by
  rcases k with _ | t
  · decide
  · rw [show 2 * (t + 1) + 1 = 2 * t + 3 by ring, d_odd]
    have i1 := (lemma71 (t + 1)).1
    rw [show 2 * (t + 1) = 2 * t + 2 by ring] at i1
    have p : 2 ^ (t + 1 + 2) = 4 * 2 ^ (t + 1) := by ring
    omega

/-! ## The four-peg Frame–Stewart numbers -/

theorem h4_le {n k : ℕ} (hk : k < n) : h4 n ≤ 2 * h4 k + h3 (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  conv_lhs => rw [h4]
  exact Finset.inf'_le (fun k : Finset.range (m + 1) => 2 * h4 k.1 + h3 (m + 1 - k.1))
    (Finset.mem_attach _ ⟨k, Finset.mem_range.mpr hk⟩)

private lemma h4_ge {m v : ℕ} (h : ∀ k < m + 1, v ≤ 2 * h4 k + h3 (m + 1 - k)) :
    v ≤ h4 (m + 1) := by
  conv_rhs => rw [h4]
  exact Finset.le_inf' _ _ (fun k _ => h k.1 (Finset.mem_range.mp k.2))

private def tbl : List ℕ := [0, 1, 3, 5, 9, 13, 17, 25, 33, 41, 49, 65, 81, 97, 113]

private lemma tbl_lower :
    ∀ m < 14, ∀ k < m + 1, tbl.getD (m + 1) 0 ≤ 2 * tbl.getD k 0 + h3 (m + 1 - k) := by
  decide

private lemma tbl_upper :
    ∀ m < 14, ∃ k < m + 1, 2 * tbl.getD k 0 + h3 (m + 1 - k) ≤ tbl.getD (m + 1) 0 := by
  decide

private lemma h4_tbl : ∀ n < 15, h4 n = tbl.getD n 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | m
    · rw [h4]; rfl
    · apply le_antisymm
      · obtain ⟨k, hk, hle⟩ := tbl_upper m (by omega)
        calc h4 (m + 1) ≤ 2 * h4 k + h3 (m + 1 - k) := h4_le (by omega)
          _ = 2 * tbl.getD k 0 + h3 (m + 1 - k) := by rw [ih k (by omega) (by omega)]
          _ ≤ _ := hle
      · apply h4_ge
        intro k hk
        rw [ih k (by omega) (by omega)]
        exact tbl_lower m (by omega) k hk

theorem h4_table :
    (List.range 15).map h4 = [0, 1, 3, 5, 9, 13, 17, 25, 33, 41, 49, 65, 81, 97, 113] := by
  rw [List.map_congr_left (fun n hn => h4_tbl n (List.mem_range.mp hn))]
  rfl

/-! ## Theorem E (Section 8, Steps 1-4) -/

private def g (j : ℕ) : ℕ :=
  if j % 2 = 0 then 7 * 2 ^ (j / 2 - 2) - 1 else 5 * 2 ^ (j / 2 - 1) - 1

private lemma g_mono (j : ℕ) (hj : 10 ≤ j) : 2 * g (j - 4) ≤ g j := by
  obtain ⟨t, rfl | rfl⟩ : ∃ t, j = 2 * t + 10 ∨ j = 2 * t + 11 := ⟨(j - 10) / 2, by omega⟩
  · unfold g
    rw [show 2 * t + 10 - 4 = 2 * t + 6 by omega, if_pos (by omega), if_pos (by omega),
      show (2 * t + 6) / 2 - 2 = t + 1 by omega, show (2 * t + 10) / 2 - 2 = t + 3 by omega]
    have p : 2 ^ (t + 3) = 4 * 2 ^ (t + 1) := by ring
    have : 0 < 2 ^ (t + 1) := by positivity
    omega
  · unfold g
    rw [show 2 * t + 11 - 4 = 2 * t + 7 by omega, if_neg (by omega), if_neg (by omega),
      show (2 * t + 7) / 2 - 1 = t + 2 by omega, show (2 * t + 11) / 2 - 1 = t + 4 by omega]
    have p : 2 ^ (t + 4) = 4 * 2 ^ (t + 2) := by ring
    have : 0 < 2 ^ (t + 2) := by positivity
    omega

/-- Step 1: `b_j ≥ 2 b_{j-4} + 15` for `j ≥ 7`. -/
theorem step1 : ∀ j, 7 ≤ j → 2 * b (j - 4) + 15 ≤ b j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    by_cases h : j ≤ 9
    · interval_cases j <;> decide
    · have h1 : b j = b (j - 3) + g j := b_rec j (by omega)
      have h2 : b (j - 4) = b (j - 4 - 3) + g (j - 4) := b_rec (j - 4) (by omega)
      have h3' := ih (j - 3) (by omega) (by omega)
      have h4' := g_mono j (by omega)
      rw [show j - 3 - 4 = j - 4 - 3 by omega] at h3'
      omega

/-- Step 2 for `c`: `c_n ≥ 2 c_{n-4} + 15` for `n ≥ 9`. -/
theorem step2c (n : ℕ) (hn : 9 ≤ n) : 2 * c (n - 4) + 15 ≤ c n := by
  obtain ⟨t, rfl | rfl⟩ : ∃ t, n = 2 * t + 6 ∨ n = 2 * t + 7 := ⟨(n - 6) / 2, by omega⟩
  · have e1 := c_even (t + 2)
    have e2 := c_even t
    have s := step1 (2 * t + 5) (by omega)
    rw [show 2 * (t + 2) + 2 = 2 * t + 6 by ring, show 2 * (t + 2) + 1 = 2 * t + 5 by ring] at e1
    rw [show 2 * t + 5 - 4 = 2 * t + 1 by omega] at s
    rw [show 2 * t + 6 - 4 = 2 * t + 2 by omega]
    have p : 2 ^ (t + 2) = 4 * 2 ^ t := by ring
    omega
  · have e1 := c_odd (t + 2)
    have e2 := c_odd t
    have s := step1 (2 * t + 5) (by omega)
    rw [show 2 * (t + 2) + 3 = 2 * t + 7 by ring, show 2 * (t + 2) + 1 = 2 * t + 5 by ring] at e1
    rw [show 2 * t + 5 - 4 = 2 * t + 1 by omega] at s
    rw [show 2 * t + 7 - 4 = 2 * t + 3 by omega]
    have p : 2 ^ (t + 2) = 4 * 2 ^ t := by ring
    have : 0 < 2 ^ t := by positivity
    omega

/-- Step 2 for `d`: `d_n ≥ 2 d_{n-4} + 15` for `n ≥ 9`. -/
theorem step2d (n : ℕ) (hn : 9 ≤ n) : 2 * d (n - 4) + 15 ≤ d n := by
  obtain ⟨t, rfl | rfl⟩ : ∃ t, n = 2 * t + 6 ∨ n = 2 * t + 7 := ⟨(n - 6) / 2, by omega⟩
  · have e1 := d_even (t + 2)
    have e2 := d_even t
    have s := step1 (2 * t + 4) (by omega)
    rw [show 2 * (t + 2) + 2 = 2 * t + 6 by ring, show 2 * (t + 2) = 2 * t + 4 by ring] at e1
    rw [show 2 * t + 4 - 4 = 2 * t by omega] at s
    rw [show 2 * t + 6 - 4 = 2 * t + 2 by omega]
    have p : 2 ^ (t + 2) = 4 * 2 ^ t := by ring
    have : 0 < 2 ^ t := by positivity
    omega
  · have e1 := d_odd (t + 2)
    have e2 := d_odd t
    have s := step1 (2 * t + 6) (by omega)
    rw [show 2 * (t + 2) + 3 = 2 * t + 7 by ring, show 2 * (t + 2) + 2 = 2 * t + 6 by ring] at e1
    rw [show 2 * t + 6 - 4 = 2 * t + 2 by omega] at s
    rw [show 2 * t + 7 - 4 = 2 * t + 3 by omega]
    have p : 2 ^ (t + 2 + 1) = 4 * 2 ^ (t + 1) := by ring
    omega

/-- Theorem E (Conjecture 3 of the paper): `min{b_n, c_n, d_n} ≥ h⁴_n` for all `n ≥ 7`. -/
theorem conjecture3 : ∀ n, 7 ≤ n → h4 n ≤ min (b n) (min (c n) (d n)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n ≤ 10
    · rw [h4_tbl n (by omega)]
      interval_cases n <;> decide
    · have s3 := h4_le (n := n) (k := n - 4) (by omega)
      rw [show n - (n - 4) = 4 by omega] at s3
      have ih' := ih (n - 4) (by omega) (by omega)
      have hb := step1 n (by omega)
      have hc := step2c n (by omega)
      have hd := step2d n (by omega)
      have : h3 4 = 15 := rfl
      simp only [le_min_iff] at ih' ⊢
      omega

end Mehiri

#print axioms Mehiri.h4_le
#print axioms Mehiri.h4_table
#print axioms Mehiri.lemma71
#print axioms Mehiri.b_rec
#print axioms Mehiri.thmG1_arith
#print axioms Mehiri.thmG2_arith
#print axioms Mehiri.conjecture3
