-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
Core lemma for `Conj/FracrootFloor.lean`: an exact integer criterion for
`⌊1 / {(c + n^k)^(1/k)}⌋ = q`.

With `y = (c + n^k)^(1/k)` and `d = y - n = {y}` (when `n^k < c + n^k < (n+1)^k`),
`⌊1/d⌋ = q` iff `1/(q+1) < d ≤ 1/q` iff `(n + 1/(q+1))^k < c + n^k ≤ (n + 1/q)^k`;
multiplying through by `q^k` and `(q+1)^k` turns both sides into natural numbers.
-/

namespace FracrootFloor

/-- `⌊1 / {(c + n^k)^(1/k)}⌋`, where `{x}` is `Int.fract x`. -/
noncomputable def F (k c n : ℕ) : ℤ :=
  ⌊1 / Int.fract (((c : ℝ) + (n : ℝ) ^ k) ^ ((1 : ℝ) / k))⌋

theorem F_eq (k c n q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (h0 : c + n ^ k < (n + 1) ^ k)
    (h1 : (c + n ^ k) * q ^ k ≤ (n * q + 1) ^ k)
    (h2 : (n * (q + 1) + 1) ^ k < (c + n ^ k) * (q + 1) ^ k) :
    F k c n = q := by
  unfold F
  have hk0 : k ≠ 0 := by omega
  have hB : (0 : ℝ) ≤ (c : ℝ) + (n : ℝ) ^ k := by positivity
  set y : ℝ := ((c : ℝ) + (n : ℝ) ^ k) ^ ((1 : ℝ) / k) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg hB _
  have hyk : y ^ k = (c : ℝ) + (n : ℝ) ^ k := by
    rw [hy, one_div]
    exact Real.rpow_inv_natCast_pow hB hk0
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hN : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have e1 : ((n : ℝ) + 1 / q) ^ k * (q : ℝ) ^ k = ((n : ℝ) * q + 1) ^ k := by
    rw [← mul_pow]; congr 1; field_simp
  have e2 : ((n : ℝ) + 1 / (q + 1)) ^ k * ((q : ℝ) + 1) ^ k = ((n : ℝ) * (q + 1) + 1) ^ k := by
    rw [← mul_pow]; congr 1; field_simp
  have h0R : (c : ℝ) + (n : ℝ) ^ k < ((n : ℝ) + 1) ^ k := by exact_mod_cast h0
  have h1R : ((c : ℝ) + (n : ℝ) ^ k) * (q : ℝ) ^ k ≤ ((n : ℝ) * q + 1) ^ k := by
    exact_mod_cast h1
  have h2R : ((n : ℝ) * (q + 1) + 1) ^ k < ((c : ℝ) + (n : ℝ) ^ k) * ((q : ℝ) + 1) ^ k := by
    exact_mod_cast h2
  have hup : y ≤ (n : ℝ) + 1 / q := by
    by_contra h
    push Not at h
    have := pow_lt_pow_left₀ h (by positivity) hk0
    rw [hyk] at this
    have hqk : (0 : ℝ) < (q : ℝ) ^ k := by positivity
    nlinarith [mul_lt_mul_of_pos_right this hqk]
  have hlo : (n : ℝ) + 1 / (q + 1) < y := by
    by_contra h
    push Not at h
    have := pow_le_pow_left₀ hy0 h k
    rw [hyk] at this
    have hqk : (0 : ℝ) < ((q : ℝ) + 1) ^ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this hqk.le]
  have hlt : y < (n : ℝ) + 1 := by
    by_contra h
    push Not at h
    have := pow_le_pow_left₀ (by positivity) h k
    rw [hyk] at this
    linarith
  have hpos : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
  have hfr : Int.fract y = y - n := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith, by linarith, n, by push_cast; ring⟩
  rw [hfr, Int.floor_eq_iff]
  have hd : 0 < y - n := by linarith
  constructor
  · rw [le_div_iff₀ hd]
    have : (q : ℝ) * (y - n) ≤ q * (1 / q) := mul_le_mul_of_nonneg_left (by linarith) hq0.le
    rw [mul_one_div_cancel hq0.ne'] at this
    exact_mod_cast this
  · rw [div_lt_iff₀ hd]
    have : ((q : ℝ) + 1) * (1 / ((q : ℝ) + 1)) < ((q : ℝ) + 1) * (y - n) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    rw [mul_one_div_cancel (by positivity)] at this
    push_cast
    linarith


macro "fval" : tactic =>
  `(tactic| exact F_eq _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-! ## k = 4: arithmetic corollaries of `F_eq` -/

theorem F4_of (c n q : ℕ) (hn : 1 ≤ n) (hlo : c * q ≤ 4 * n ^ 3)
    (hhi : 4 * n ^ 3 * (q + 1) + 6 * n ^ 2 + 2 ≤ c * (q + 1) * (q + 1))
    (hQ : 2 * n + 1 ≤ q + 1) : F 4 c n = q := by
  have hq : 1 ≤ q := by omega
  have hcq : c ≤ c * q := Nat.le_mul_of_pos_right c hq
  apply F_eq 4 c n q (by norm_num) hq
  · nlinarith [pow_pos (show 0 < n by omega) 2]
  · have e : (n * q + 1) ^ 4 = n ^ 4 * q ^ 4 + 4 * n ^ 3 * q ^ 3 + (6 * n ^ 2 * q ^ 2 + 4 * n * q + 1) := by
      ring
    have h : c * q ^ 4 ≤ 4 * n ^ 3 * q ^ 3 := by
      calc c * q ^ 4 = (c * q) * q ^ 3 := by ring
        _ ≤ 4 * n ^ 3 * q ^ 3 := Nat.mul_le_mul_right _ hlo
    rw [e, add_mul]
    omega
  · generalize hQd : q + 1 = Q at hhi hQ ⊢
    have a1 : (4 * n ^ 3 * Q + 6 * n ^ 2 + 2) * Q ^ 2 ≤ c * Q * Q * Q ^ 2 :=
      Nat.mul_le_mul_right _ hhi
    have a2 : (2 * n + 1) * Q ≤ Q * Q := Nat.mul_le_mul_right _ hQ
    have e1 : (n * Q + 1) ^ 4 = n ^ 4 * Q ^ 4 + 4 * n ^ 3 * Q ^ 3 + 6 * n ^ 2 * Q ^ 2 + 4 * n * Q + 1 := by
      ring
    have e2 : (4 * n ^ 3 * Q + 6 * n ^ 2 + 2) * Q ^ 2 = 4 * n ^ 3 * Q ^ 3 + 6 * n ^ 2 * Q ^ 2 + 2 * (Q * Q) := by
      ring
    have e3 : c * Q * Q * Q ^ 2 = c * Q ^ 4 := by ring
    have e4 : (2 * n + 1) * Q = 2 * (n * Q) + Q := by ring
    have e5 : 4 * n * Q = 4 * (n * Q) := by ring
    rw [e1, add_mul, e5]
    rw [e2, e3] at a1
    rw [e4] at a2
    omega

/-- For constant `c`, once `c (6n² + 2) ≤ 4n³` the value is `⌊4n³ / c⌋`. -/
theorem F4_div (c n : ℕ) (hc : 1 ≤ c) (hn : 1 ≤ n) (hbig : c * (6 * n ^ 2 + 2) ≤ 4 * n ^ 3) :
    F 4 c n = ((4 * n ^ 3 / c : ℕ) : ℤ) := by
  have hdm := Nat.div_add_mod (4 * n ^ 3) c
  have hml := Nat.mod_lt (4 * n ^ 3) (show c > 0 by omega)
  generalize 4 * n ^ 3 / c = q at hdm ⊢
  generalize 4 * n ^ 3 % c = r at hdm hml
  have hlo : c * q ≤ 4 * n ^ 3 := by omega
  have hlt : 4 * n ^ 3 < c * (q + 1) := by rw [mul_add, mul_one]; omega
  have hQ : 6 * n ^ 2 + 2 < q + 1 := by
    by_contra h
    push Not at h
    have := Nat.mul_le_mul_left c h
    omega
  apply F4_of c n q hn hlo
  · have : (4 * n ^ 3 + 1) * (q + 1) ≤ c * (q + 1) * (q + 1) := Nat.mul_le_mul_right _ hlt
    have e : (4 * n ^ 3 + 1) * (q + 1) = 4 * n ^ 3 * (q + 1) + (q + 1) := by ring
    omega
  · nlinarith

theorem big_of (c nb n : ℕ) (h1 : 6 * c + 1 ≤ 4 * nb) (h2 : 2 * c ≤ nb ^ 2) (hn : nb ≤ n) :
    c * (6 * n ^ 2 + 2) ≤ 4 * n ^ 3 := by
  have hn2 : nb ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
  have a : 4 * nb * n ^ 2 ≤ 4 * n * n ^ 2 := by
    apply Nat.mul_le_mul_right; omega
  have b : (6 * c + 1) * n ^ 2 ≤ 4 * nb * n ^ 2 := Nat.mul_le_mul_right _ h1
  have e : 4 * n * n ^ 2 = 4 * n ^ 3 := by ring
  have e2 : (6 * c + 1) * n ^ 2 = 6 * (c * n ^ 2) + n ^ 2 := by ring
  have e3 : c * (6 * n ^ 2 + 2) = 6 * (c * n ^ 2) + 2 * c := by ring
  omega

theorem F4_closed (c n1 nb : ℕ) (hc : 1 ≤ c) (hn1 : 1 ≤ n1) (h1 : 6 * c + 1 ≤ 4 * nb)
    (h2 : 2 * c ≤ nb ^ 2) (hsmall : ∀ n, n1 ≤ n → n < nb → F 4 c n = ((4 * n ^ 3 / c : ℕ) : ℤ)) :
    ∀ n, n1 ≤ n → F 4 c n = ((4 * n ^ 3 / c : ℕ) : ℤ) := by
  intro n hn
  rcases lt_or_ge n nb with h | h
  · exact hsmall n hn h
  · exact F4_div c n hc (by omega) (big_of c nb n h1 h2 h)

/-- One recurrence lemma for every constant `c`: if `a n = ⌊4n³/c⌋` from `N` on and
`4(m+p)³ = 4m³ + c·t(m)`, then `a` satisfies the operator `(1-E⁻¹)³(1-E⁻ᵖ)` from `N+p+3` on. -/
theorem recur4 (a : ℕ → ℤ) (c p N : ℕ) (hc : 0 < c) (t : ℕ → ℕ)
    (ht : ∀ m, 4 * (m + p) ^ 3 = 4 * m ^ 3 + c * t m)
    (hcl : ∀ n, N ≤ n → a n = ((4 * n ^ 3 / c : ℕ) : ℤ)) :
    ∀ n, N + p + 3 ≤ n → a n = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) + a (n - p)
      - 3 * a (n - p - 1) + 3 * a (n - p - 2) - a (n - p - 3) := by
  have step : ∀ m, N ≤ m → a (m + p) = a m + t m := by
    intro m hm
    rw [hcl (m + p) (by omega), hcl m hm, ht, Nat.add_mul_div_left _ _ hc]
    push_cast; ring
  have tc : ∀ m : ℕ, (c : ℤ) * t m = 4 * ((m : ℤ) + p) ^ 3 - 4 * (m : ℤ) ^ 3 := by
    intro m
    have := congrArg (Nat.cast : ℕ → ℤ) (ht m)
    push_cast at this
    linarith
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + N + p + 3 := ⟨n - (N + p + 3), by omega⟩
  rw [show j + N + p + 3 - p - 3 = j + N by omega, show j + N + p + 3 - p - 2 = j + N + 1 by omega,
    show j + N + p + 3 - p - 1 = j + N + 2 by omega, show j + N + p + 3 - p = j + N + 3 by omega,
    show j + N + p + 3 - 3 = j + N + p by omega, show j + N + p + 3 - 2 = j + N + 1 + p by omega,
    show j + N + p + 3 - 1 = j + N + 2 + p by omega, show j + N + p + 3 = j + N + 3 + p by omega,
    step _ (by omega), step (j + N + 2) (by omega), step (j + N + 1) (by omega), step (j + N) (by omega)]
  have key : (c : ℤ) * (t (j + N + 3) - 3 * t (j + N + 2) + 3 * t (j + N + 1) - t (j + N)) = 0 := by
    linear_combination (norm := (push_cast; ring)) tc (j + N + 3) - 3 * tc (j + N + 2) + 3 * tc (j + N + 1) - tc (j + N)
  have := (mul_eq_zero.mp key).resolve_left (by exact_mod_cast hc.ne')
  linear_combination this

/-! ## The ten entries -/

/-! ### A184538: ⌊1/{(3+n⁴)^(1/4)}⌋ -/

noncomputable def a184538 (n : ℕ) : ℤ := ⌊1 / Int.fract (((3 : ℝ) + (n : ℝ) ^ 4) ^ ((1 : ℝ) / 4))⌋

theorem a184538_eq : a184538 = F 4 3 := by funext n; simp [a184538, F]

theorem closed3 : ∀ n, 3 ≤ n → F 4 3 n = ((4 * n ^ 3 / 3 : ℕ) : ℤ) :=
  F4_closed 3 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
    intro n h1 h2; interval_cases n <;> fval)

/-- The recurrence holds from n = 9 on. -/
theorem A184538_recurrence : ∀ n, 9 ≤ n → a184538 n = 3 * a184538 (n - 1) - 3 * a184538 (n - 2)
    + 2 * a184538 (n - 3) - 3 * a184538 (n - 4) + 3 * a184538 (n - 5) - a184538 (n - 6) := by
  intro n hn
  have h := recur4 (F 4 3) 3 3 3 (by norm_num) (fun m => 12 * m ^ 2 + 36 * m + 36)
    (fun m => by ring) closed3 n hn
  rw [show n - 3 - 1 = n - 4 by omega, show n - 3 - 2 = n - 5 by omega,
    show n - 3 - 3 = n - 6 by omega] at h
  rw [a184538_eq]; linarith

/-- The entry gives no start index; read from the first n where every term is in range (n ≥ 7),
the stated recurrence is false: it fails at n = 7 and at n = 8. -/
theorem A184538_fails_7_8 :
    a184538 7 ≠ 3 * a184538 6 - 3 * a184538 5 + 2 * a184538 4 - 3 * a184538 3
      + 3 * a184538 2 - a184538 1 ∧
    a184538 8 ≠ 3 * a184538 7 - 3 * a184538 6 + 2 * a184538 5 - 3 * a184538 4
      + 3 * a184538 3 - a184538 2 := by
  have v1 : F 4 3 1 = 2 := by fval
  have v2 : F 4 3 2 = 11 := by fval
  have v3 : F 4 3 3 = 36 := by fval
  have v4 : F 4 3 4 = 85 := by fval
  have v5 : F 4 3 5 = 166 := by fval
  have v6 : F 4 3 6 = 288 := by fval
  have v7 : F 4 3 7 = 457 := by fval
  have v8 : F 4 3 8 = 682 := by fval
  rw [a184538_eq, v1, v2, v3, v4, v5, v6, v7, v8]
  norm_num

/-! ### A184628: ⌊1/{(4+n⁴)^(1/4)}⌋ -/

noncomputable def a184628 (n : ℕ) : ℤ := ⌊1 / Int.fract (((4 : ℝ) + (n : ℝ) ^ 4) ^ ((1 : ℝ) / 4))⌋

theorem a184628_eq : a184628 = F 4 4 := by funext n; simp [a184628, F]

theorem closed4 : ∀ n, 2 ≤ n → F 4 4 n = ((4 * n ^ 3 / 4 : ℕ) : ℤ) :=
  F4_closed 4 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
    intro n h1 h2; interval_cases n <;> fval)

theorem A184628_recurrence : ∀ n, 6 ≤ n → a184628 n = 4 * a184628 (n - 1) - 6 * a184628 (n - 2)
    + 4 * a184628 (n - 3) - a184628 (n - 4) := by
  intro n hn
  have h := recur4 (F 4 4) 4 1 2 (by norm_num) (fun m => 3 * m ^ 2 + 3 * m + 1)
    (fun m => by ring) closed4 n hn
  rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
    show n - 1 - 3 = n - 4 by omega] at h
  rw [a184628_eq]; linarith

theorem A184628_cube : ∀ n, 2 ≤ n → a184628 n = (n : ℤ) ^ 3 := by
  intro n hn
  rw [a184628_eq, closed4 n hn, Nat.mul_div_cancel_left _ (by norm_num)]
  push_cast; ring

/-! ### A184629: ⌊1/{(5+n⁴)^(1/4)}⌋ -/

noncomputable def a184629 (n : ℕ) : ℤ := ⌊1 / Int.fract (((5 : ℝ) + (n : ℝ) ^ 4) ^ ((1 : ℝ) / 4))⌋

theorem a184629_eq : a184629 = F 4 5 := by funext n; simp [a184629, F]

theorem closed5 : ∀ n, 7 ≤ n → F 4 5 n = ((4 * n ^ 3 / 5 : ℕ) : ℤ) :=
  F4_closed 5 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
    intro n h1 h2; interval_cases n <;> fval)

theorem A184629_recurrence : ∀ n, 15 ≤ n → a184629 n = 3 * a184629 (n - 1) - 3 * a184629 (n - 2)
    + a184629 (n - 3) + a184629 (n - 5) - 3 * a184629 (n - 6) + 3 * a184629 (n - 7)
    - a184629 (n - 8) := by
  intro n hn
  have h := recur4 (F 4 5) 5 5 7 (by norm_num) (fun m => 12 * m ^ 2 + 60 * m + 100)
    (fun m => by ring) closed5 n hn
  rw [show n - 5 - 1 = n - 6 by omega, show n - 5 - 2 = n - 7 by omega,
    show n - 5 - 3 = n - 8 by omega] at h
  rw [a184629_eq]; linarith

/-! ### A184630: ⌊1/{(6+n⁴)^(1/4)}⌋ -/

noncomputable def a184630 (n : ℕ) : ℤ := ⌊1 / Int.fract (((6 : ℝ) + (n : ℝ) ^ 4) ^ ((1 : ℝ) / 4))⌋

theorem a184630_eq : a184630 = F 4 6 := by funext n; simp [a184630, F]

/-- A049347: period 3, repeat [1, -1, 0] (offset 0). -/
def A049347 (n : ℕ) : ℤ := if n % 3 = 0 then 1 else if n % 3 = 1 then -1 else 0

theorem closed6 : ∀ n, 5 ≤ n → F 4 6 n = ((4 * n ^ 3 / 6 : ℕ) : ℤ) :=
  F4_closed 6 5 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
    intro n h1 h2; interval_cases n <;> fval)

theorem A184630_recurrence : ∀ n, 11 ≤ n → a184630 n = 3 * a184630 (n - 1) - 3 * a184630 (n - 2)
    + 2 * a184630 (n - 3) - 3 * a184630 (n - 4) + 3 * a184630 (n - 5) - a184630 (n - 6) := by
  intro n hn
  have h := recur4 (F 4 6) 6 3 5 (by norm_num) (fun m => 6 * m ^ 2 + 18 * m + 18)
    (fun m => by ring) closed6 n hn
  rw [show n - 3 - 1 = n - 4 by omega, show n - 3 - 2 = n - 5 by omega,
    show n - 3 - 3 = n - 6 by omega] at h
  rw [a184630_eq]; linarith

theorem A184630_closed : ∀ n, 5 ≤ n → a184630 n = (2 * (n : ℤ) ^ 3 - 1 + A049347 n) / 3 := by
  intro n hn
  have key : 3 * a184630 n = 2 * (n : ℤ) ^ 3 - 1 + A049347 n := by
    rw [a184630_eq, closed6 n hn]
    have hdm := Nat.div_add_mod (4 * n ^ 3) 6
    have hmod : 4 * n ^ 3 % 6 = 4 * (n % 6) ^ 3 % 6 := by simp [Nat.mul_mod, Nat.pow_mod]
    have h6 : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have h3 : n % 3 = n % 6 % 3 := (Nat.mod_mod_of_dvd n (by norm_num)).symm
    generalize 4 * n ^ 3 / 6 = q at hdm ⊢
    have hz : (6 : ℤ) * q + ((4 * n ^ 3 % 6 : ℕ) : ℤ) = 4 * (n : ℤ) ^ 3 := by exact_mod_cast hdm
    unfold A049347
    rw [hmod] at hz
    rw [h3]
    interval_cases (n % 6) <;> norm_num at hz ⊢ <;> linarith
  rw [← key]; simp

/-! ### A184631: ⌊1/{(7+n⁴)^(1/4)}⌋ -/

noncomputable def a184631 (n : ℕ) : ℤ := ⌊1 / Int.fract (((7 : ℝ) + (n : ℝ) ^ 4) ^ ((1 : ℝ) / 4))⌋

theorem a184631_eq : a184631 = F 4 7 := by funext n; simp [a184631, F]

theorem closed7 : ∀ n, 3 ≤ n → F 4 7 n = ((4 * n ^ 3 / 7 : ℕ) : ℤ) :=
  F4_closed 7 3 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
    intro n h1 h2; interval_cases n <;> fval)

theorem A184631_recurrence : ∀ n, 13 ≤ n → a184631 n = 3 * a184631 (n - 1) - 3 * a184631 (n - 2)
    + a184631 (n - 3) + a184631 (n - 7) - 3 * a184631 (n - 8) + 3 * a184631 (n - 9)
    - a184631 (n - 10) := by
  intro n hn
  have h := recur4 (F 4 7) 7 7 3 (by norm_num) (fun m => 12 * m ^ 2 + 84 * m + 196)
    (fun m => by ring) closed7 n hn
  rw [show n - 7 - 1 = n - 8 by omega, show n - 7 - 2 = n - 9 by omega,
    show n - 7 - 3 = n - 10 by omega] at h
  rw [a184631_eq]; linarith

/-! ### A184632: ⌊1/{(8+n⁴)^(1/4)}⌋ -/

noncomputable def a184632 (n : ℕ) : ℤ := ⌊1 / Int.fract (((8 : ℝ) + (n : ℝ) ^ 4) ^ ((1 : ℝ) / 4))⌋

theorem a184632_eq : a184632 = F 4 8 := by funext n; simp [a184632, F]

theorem closed8 : ∀ n, 2 ≤ n → F 4 8 n = ((4 * n ^ 3 / 8 : ℕ) : ℤ) :=
  F4_closed 8 2 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
    intro n h1 h2; interval_cases n <;> fval)

theorem A184632_recurrence : ∀ n, 7 ≤ n → a184632 n = 3 * a184632 (n - 1) - 2 * a184632 (n - 2)
    - 2 * a184632 (n - 3) + 3 * a184632 (n - 4) - a184632 (n - 5) := by
  intro n hn
  have h := recur4 (F 4 8) 8 2 2 (by norm_num) (fun m => 3 * m ^ 2 + 6 * m + 4)
    (fun m => by ring) closed8 n hn
  rw [show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega,
    show n - 2 - 3 = n - 5 by omega] at h
  rw [a184632_eq]; linarith

/-! ### A184633: ⌊1/{(9+n⁴)^(1/4)}⌋ -/

noncomputable def a184633 (n : ℕ) : ℤ := ⌊1 / Int.fract (((9 : ℝ) + (n : ℝ) ^ 4) ^ ((1 : ℝ) / 4))⌋

theorem a184633_eq : a184633 = F 4 9 := by funext n; simp [a184633, F]

theorem closed9 : ∀ n, 3 ≤ n → F 4 9 n = ((4 * n ^ 3 / 9 : ℕ) : ℤ) :=
  F4_closed 9 3 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
    intro n h1 h2; interval_cases n <;> fval)

theorem A184633_recurrence : ∀ n, 9 ≤ n → a184633 n = 3 * a184633 (n - 1) - 3 * a184633 (n - 2)
    + 2 * a184633 (n - 3) - 3 * a184633 (n - 4) + 3 * a184633 (n - 5) - a184633 (n - 6) := by
  intro n hn
  have h := recur4 (F 4 9) 9 3 3 (by norm_num) (fun m => 4 * m ^ 2 + 12 * m + 12)
    (fun m => by ring) closed9 n hn
  rw [show n - 3 - 1 = n - 4 by omega, show n - 3 - 2 = n - 5 by omega,
    show n - 3 - 3 = n - 6 by omega] at h
  rw [a184633_eq]; linarith

/-! ### A184635: ⌊1/{(n+n⁴)^(1/4)}⌋ -/

noncomputable def a184635 (n : ℕ) : ℤ := ⌊1 / Int.fract (((n : ℝ) + (n : ℝ) ^ 4) ^ ((1 : ℝ) / 4))⌋

theorem a184635_eq (n : ℕ) : a184635 n = F 4 n n := by simp [a184635, F]

theorem A184635_square : ∀ n, 2 ≤ n → a184635 n = 4 * (n : ℤ) ^ 2 := by
  intro n hn
  rw [a184635_eq, F4_of n n (4 * n ^ 2) (by omega) (by ring_nf; exact le_rfl)
    (by nlinarith [pow_pos (show 0 < n by omega) 2]) (by nlinarith)]
  push_cast; ring

theorem A184635_recurrence : ∀ n, 5 ≤ n → a184635 n = 3 * a184635 (n - 1) - 3 * a184635 (n - 2)
    + a184635 (n - 3) := by
  intro n hn
  rw [A184635_square n (by omega), A184635_square (n - 1) (by omega),
    A184635_square (n - 2) (by omega), A184635_square (n - 3) (by omega)]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  rw [show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega, show j + 3 - 3 = j by omega]
  push_cast; ring

/-! ### A184636: ⌊1/{(n⁴+2n)^(1/4)}⌋ -/

noncomputable def a184636 (n : ℕ) : ℤ :=
  ⌊1 / Int.fract ((((n : ℝ) ^ 4 + 2 * (n : ℝ))) ^ ((1 : ℝ) / 4))⌋

theorem a184636_eq (n : ℕ) : a184636 n = F 4 (2 * n) n := by
  simp only [a184636, F]; push_cast; rw [add_comm ((n : ℝ) ^ 4)]

theorem A184636_square : ∀ n, 2 ≤ n → a184636 n = 2 * (n : ℤ) ^ 2 := by
  intro n hn
  rw [a184636_eq, F4_of (2 * n) n (2 * n ^ 2) (by omega) (by ring_nf; exact le_rfl)
    (by nlinarith [pow_pos (show 0 < n by omega) 2]) (by nlinarith)]
  push_cast; ring

theorem A184636_recurrence : ∀ n, 5 ≤ n → a184636 n = 3 * a184636 (n - 1) - 3 * a184636 (n - 2)
    + a184636 (n - 3) := by
  intro n hn
  rw [A184636_square n (by omega), A184636_square (n - 1) (by omega),
    A184636_square (n - 2) (by omega), A184636_square (n - 3) (by omega)]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  rw [show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega, show j + 3 - 3 = j by omega]
  push_cast; ring

/-! ### A184534: ⌊1/{(4+n³)^(1/3)}⌋ (k = 3) -/

noncomputable def a184534 (n : ℕ) : ℤ := ⌊1 / Int.fract (((4 : ℝ) + (n : ℝ) ^ 3) ^ ((1 : ℝ) / 3))⌋

theorem a184534_eq : a184534 = F 3 4 := by funext n; simp [a184534, F]

theorem F3_of (c n q : ℕ) (hq : 1 ≤ q) (hlo : c * q ≤ 3 * n ^ 2)
    (hhi : 3 * n ^ 2 * (q + 1) + 3 * n + 2 ≤ c * (q + 1) * (q + 1)) : F 3 c n = q := by
  have hcq : c ≤ c * q := Nat.le_mul_of_pos_right c hq
  apply F_eq 3 c n q (by norm_num) hq
  · have e : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
    rw [e]; omega
  · have e : (n * q + 1) ^ 3 = n ^ 3 * q ^ 3 + 3 * n ^ 2 * q ^ 2 + (3 * n * q + 1) := by ring
    have h : c * q ^ 3 ≤ 3 * n ^ 2 * q ^ 2 := by
      calc c * q ^ 3 = (c * q) * q ^ 2 := by ring
        _ ≤ 3 * n ^ 2 * q ^ 2 := Nat.mul_le_mul_right _ hlo
    rw [e, add_mul]
    omega
  · generalize hQd : q + 1 = Q at hhi ⊢
    have hQ1 : 1 ≤ Q := by omega
    have a1 : (3 * n ^ 2 * Q + 3 * n + 2) * Q ≤ c * Q * Q * Q := Nat.mul_le_mul_right _ hhi
    have e1 : (n * Q + 1) ^ 3 = n ^ 3 * Q ^ 3 + 3 * n ^ 2 * Q ^ 2 + 3 * (n * Q) + 1 := by ring
    have e2 : (3 * n ^ 2 * Q + 3 * n + 2) * Q = 3 * n ^ 2 * Q ^ 2 + 3 * (n * Q) + 2 * Q := by ring
    have e3 : c * Q * Q * Q = c * Q ^ 3 := by ring
    rw [e1, add_mul]
    rw [e2, e3] at a1
    omega

theorem closed34 : ∀ n, 4 ≤ n → F 3 4 n = ((3 * n ^ 2 / 4 : ℕ) : ℤ) := by
  intro n hn
  rcases lt_or_ge n 5 with h | h
  · interval_cases n; fval
  have hdm := Nat.div_add_mod (3 * n ^ 2) 4
  have hml := Nat.mod_lt (3 * n ^ 2) (show 4 > 0 by omega)
  have hbig : 4 * (3 * n + 2) ≤ 3 * n ^ 2 := by nlinarith
  generalize 3 * n ^ 2 / 4 = q at hdm ⊢
  generalize 3 * n ^ 2 % 4 = r at hdm hml
  have hlt : 3 * n ^ 2 < 4 * (q + 1) := by omega
  have hQ : 3 * n + 2 < q + 1 := by omega
  apply F3_of 4 n q (by omega) (by omega)
  have : (3 * n ^ 2 + 1) * (q + 1) ≤ 4 * (q + 1) * (q + 1) := Nat.mul_le_mul_right _ hlt
  have e : (3 * n ^ 2 + 1) * (q + 1) = 3 * n ^ 2 * (q + 1) + (q + 1) := by ring
  omega

/-- The FORMULA line `a(n) = 2a(n-1) - 2a(n-3) + a(n-4)` holds from n = 8 on. -/
theorem A184534_recurrence : ∀ n, 8 ≤ n → a184534 n = 2 * a184534 (n - 1) - 2 * a184534 (n - 3)
    + a184534 (n - 4) := by
  have step : ∀ m, 4 ≤ m → F 3 4 (m + 2) = F 3 4 m + (3 * m + 3 : ℕ) := by
    intro m hm
    rw [closed34 (m + 2) (by omega), closed34 m hm,
      show 3 * (m + 2) ^ 2 = 3 * m ^ 2 + 4 * (3 * m + 3) by ring, Nat.add_mul_div_left _ _ (by norm_num)]
    push_cast; ring
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 8 := ⟨n - 8, by omega⟩
  have s1 : F 3 4 (j + 8) = F 3 4 (j + 6) + ((3 * (j + 6) + 3 : ℕ) : ℤ) := step (j + 6) (by omega)
  have s2 : F 3 4 (j + 7) = F 3 4 (j + 5) + ((3 * (j + 5) + 3 : ℕ) : ℤ) := step (j + 5) (by omega)
  have s3 : F 3 4 (j + 6) = F 3 4 (j + 4) + ((3 * (j + 4) + 3 : ℕ) : ℤ) := step (j + 4) (by omega)
  rw [a184534_eq, show j + 8 - 1 = j + 7 by omega, show j + 8 - 3 = j + 5 by omega,
    show j + 8 - 4 = j + 4 by omega]
  push_cast at s1 s2 s3
  linarith

/-- Read with the entry's offset (n ≥ 5), the FORMULA line is false: it fails at n = 5, 6, 7. -/
theorem A184534_formula_fails :
    a184534 5 ≠ 2 * a184534 4 - 2 * a184534 2 + a184534 1 ∧
    a184534 6 ≠ 2 * a184534 5 - 2 * a184534 3 + a184534 2 ∧
    a184534 7 ≠ 2 * a184534 6 - 2 * a184534 4 + a184534 3 := by
  have v1 : F 3 4 1 = 1 := by fval
  have v2 : F 3 4 2 = 3 := by fval
  have v3 : F 3 4 3 = 7 := by fval
  have v4 : F 3 4 4 = 12 := by fval
  have v5 : F 3 4 5 = 18 := by fval
  have v6 : F 3 4 6 = 27 := by fval
  have v7 : F 3 4 7 = 36 := by fval
  rw [a184534_eq, v1, v2, v3, v4, v5, v6, v7]
  norm_num

/-- Barker's "Empirical: a(n) = 3*(1 - (-1)^n + 4*n + 2*n^2)/8 for n>2" is false at n = 3 … -/
theorem A184534_barker_fails :
    ¬ ∀ n : ℕ, 2 < n → a184534 n = 3 * (1 - (-1) ^ n + 4 * (n : ℤ) + 2 * (n : ℤ) ^ 2) / 8 := by
  intro h
  have := h 3 (by norm_num)
  have v3 : F 3 4 3 = 7 := by fval
  rw [a184534_eq, v3] at this
  norm_num at this

/-- … and true with the index shifted by one: it is a(n+1) for every n ≥ 3. -/
theorem A184534_barker_shifted :
    ∀ n : ℕ, 2 < n → a184534 (n + 1) = 3 * (1 - (-1) ^ n + 4 * (n : ℤ) + 2 * (n : ℤ) ^ 2) / 8 := by
  intro n hn
  have key : 3 * (1 - (-1) ^ n + 4 * (n : ℤ) + 2 * (n : ℤ) ^ 2) = 8 * ((3 * (n + 1) ^ 2 / 4 : ℕ) : ℤ) := by
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [show 3 * (2 * m + 1) ^ 2 = 4 * (3 * m ^ 2 + 3 * m) + 3 by ring,
        show (4 * (3 * m ^ 2 + 3 * m) + 3) / 4 = 3 * m ^ 2 + 3 * m by omega,
        Even.neg_one_pow ⟨m, by ring⟩]
      push_cast; ring
    · rw [show 3 * (2 * m + 1 + 1) ^ 2 = 4 * (3 * (m + 1) ^ 2) by ring,
        Nat.mul_div_cancel_left _ (by norm_num), Odd.neg_one_pow ⟨m, rfl⟩]
      push_cast; ring
  rw [a184534_eq, closed34 (n + 1) (by omega), key, Int.mul_ediv_cancel_left _ (by norm_num)]

end FracrootFloor
