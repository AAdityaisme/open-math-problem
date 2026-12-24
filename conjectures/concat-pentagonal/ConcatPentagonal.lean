-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-
OEIS A264776: a(n) is the least number > 0 such that the concatenation of a(1) ... a(n) is
pentagonal, (3m^2 - m)/2.
Conjecture (J. E. Schoenfield, 2015): a(n) = ceiling((a(n-1) + 5/12)*10^(7*2^(n-6))) for n >= 7.
Proved here: the formula holds for 7 <= n <= 14 and fails at n = 15, where a(15) has 7165 digits
and the formula gives a number with 7168.
-/

namespace ConcatPentagonal

/-- `m` is a pentagonal number. -/
def IsPentagonal (m : ℕ) : Prop := ∃ k : ℕ, m = (3 * k ^ 2 - k) / 2

/-- Decimal concatenation of a list of numbers, first entry leftmost. -/
def concat (l : List ℕ) : ℕ := Nat.ofDigits 10 (l.reverse.flatMap (Nat.digits 10))

/-- `a 1, a 2, ...` is OEIS A264776 (the value `a 0` is unused). -/
def IsA264776 (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, IsLeast
    {x : ℕ | 0 < x ∧ IsPentagonal (concat ((List.range n).map (fun i => a (i + 1)) ++ [x]))}
    (a (n + 1))

/-- Schoenfield's formula at index `n`. -/
def Formula (a : ℕ → ℕ) (n : ℕ) : Prop :=
  (a n : ℤ) = ⌈((a (n - 1) : ℚ) + 5 / 12) * 10 ^ (7 * 2 ^ (n - 6))⌉

/-- Append the decimal digits of `x` to `P`. -/
def app (P x : ℕ) : ℕ := P * 10 ^ (Nat.digits 10 x).length + x

lemma concat_append (l : List ℕ) (x : ℕ) : concat (l ++ [x]) = app (concat l) x := by
  simp [concat, app, Nat.ofDigits_append, Nat.ofDigits_digits]
  ring

def pent (k : ℕ) : ℕ := k * (3 * k - 1) / 2

lemma pent_two (k : ℕ) : 2 * pent k = k * (3 * k - 1) := by
  unfold pent
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd k with h | h
  · exact Dvd.dvd.mul_right h.two_dvd _
  · obtain ⟨j, rfl⟩ := h
    exact Dvd.dvd.mul_left ⟨3 * j + 1, by omega⟩ _

lemma pent_mono : Monotone pent := fun a b h =>
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

lemma isPentagonal_iff (m : ℕ) : IsPentagonal m ↔ ∃ k, m = pent k := by
  have : ∀ k : ℕ, (3 * k ^ 2 - k) = k * (3 * k - 1) := fun k => by
    rw [Nat.mul_sub]; congr 1 <;> ring
  simp [IsPentagonal, pent, this]

lemma no_between {k m : ℕ} (h1 : pent k < m) (h2 : m < pent (k + 1)) : ∀ j, m ≠ pent j := by
  rintro j rfl
  have a1 : k < j := by
    by_contra h
    exact absurd (pent_mono (not_lt.1 h)) (not_le.2 h1)
  exact absurd (pent_mono (Nat.succ_le_of_lt a1)) (not_le.2 h2)

/-- No pentagonal number arises from `P` by appending exactly `L` digits, witnessed by `k`. -/
def gap (P L k : ℕ) : Bool :=
  Nat.blt (pent k) (P * 10 ^ L + 10 ^ (L - 1)) && Nat.ble (P * 10 ^ L + 10 ^ L) (pent (k + 1))

lemma gap_spec {P L k x : ℕ} (h : gap P L k = true) (hL : (Nat.digits 10 x).length = L)
    (hx : 0 < x) : ¬ ∃ j, app P x = pent j := by
  simp only [gap, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  have h1 : 10 ^ (L - 1) ≤ x := by
    apply (Nat.lt_digits_length_iff (b := 10) (by norm_num) (k := L - 1) x).1
    have : 0 < (Nat.digits 10 x).length :=
      (Nat.lt_digits_length_iff (by norm_num) x).2 (by simpa using Nat.succ_le_of_lt hx)
    omega
  have h2 : x < 10 ^ L := by rw [← hL]; exact Nat.lt_base_pow_length_digits (by norm_num)
  rintro ⟨j, hj⟩
  refine no_between (k := k) (m := app P x) ?_ ?_ j hj <;> unfold app <;> rw [hL] <;> omega

/-- Newton iteration; only a source of candidates, its output is always checked. -/
def newton (N : ℕ) (fuel : ℕ) (g : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun g => g) (fun _ ih g => ih ((g + N / g) / 2)) fuel g

def root (N : ℕ) : ℕ := newton N 24 (2 ^ (Nat.log2 N / 2 + 1))

/-- Candidate index for appending `L` digits, cut from the two long roots `E`, `O`. -/
def cand (E O M L : ℕ) : ℕ :=
  bif Nat.beq (L % 2) 0 then E / 10 ^ (M - L / 2) / 6 else O / 10 ^ (M - L / 2) / 6

def gapNear (P L k : ℕ) : Bool := gap P L k || (gap P L (k + 1) || gap P L (k - 1))

def gapsBelow (P E O M n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun L ih => gapNear P (L + 1) (cand E O M (L + 1)) && ih) n

lemma gapsBelow_spec {P E O M n : ℕ} (h : gapsBelow P E O M n = true) :
    ∀ L, 0 < L → L ≤ n → ∃ k, gap P L k = true := by
  induction n with
  | zero => intro L h1 h2; omega
  | succ n ih =>
    have h' : gapNear P (n + 1) (cand E O M (n + 1)) = true ∧ gapsBelow P E O M n = true := by
      simpa [gapsBelow] using h
    intro L h1 h2
    rcases Nat.lt_or_ge n L with h3 | h3
    · obtain rfl : L = n + 1 := by omega
      have := h'.1
      simp only [gapNear, Bool.or_eq_true] at this
      rcases this with h | h | h <;> exact ⟨_, h⟩
    · exact ih h'.2 L h1 h3

/-- Everything needed for `x` to be the least extension of `P`: `x` has `n + 1` digits, `app P x`
is the `k`-th pentagonal number, the previous one is too small, and shorter lengths are gaps. -/
def stepOK (P x k n : ℕ) : Bool :=
  Nat.ble (10 ^ n) x && (Nat.blt x (10 ^ (n + 1)) && (Nat.beq (P * 10 ^ (n + 1) + x) (pent k) &&
    (Nat.blt (pent (k - 1)) (P * 10 ^ (n + 1) + 10 ^ n) &&
      gapsBelow P (root (24 * P * 10 ^ (2 * (n / 2 + 1)))) (root (240 * P * 10 ^ (2 * (n / 2 + 1))))
        (n / 2 + 1) n)))

lemma length_eq {x n : ℕ} (h1 : 10 ^ n ≤ x) (h2 : x < 10 ^ (n + 1)) :
    (Nat.digits 10 x).length = n + 1 := by
  have a := (Nat.lt_digits_length_iff (b := 10) (by norm_num) (k := n) x).2 h1
  have b := (Nat.digits_length_le_iff (b := 10) (by norm_num) (k := n + 1) x).2 h2
  omega

lemma stepOK_app {P x k n : ℕ} (h : stepOK P x k n = true) :
    app P x = P * 10 ^ (n + 1) + x := by
  simp only [stepOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  rw [app, length_eq h.1 h.2.1]

lemma stepOK_least {P x k n : ℕ} (h : stepOK P x k n = true) :
    IsLeast {y : ℕ | 0 < y ∧ IsPentagonal (app P y)} x := by
  have happ := stepOK_app h
  simp only [stepOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hx : 0 < x := lt_of_lt_of_le (by positivity) h1
  refine ⟨⟨hx, (isPentagonal_iff _).2 ⟨k, by rw [happ, h3]⟩⟩, ?_⟩
  rintro y ⟨hy, hp⟩
  rw [isPentagonal_iff] at hp
  by_contra hlt
  rw [not_le] at hlt
  have hyl : (Nat.digits 10 y).length ≤ n + 1 :=
    (Nat.digits_length_le_iff (by norm_num) y).2 (hlt.trans h2)
  have hy0 : 0 < (Nat.digits 10 y).length :=
    (Nat.lt_digits_length_iff (by norm_num) y).2 (by simpa using Nat.succ_le_of_lt hy)
  rcases Nat.lt_or_ge n (Nat.digits 10 y).length with h6 | h6
  · have hl : (Nat.digits 10 y).length = n + 1 := by omega
    have hy1 : 10 ^ n ≤ y := (Nat.lt_digits_length_iff (by norm_num) y).1 h6
    obtain ⟨j, hj⟩ := hp
    have hk : k - 1 + 1 = k := by
      rcases Nat.eq_zero_or_pos k with rfl | h7
      · simp only [pent, Nat.zero_mul, Nat.zero_div] at h3; omega
      · omega
    refine no_between (k := k - 1) (m := app P y) ?_ ?_ j hj
    · rw [app, hl]; omega
    · rw [hk, ← h3, app, hl]; omega
  · obtain ⟨k', hk'⟩ := gapsBelow_spec h5 _ hy0 h6
    exact gap_spec hk' rfl hy hp


lemma ceil_eq {A e z : ℕ} (h1 : (12 * A + 5) * 10 ^ e ≤ 12 * z)
    (h2 : 12 * z < (12 * A + 5) * 10 ^ e + 12) :
    ⌈((A : ℚ) + 5 / 12) * 10 ^ e⌉ = (z : ℤ) := by
  have h1' : ((12 * A + 5) * 10 ^ e : ℚ) ≤ 12 * z := by exact_mod_cast h1
  have h2' : (12 * z : ℚ) < (12 * A + 5) * 10 ^ e + 12 := by exact_mod_cast h2
  rw [Int.ceil_eq_iff]
  constructor <;> push_cast <;> nlinarith

/-- Integer form of the right side of Schoenfield's formula. -/
def nextA (A e : ℕ) : ℕ := ((12 * A + 5) * 10 ^ e + 11) / 12

lemma ceil_nextA (A e : ℕ) : ⌈((A : ℚ) + 5 / 12) * 10 ^ e⌉ = (nextA A e : ℤ) :=
  ceil_eq (by unfold nextA; omega) (by unfold nextA; omega)

/-- `(a (6 + j), concat of a 1 .. a (6 + j), 6 * index - 1 of that pentagonal number)` as the
formula predicts them. -/
def st (j : ℕ) : ℕ × ℕ × ℕ :=
  Nat.rec (47418729166667, 1247160607002647418729166667, 173008250000003)
    (fun j t => (nextA t.1 (7 * 2 ^ (j + 1)), t.2.1 * 10 ^ (14 * 2 ^ (j + 1)) + nextA t.1 (7 * 2 ^ (j + 1)),
      t.2.2 * 10 ^ (7 * 2 ^ (j + 1)) + 3)) j

/-- Digits minus one of `a (7 + j)`, `j ≤ 7`. -/
def len (j : ℕ) : ℕ := 14 * 2 ^ (j + 1) - 1

/-- The predicted step from index `6 + j` to `7 + j` is the true least extension. -/
def goodStep (j : ℕ) : Bool :=
  stepOK (st j).2.1 (st (j + 1)).1 (((st (j + 1)).2.2 + 1) / 6) (len j)

lemma good0 : goodStep 0 = true := by decide +kernel
lemma good1 : goodStep 1 = true := by decide +kernel
lemma good2 : goodStep 2 = true := by decide +kernel
lemma good3 : goodStep 3 = true := by decide +kernel
lemma good4 : goodStep 4 = true := by decide +kernel
lemma good5 : goodStep 5 = true := by decide +kernel
lemma good6 : goodStep 6 = true := by decide +kernel
lemma good7 : goodStep 7 = true := by decide +kernel

/-- Index of the 15th pentagonal number in the chain, and the 15th term itself. -/
def k15 : ℕ := root (240 * (st 8).2.1 * 10 ^ (2 * 3582)) / 6 + 1
def x15 : ℕ := pent k15 - (st 8).2.1 * 10 ^ 7165

lemma good15 : stepOK (st 8).2.1 x15 k15 7164 = true := by decide +kernel

lemma x15_lt : Nat.blt x15 (nextA (st 8).1 (7 * 2 ^ 9)) = true := by decide +kernel

/-- Concatenation of the first `n` terms. -/
def C (a : ℕ → ℕ) (n : ℕ) : ℕ := concat ((List.range n).map (fun i => a (i + 1)))

lemma C_succ (a : ℕ → ℕ) (n : ℕ) : C a (n + 1) = app (C a n) (a (n + 1)) := by
  simp only [C, List.range_succ, List.map_append, List.map_cons, List.map_nil, concat_append]

lemma next {a : ℕ → ℕ} (ha : IsA264776 a) {n P x k m : ℕ} (hC : C a n = P)
    (h : stepOK P x k m = true) : a (n + 1) = x ∧ C a (n + 1) = P * 10 ^ (m + 1) + x := by
  have h1 : a (n + 1) = x := by
    refine (ha n).unique ?_
    simp only [concat_append]
    change IsLeast {y | 0 < y ∧ IsPentagonal (app (C a n) y)} x
    rw [hC]
    exact stepOK_least h
  exact ⟨h1, by rw [C_succ, hC, h1, stepOK_app h]⟩

lemma six {a : ℕ → ℕ} (ha : IsA264776 a) : a 6 = (st 0).1 ∧ C a 6 = (st 0).2.1 := by
  have h1 := next ha (n := 0) (P := 0) (x := 1) (k := 1) (m := 0) rfl (by decide +kernel)
  have h2 := next ha (x := 2) (k := 3) (m := 0) h1.2 (by decide +kernel)
  have h3 := next ha (x := 47) (k := 29) (m := 1) h2.2 (by decide +kernel)
  have h4 := next ha (x := 160) (k := 912) (m := 2) h3.2 (by decide +kernel)
  have h5 := next ha (x := 6070026) (k := 2883471) (m := 6) h4.2 (by decide +kernel)
  have h6 := next ha (x := 47418729166667) (k := 28834708333334) (m := 13) h5.2 (by decide +kernel)
  exact ⟨h6.1, h6.2⟩

lemma step_st {a : ℕ → ℕ} (ha : IsA264776 a) {j : ℕ} (hC : C a (6 + j) = (st j).2.1)
    (h : goodStep j = true) :
    a (6 + (j + 1)) = (st (j + 1)).1 ∧ C a (6 + (j + 1)) = (st (j + 1)).2.1 := by
  have h1 := next ha hC h
  refine ⟨h1.1, h1.2.trans ?_⟩
  have e : len j + 1 = 14 * 2 ^ (j + 1) := by
    have : 0 < 2 ^ (j + 1) := by positivity
    unfold len; omega
  rw [e]
  rfl

lemma upto {a : ℕ → ℕ} (ha : IsA264776 a) : ∀ j ≤ 8,
    a (6 + j) = (st j).1 ∧ C a (6 + j) = (st j).2.1 := by
  have h0 := six ha
  have h1 := step_st ha (j := 0) h0.2 good0
  have h2 := step_st ha h1.2 good1
  have h3 := step_st ha h2.2 good2
  have h4 := step_st ha h3.2 good3
  have h5 := step_st ha h4.2 good4
  have h6 := step_st ha h5.2 good5
  have h7 := step_st ha h6.2 good6
  have h8 := step_st ha h7.2 good7
  intro j hj
  interval_cases j <;> assumption

lemma st_succ (j : ℕ) : (st (j + 1)).1 = nextA (st j).1 (7 * 2 ^ (j + 1)) := rfl

/-- The formula is right for `7 ≤ n ≤ 14`. -/
theorem formula_upto_14 {a : ℕ → ℕ} (ha : IsA264776 a) {n : ℕ} (h1 : 7 ≤ n) (h2 : n ≤ 14) :
    Formula a n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 6 + (j + 1) := ⟨n - 7, by omega⟩
  have e1 : 6 + (j + 1) - 1 = 6 + j := by omega
  have e2 : 6 + (j + 1) - 6 = j + 1 := by omega
  rw [Formula, e1, e2, (upto ha (j + 1) (by omega)).1, (upto ha j (by omega)).1, ceil_nextA,
    st_succ]

/-- The true 15th term. -/
theorem a15 {a : ℕ → ℕ} (ha : IsA264776 a) :
    a 15 = x15 ∧ (Nat.digits 10 (a 15)).length = 7165 := by
  have h := (next ha (upto ha 8 le_rfl).2 good15).1
  have g := good15
  simp only [stepOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at g
  exact ⟨h, by rw [h]; exact length_eq g.1 g.2.1⟩

/-- The formula is wrong at `n = 15`. -/
theorem not_formula_15 {a : ℕ → ℕ} (ha : IsA264776 a) : ¬ Formula a 15 := by
  intro h
  have h14 : a 14 = (st 8).1 := (upto ha 8 le_rfl).1
  have hl := x15_lt
  rw [Nat.blt_eq] at hl
  rw [Formula, (a15 ha).1, show 15 - 1 = 14 from rfl, show 15 - 6 = 9 from rfl, h14,
    ceil_nextA] at h
  exact hl.ne (by exact_mod_cast h)

lemma pent_sq {k : ℕ} (hk : 0 < k) : 24 * (pent k : ℤ) + 1 = (6 * k - 1) ^ 2 := by
  have h : (2 * pent k : ℤ) = k * (3 * k - 1) := by
    have := pent_two k
    zify [show 1 ≤ 3 * k by omega] at this
    exact this
  linear_combination 12 * h

lemma ten_pow_mod (h : ℕ) (hh : 0 < h) : 10 ^ h % 6 = 4 := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih (by omega)]

/-- Every pentagonal number has a pentagonal extension, so the sequence never stops. -/
lemma extend (k : ℕ) : ∃ x, 0 < x ∧ IsPentagonal (app (pent k) x) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, one_pos, 1, by simp [app, pent]⟩
  have hex : ∃ h, 6 * k - 1 < 3 * 10 ^ h :=
    ⟨6 * k, lt_of_le_of_lt (Nat.sub_le _ _)
      ((Nat.lt_pow_self (by norm_num : 1 < 10)).trans_le (by omega))⟩
  obtain ⟨h, hlt, hmin⟩ : ∃ h, 6 * k - 1 < 3 * 10 ^ h ∧ ∀ i < h, ¬ 6 * k - 1 < 3 * 10 ^ i :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hh : 0 < h := by
    rcases Nat.eq_zero_or_pos h with rfl | h0
    · simp at hlt; omega
    · exact h0
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
  have hge := hmin g (by omega)
  have hT := ten_pow_mod (g + 1) hh
  have hpow : 10 ^ (g + 1) = 10 * 10 ^ g := by ring
  set T := 10 ^ (g + 1) with hTdef
  obtain ⟨u, hu⟩ : ∃ u, T = 6 * u + 4 := ⟨T / 6, by omega⟩
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℕ, 0 < m ∧ (6 * m - 1 : ℤ) = (6 * k - 1) * T + 3 := by
    refine ⟨(6 * k - 1) * u + 4 * k, by omega, ?_⟩
    rw [hu]; zify [show 1 ≤ 6 * k by omega]; ring
  have e1 := pent_sq hk
  have e2 := pent_sq hm0
  rw [hm] at e2
  have key : 24 * ((pent m : ℤ) - pent k * T ^ 2) = T ^ 2 + 6 * (6 * k - 1) * T + 8 := by
    linear_combination e2 - (T : ℤ) ^ 2 * e1
  have hT4 : (4 : ℤ) ≤ T := by rw [hu]; push_cast; omega
  have b1 : (6 * k - 1 : ℤ) + 1 ≤ 3 * T := by omega
  have b2 : (3 * T : ℤ) ≤ 10 * (6 * k - 1) := by omega
  have hle : pent k * T ^ 2 ≤ pent m := by
    zify; nlinarith
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hle
  have hxz : (24 * x : ℤ) = T ^ 2 + 6 * (6 * k - 1) * T + 8 := by
    rw [← key, hx]; push_cast; ring
  have hT2 : T ^ 2 = 10 ^ (2 * g + 1 + 1) := by rw [hTdef]; ring
  have hT3 : T ^ 2 = 10 * 10 ^ (2 * g + 1) := by rw [hT2]; ring
  have c1 : 10 ^ (2 * g + 1) ≤ x := by
    have : (T : ℤ) ^ 2 ≤ 10 * x := by nlinarith
    have : T ^ 2 ≤ 10 * x := by exact_mod_cast this
    omega
  have c2 : x < 10 ^ (2 * g + 1 + 1) := by
    rw [← hT2]
    zify; nlinarith
  refine ⟨x, lt_of_lt_of_le (by positivity) c1, (isPentagonal_iff _).2 ⟨m, ?_⟩⟩
  rw [app, length_eq c1 c2, ← hT2, hx]

/-- The first `n` terms, built greedily from the definition. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 => terms n ++ [sInf {x : ℕ | 0 < x ∧ IsPentagonal (concat (terms n ++ [x]))}]

/-- OEIS A264776 itself. -/
noncomputable def A264776 (n : ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ IsPentagonal (concat (terms (n - 1) ++ [x]))}

lemma terms_eq (n : ℕ) : (List.range n).map (fun i => A264776 (i + 1)) = terms n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, ih]
    rfl

lemma terms_spec (n : ℕ) : (∃ k, concat (terms n) = pent k) ∧
    {x : ℕ | 0 < x ∧ IsPentagonal (concat (terms n ++ [x]))}.Nonempty := by
  have aux : ∀ n, (∃ k, concat (terms n) = pent k) →
      {x : ℕ | 0 < x ∧ IsPentagonal (concat (terms n ++ [x]))}.Nonempty := by
    rintro n ⟨k, hk⟩
    obtain ⟨x, hx⟩ := extend k
    exact ⟨x, by simpa only [Set.mem_ofPred_eq, concat_append, hk] using hx⟩
  suffices h : ∃ k, concat (terms n) = pent k from ⟨h, aux n h⟩
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih => exact (isPentagonal_iff _).1 (Nat.sInf_mem (aux n ih)).2

theorem isA264776 : IsA264776 A264776 := by
  intro n
  rw [terms_eq]
  exact ⟨Nat.sInf_mem (terms_spec n).2, fun _ hx => Nat.sInf_le hx⟩

/-- Schoenfield's 2015 conjecture on A264776 is false; the first failure is at `n = 15`. -/
theorem schoenfield_false :
    (∀ n, 7 ≤ n → n ≤ 14 → Formula A264776 n) ∧ ¬ Formula A264776 15 ∧
      ¬ ∀ n, 7 ≤ n → Formula A264776 n :=
  ⟨fun _ h1 h2 => formula_upto_14 isA264776 h1 h2, not_formula_15 isA264776,
    fun h => not_formula_15 isA264776 (h 15 (by norm_num))⟩

end ConcatPentagonal

#print axioms ConcatPentagonal.schoenfield_false
#print axioms ConcatPentagonal.a15
