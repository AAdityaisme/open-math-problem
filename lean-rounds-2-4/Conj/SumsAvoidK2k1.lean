-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# OEIS A202024 (Layman): greedy sequence with no block sum `k² + k + 1`

Indexing is from `0`: `a i` is the OEIS term `a(i+1)`.
-/

namespace SumsAvoidK2k1

/-- `s` is of the form `k² + k + 1` with `k ≥ 1`. -/
def Forbidden (s : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ s = k ^ 2 + k + 1

/-- A positive sequence in which no sum of consecutive terms `a i + ⋯ + a n` is forbidden. -/
def Avoids (a : ℕ → ℕ) : Prop :=
  (∀ n, 0 < a n) ∧ ∀ i n, i ≤ n → ¬ Forbidden (∑ m ∈ Finset.Icc i n, a m)

/-- The definition in the OEIS entry: lexicographically earliest among all avoiding sequences. -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  Avoids a ∧ ∀ b, Avoids b → b ≠ a → ∃ n, (∀ m < n, b m = a m) ∧ a n < b n

/-- Greedy form: each term is the least positive `v` creating no forbidden block sum. -/
def IsGreedy (a : ℕ → ℕ) : Prop :=
  ∀ n, IsLeast {v | 0 < v ∧ ∀ i ≤ n, ¬ Forbidden (∑ m ∈ Finset.Ico i n, a m + v)} (a n)

/-- Layman's spacings `1,4,2,4,3,4,4,4,5,4,6,4,…`. -/
def spacing (t : ℕ) : ℕ := if t % 2 = 0 then t / 2 + 1 else 4

/-- Values the prefix sums must skip because of the odd prefix sums `1` and `11`. -/
def Skip (p : ℕ) : Prop := ∃ k ∈ Finset.range (p + 1), p = k ^ 2 + k + 2 ∨ p = k ^ 2 + k + 12

instance : DecidablePred Skip := fun p => by unfold Skip; infer_instance

def table : List ℕ := [1,1,4,4,1,1,4,4,6,2,2,4,2,2,2,6,2,2,2,4,4,2]

def step (n p : ℕ) : ℕ := if n < 22 then table.getD n 0 else if Skip (p + 2) then 4 else 2

/-- Prefix sums of the explicit sequence. -/
def P : ℕ → ℕ
  | 0 => 0
  | n + 1 => P n + step n (P n)

/-- The explicit sequence. -/
def c (n : ℕ) : ℕ := step n (P n)

lemma P_succ (n : ℕ) : P (n + 1) = P n + c n := rfl

lemma skip_iff (p : ℕ) : Skip p ↔ ∃ k, p = k ^ 2 + k + 2 ∨ p = k ^ 2 + k + 12 := by
  constructor
  · rintro ⟨k, -, h⟩; exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    exact ⟨k, Finset.mem_range.2 (by rcases h with h | h <;> nlinarith), h⟩

lemma c_rule : ∀ n, 16 ≤ n → c n = if Skip (P n + 2) then 4 else 2 := by
  intro n hn
  by_cases h : n < 22
  · interval_cases n <;> decide
  · simp [c, step, h]

lemma sum_Ico (i n : ℕ) (h : i ≤ n) : ∑ m ∈ Finset.Ico i n, c m + P i = P n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih => rw [Finset.sum_Ico_succ_top h, P_succ]; omega

/-- Two skipped values from `46` on never differ by `2`. -/
lemma skip_apart (p : ℕ) (hp : 46 ≤ p) (h : Skip p) : ¬ Skip (p + 2) := by
  rw [skip_iff] at *
  rintro ⟨j, hj⟩
  obtain ⟨k, hk⟩ := h
  have hk5 : 5 ≤ k := by by_contra hh; have : k ≤ 4 := by omega
                         interval_cases k <;> omega
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
    have h1 : (j + d + 1) ^ 2 = j ^ 2 + 2 * (j * d) + 2 * j + (d ^ 2 + 2 * d + 1) := by ring
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · omega
    · have h4 : j * 1 ≤ j * d := Nat.mul_le_mul_left _ hd
      by_cases hd4 : d < 4
      · interval_cases d <;> omega
      · have h6 : 4 * d ≤ d ^ 2 := by nlinarith
        omega
  · omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
    have h1 : (k + d + 1) ^ 2 = k ^ 2 + 2 * (k * d) + 2 * k + (d ^ 2 + 2 * d + 1) := by ring
    have h2 : 5 * d ≤ k * d := Nat.mul_le_mul_right _ hk5
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · by_cases hv : k = 5
      · subst hv; omega
      · simp only [Nat.add_zero, Nat.mul_zero] at *
        omega
    · omega

/-- Two skipped values from `56` on never differ by `4` (`54` and `58` do). -/
lemma skip_apart4 (p : ℕ) (hp : 56 ≤ p) (h : Skip p) : ¬ Skip (p + 4) := by
  rw [skip_iff] at *
  rintro ⟨j, hj⟩
  obtain ⟨k, hk⟩ := h
  have hk6 : 6 ≤ k := by by_contra hh; have : k ≤ 5 := by omega
                         interval_cases k <;> omega
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
    have h1 : (j + d + 1) ^ 2 = j ^ 2 + 2 * (j * d) + 2 * j + (d ^ 2 + 2 * d + 1) := by ring
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · omega
    · have h4 : j * 1 ≤ j * d := Nat.mul_le_mul_left _ hd
      by_cases hd4 : d < 4
      · interval_cases d <;> omega
      · have h6 : 4 * d ≤ d ^ 2 := by nlinarith
        omega
  · omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
    have h1 : (k + d + 1) ^ 2 = k ^ 2 + 2 * (k * d) + 2 * k + (d ^ 2 + 2 * d + 1) := by ring
    have h2 : 6 * d ≤ k * d := Nat.mul_le_mul_right _ hk6
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · by_cases hv : k = 6
      · subst hv; omega
      · simp only [Nat.add_zero, Nat.mul_zero] at *
        omega
    · omega

lemma c_cases (n : ℕ) (hn : 16 ≤ n) : c n = 2 ∨ c n = 4 := by
  rw [c_rule n hn]; split_ifs <;> simp

lemma P_tail (n : ℕ) (hn : 16 ≤ n) : P n % 2 = 0 ∧ 2 * n + 14 ≤ P n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [P_succ]; rcases c_cases n hn with h | h <;> rw [h] <;> omega

/-- The only odd prefix sums are `P 1 = 1` and `P 5 = 11`. -/
lemma P_odd (i : ℕ) (h : P i % 2 = 1) : P i = 1 ∨ P i = 11 := by
  by_cases hi : i < 16
  · revert h; interval_cases i <;> decide
  · have := (P_tail i (by omega)).1; omega

lemma forb_odd {s : ℕ} (h : Forbidden s) : s % 2 = 1 := by
  obtain ⟨k, -, rfl⟩ := h
  have : k ^ 2 + k = k * (k + 1) := by ring
  have h2 := Nat.even_mul_succ_self k
  rw [this]; obtain ⟨r, hr⟩ := h2; omega

lemma P_mono {i n : ℕ} (h : i ≤ n) : P i ≤ P n := by have := sum_Ico i n h; omega

lemma small_ok : ∀ n < 22, ∀ i ≤ n, ∀ k < 9, 1 ≤ k → P n + c n ≠ k ^ 2 + k + 1 + P i := by decide

lemma small_min : ∀ n < 22, ∀ v < c n, 0 < v →
    ∃ i ≤ n, ∃ k < 9, 1 ≤ k ∧ P n + v = k ^ 2 + k + 1 + P i := by decide

lemma c_pos (n : ℕ) : 0 < c n := by
  by_cases hn : n < 22
  · interval_cases n <;> decide
  · rcases c_cases n (by omega) with h | h <;> omega

lemma c_ok (n i : ℕ) (hi : i ≤ n) : ¬ Forbidden (∑ m ∈ Finset.Ico i n, c m + c n) := by
  intro hf
  have hs := sum_Ico i n hi
  have hodd := forb_odd hf
  obtain ⟨k, hk1, hk⟩ := hf
  by_cases hn : n < 22
  · have hb : P n + c n ≤ 62 := by interval_cases n <;> decide
    exact small_ok n hn i hi k (by nlinarith) hk1 (by omega)
  · have ht := P_tail n (by omega)
    have hrule := c_rule n (by omega)
    have hPo := P_odd i (by rcases c_cases n (by omega) with h | h <;> omega)
    have hskip : Skip (P n + c n) := by
      rw [skip_iff]; refine ⟨k, ?_⟩; omega
    by_cases h2 : Skip (P n + 2)
    · rw [ite_eq_left h2] at hrule
      rw [hrule] at hskip
      exact skip_apart _ (by omega) h2 hskip
    · rw [ite_eq_right h2] at hrule
      rw [hrule] at hskip
      exact h2 hskip

lemma c_min (n v : ℕ) (hv : 0 < v) (hlt : v < c n) :
    ∃ i ≤ n, Forbidden (∑ m ∈ Finset.Ico i n, c m + v) := by
  by_cases hn : n < 22
  · obtain ⟨i, hi, k, -, hk1, hk⟩ := small_min n hn v hlt hv
    have := sum_Ico i n hi
    exact ⟨i, hi, k, hk1, by omega⟩
  · have hrule := c_rule n (by omega)
    have hv3 : v = 1 ∨ v = 2 ∨ v = 3 := by
      rcases c_cases n (by omega) with h | h <;> omega
    rcases hv3 with rfl | rfl | rfl
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have e1 : P (m + 2) = P (m + 1) + c (m + 1) := P_succ (m + 1)
      have e0 := P_succ m
      have r1 := c_rule (m + 1) (by omega)
      have r0 := c_rule m (by omega)
      have ht := P_tail m (by omega)
      rcases c_cases (m + 1) (by omega) with h1 | h1
      · have := sum_Ico (m + 1) (m + 2) (by omega)
        exact ⟨m + 1, by omega, 1, le_rfl, by omega⟩
      · rcases c_cases m (by omega) with h0 | h0
        · have := sum_Ico m (m + 2) (by omega)
          exact ⟨m, by omega, 2, by omega, by omega⟩
        · exfalso
          have s1 : Skip (P (m + 1) + 2) := by
            by_contra hc; rw [ite_eq_right hc] at r1; omega
          have s0 : Skip (P m + 2) := by
            by_contra hc; rw [ite_eq_right hc] at r0; omega
          rw [e0, h0] at s1
          exact skip_apart4 _ (by omega) s0 (by convert s1 using 1)
    · have h2 : Skip (P n + 2) := by
        by_contra hc; rw [ite_eq_right hc] at hrule; omega
      have ht := P_tail n (by omega)
      rw [skip_iff] at h2
      obtain ⟨k, hk⟩ := h2
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · omega
        · exact h
      rcases hk with hk | hk
      · have := sum_Ico 1 n (by omega)
        have e : P 1 = 1 := by decide
        exact ⟨1, by omega, k, hk1, by omega⟩
      · have := sum_Ico 5 n (by omega)
        have e : P 5 = 11 := by decide
        exact ⟨5, by omega, k, hk1, by omega⟩
    · exact ⟨n, le_rfl, 1, le_rfl, by simp⟩

theorem c_isGreedy : IsGreedy c := by
  intro n
  refine ⟨⟨c_pos n, fun i hi => c_ok n i hi⟩, ?_⟩
  rintro v ⟨hv, hok⟩
  by_contra hlt
  obtain ⟨i, hi, hf⟩ := c_min n v hv (by omega)
  exact hok i hi hf

theorem isGreedy_unique {a b : ℕ → ℕ} (ha : IsGreedy a) (hb : IsGreedy b) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hset : ∀ i, ∑ m ∈ Finset.Ico i n, a m = ∑ m ∈ Finset.Ico i n, b m := fun i =>
      Finset.sum_congr rfl fun m hm => ih m (Finset.mem_Ico.1 hm).2
    have h1 := ha n
    simp only [hset] at h1
    exact h1.unique (hb n)

lemma sum_Icc_eq (a : ℕ → ℕ) {i n : ℕ} (h : i ≤ n) :
    ∑ m ∈ Finset.Icc i n, a m = ∑ m ∈ Finset.Ico i n, a m + a n := by
  rw [← Finset.sum_Ico_succ_top h]; rfl

/-- A greedy sequence is lexicographically earliest. -/
theorem IsGreedy.isLexEarliest {a : ℕ → ℕ} (ha : IsGreedy a) : IsLexEarliest a := by
  refine ⟨⟨fun n => (ha n).1.1, fun i n hi => ?_⟩, fun b hb hne => ?_⟩
  · rw [sum_Icc_eq a hi]; exact (ha n).1.2 i hi
  · classical
    have hex : ∃ n, b n ≠ a n := by
      by_contra hc; push Not at hc; exact hne (funext hc)
    have hlt : ∀ m < Nat.find hex, b m = a m := fun m hm => not_not.1 (Nat.find_min hex hm)
    refine ⟨Nat.find hex, hlt, lt_of_le_of_ne ((ha _).2 ⟨hb.1 _, fun i hi => ?_⟩)
      (Ne.symm (Nat.find_spec hex))⟩
    have := hb.2 i _ hi
    rw [sum_Icc_eq b hi] at this
    rwa [Finset.sum_congr rfl fun m hm => hlt m (Finset.mem_Ico.1 hm).2] at this

theorem isLexEarliest_unique {a b : ℕ → ℕ} (ha : IsLexEarliest a) (hb : IsLexEarliest b) :
    a = b := by
  by_contra hne
  obtain ⟨n, h1, h2⟩ := ha.2 b hb.1 (Ne.symm hne)
  obtain ⟨m, h3, h4⟩ := hb.2 a ha.1 hne
  rcases lt_trichotomy n m with h | rfl | h
  · have := h3 n h; omega
  · omega
  · have := h1 m h; omega

theorem isLexEarliest_iff_isGreedy (a : ℕ → ℕ) : IsLexEarliest a ↔ IsGreedy a :=
  ⟨fun h => isLexEarliest_unique h c_isGreedy.isLexEarliest ▸ c_isGreedy, fun h => h.isLexEarliest⟩

theorem existsUnique_isLexEarliest : ∃! a, IsLexEarliest a :=
  ⟨c, c_isGreedy.isLexEarliest, fun _ h => isLexEarliest_unique h c_isGreedy.isLexEarliest⟩

/-- Index of the `t`-th `4` after the first 16 terms. -/
def q : ℕ → ℕ
  | 0 => 19
  | t + 1 => q t + spacing t

lemma spacing_pos (t : ℕ) : 0 < spacing t := by unfold spacing; split_ifs <;> omega

lemma q_ge (t : ℕ) : 19 ≤ q t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [q]; omega

lemma not_skip_between {k p : ℕ} (h1 : k ^ 2 + k + 12 < p) (h2 : p < (k + 1) ^ 2 + (k + 1) + 2) :
    ¬ Skip p := by
  rw [skip_iff]
  rintro ⟨j, hj⟩
  rcases Nat.lt_or_ge k j with h | h
  · have : k + 1 ≤ j := h
    have := Nat.pow_le_pow_left this 2
    omega
  · have := Nat.pow_le_pow_left h 2
    omega

lemma not_skip_between' {k p : ℕ} (hk : 6 ≤ k) (h1 : k ^ 2 + k + 2 < p) (h2 : p < k ^ 2 + k + 12) :
    ¬ Skip p := by
  rw [skip_iff]
  rintro ⟨j, hj⟩
  rcases lt_trichotomy j k with h | rfl | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    have : (j + d + 1) ^ 2 = j ^ 2 + 2 * j * (d + 1) + (d + 1) ^ 2 := by ring
    have h3 : 2 * j * 1 ≤ 2 * j * (d + 1) := Nat.mul_le_mul_left _ (by omega)
    have h4 : (d + 1) * 1 ≤ (d + 1) ^ 2 := by nlinarith
    omega
  · omega
  · have := Nat.pow_le_pow_left (show k + 1 ≤ j from h) 2
    have h3 : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    omega

/-- Along a stretch without skips the prefix sums advance by `2`. -/
lemma run {n g : ℕ} (hn : 16 ≤ n) (h4 : Skip (P n + 2))
    (hg : ∀ r, 1 ≤ r → r < g → ¬ Skip (P n + 2 * r + 4)) :
    ∀ r, 1 ≤ r → r ≤ g → P (n + r) = P n + 2 * r + 2 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => intro _; rw [P_succ, c_rule n hn, ite_eq_left h4]
  | succ r hr ih =>
    intro hrg
    have := ih (by omega)
    rw [← Nat.add_assoc, P_succ, c_rule _ (by omega), this,
      ite_eq_right (by have := hg r hr (by omega); convert this using 2)]
    omega

lemma stretch (j : ℕ) :
    P (q (2 * j)) = (j + 6) ^ 2 + (j + 6) + 10 ∧ P (q (2 * j + 1)) = (j + 7) ^ 2 + (j + 7) := by
  have key : ∀ j, P (q (2 * j)) = (j + 6) ^ 2 + (j + 6) + 10 →
      P (q (2 * j + 1)) = (j + 7) ^ 2 + (j + 7) := by
    intro j h
    have hs : spacing (2 * j) = j + 1 := by unfold spacing; split_ifs <;> omega
    have hsq : (j + 7) ^ 2 = (j + 6) ^ 2 + 2 * j + 13 := by ring
    have := run (n := q (2 * j)) (g := j + 1) (by have := q_ge (2 * j); omega)
      ((skip_iff _).2 ⟨j + 6, by omega⟩)
      (fun r h1 h2 => not_skip_between (k := j + 6) (by omega) (by
        have : (j + 6 + 1) ^ 2 = (j + 7) ^ 2 := rfl
        omega)) (j + 1) (by omega) le_rfl
    rw [q, hs, this]; omega
  induction j with
  | zero => exact ⟨by decide, key 0 (by decide)⟩
  | succ j ih =>
    have h := ih.2
    have hs : spacing (2 * j + 1) = 4 := by unfold spacing; split_ifs <;> omega
    have := run (n := q (2 * j + 1)) (g := 4) (by have := q_ge (2 * j + 1); omega)
      ((skip_iff _).2 ⟨j + 7, by omega⟩)
      (fun r h1 h2 => not_skip_between' (k := j + 7) (by omega) (by omega) (by omega))
      4 (by omega) le_rfl
    have h' : P (q (2 * (j + 1))) = (j + 1 + 6) ^ 2 + (j + 1 + 6) + 10 := by
      have e : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
      rw [e, q, hs, this, h]
    exact ⟨h', key _ h'⟩

lemma q_block (t : ℕ) : c (q t) = 4 ∧ ∀ r, 1 ≤ r → r < spacing t → c (q t + r) = 2 := by
  have hq := q_ge t
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' t
  · have h := (stretch j).1
    have hs : spacing (2 * j) = j + 1 := by unfold spacing; split_ifs <;> omega
    have h4 : Skip (P (q (2 * j)) + 2) := (skip_iff _).2 ⟨j + 6, by omega⟩
    have hsq : (j + 6 + 1) ^ 2 = (j + 6) ^ 2 + 2 * j + 13 := by ring
    have hn : ∀ r, 1 ≤ r → r < j + 1 → ¬ Skip (P (q (2 * j)) + 2 * r + 4) := fun r h1 h2 =>
      not_skip_between (k := j + 6) (by omega) (by omega)
    refine ⟨by rw [c_rule _ (by omega), ite_eq_left h4], fun r h1 h2 => ?_⟩
    rw [hs] at h2
    rw [c_rule _ (by omega), run (by omega) h4 hn r h1 (by omega), ite_eq_right (hn r h1 h2)]
  · have h := (stretch j).2
    have hs : spacing (2 * j + 1) = 4 := by unfold spacing; split_ifs <;> omega
    have h4 : Skip (P (q (2 * j + 1)) + 2) := (skip_iff _).2 ⟨j + 7, by omega⟩
    have hn : ∀ r, 1 ≤ r → r < 4 → ¬ Skip (P (q (2 * j + 1)) + 2 * r + 4) := fun r h1 h2 =>
      not_skip_between' (k := j + 7) (by omega) (by omega) (by omega)
    refine ⟨by rw [c_rule _ (by omega), ite_eq_left h4], fun r h1 h2 => ?_⟩
    rw [hs] at h2
    rw [c_rule _ (by omega), run (by omega) h4 hn r h1 (by omega), ite_eq_right (hn r h1 h2)]

lemma q_eq_nth (t : ℕ) : Nat.nth (fun i => 16 ≤ i ∧ c i = 4) t = q t := by
  classical
  have hp : ∀ t, 16 ≤ q t ∧ c (q t) = 4 := fun t => ⟨by have := q_ge t; omega, (q_block t).1⟩
  have hc : ∀ t, Nat.count (fun i => 16 ≤ i ∧ c i = 4) (q t) = t := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      have : ∀ r, 1 ≤ r → r ≤ spacing t →
          Nat.count (fun i => 16 ≤ i ∧ c i = 4) (q t + r) = t + 1 := by
        intro r hr
        induction r, hr using Nat.le_induction with
        | base => intro _; rw [Nat.count_succ, ih, ite_eq_left (hp t)]
        | succ r hr ih2 =>
          intro h
          rw [← Nat.add_assoc, Nat.count_succ, ih2 (by omega), ite_eq_right]
          rw [(q_block t).2 r hr (by omega)]; omega
      exact this _ (spacing_pos t) le_rfl
  conv_lhs => rw [← hc t]
  exact Nat.nth_count (p := fun i => 16 ≤ i ∧ c i = 4) (hp t)

/-- **Layman's conjecture for A202024.** For the lexicographically earliest sequence `a`
(`a i` is the OEIS term `a(i+1)`): the first 16 terms are as listed; every later term is `2` or `4`;
the first later `4` is OEIS term 20; and the gaps between successive later `4`s are
`1,4,2,4,3,4,4,4,5,4,…`, that is, `t/2 + 1` for even `t` and `4` for odd `t`. -/
theorem layman_A202024 (a : ℕ → ℕ) (ha : IsLexEarliest a) :
    (List.range 16).map a = [1,1,4,4,1,1,4,4,6,2,2,4,2,2,2,6] ∧
    (∀ i, 16 ≤ i → a i = 2 ∨ a i = 4) ∧
    {i | 16 ≤ i ∧ a i = 4}.Infinite ∧
    Nat.nth (fun i => 16 ≤ i ∧ a i = 4) 0 = 19 ∧
    ∀ t, Nat.nth (fun i => 16 ≤ i ∧ a i = 4) (t + 1) =
      Nat.nth (fun i => 16 ≤ i ∧ a i = 4) t + if t % 2 = 0 then t / 2 + 1 else 4 := by
  obtain rfl := isLexEarliest_unique ha c_isGreedy.isLexEarliest
  refine ⟨by decide, c_cases, ?_, by rw [q_eq_nth]; rfl, fun t => by rw [q_eq_nth, q_eq_nth]; rfl⟩
  have hinj : StrictMono q := strictMono_nat_of_lt_succ fun t => by
    rw [q]; have := spacing_pos t; omega
  exact Set.infinite_of_injective_forall_mem hinj.injective
    (fun t => ⟨by have := q_ge t; omega, (q_block t).1⟩)

end SumsAvoidK2k1

#print axioms SumsAvoidK2k1.layman_A202024
#print axioms SumsAvoidK2k1.existsUnique_isLexEarliest
#print axioms SumsAvoidK2k1.isLexEarliest_iff_isGreedy
