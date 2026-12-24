-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
Limit-reversing the infinite Fibonacci word (OEIS A245920, A245921, A245922, A245977, A245978, A245979).
For every initial block: the index sequence has only Fibonacci gaps, and the limit-reverse is
the difference sequence of `⌊φ n + c⌋` for some real `c`.
-/
import Mathlib

open Real goldenRatio

namespace LimitReverseFibonacci

/-- A014675, offset 0: `a(n) = floor((n+2)*phi) - floor((n+1)*phi)`. -/
noncomputable def fibWord (n : ℕ) : ℤ := ⌊((n : ℝ) + 2) * φ⌋ - ⌊((n : ℝ) + 1) * φ⌋

/-- `m` is the index sequence for limit-reversing `S` with initial block
`B(m₀,k) = (S(m₀-k), ..., S(m₀))`: `m(n+1)` is the least `i > m(n)` such that
`(S(i-k-n), ..., S(i)) = (S(m(n)-k-n), ..., S(m(n)))`. -/
structure IsIndexSeq (S : ℕ → ℤ) (m₀ k : ℕ) (m : ℕ → ℕ) : Prop where
  zero : m 0 = m₀
  step : ∀ n, IsLeast {i | m n < i ∧ ∀ j ≤ k + n, S (i - j) = S (m n - j)} (m (n + 1))

/-- `L` is the limit of the reversed blocks `B'(n) = (S(m(n)), S(m(n)-1), ..., S(m(n)-k-n))`:
every `B'(n)` is a prefix of `L`. -/
def IsLimitReverse (S : ℕ → ℤ) (k : ℕ) (m : ℕ → ℕ) (L : ℕ → ℤ) : Prop :=
  ∀ n, ∀ j ≤ k + n, L j = S (m n - j)

noncomputable def w : ℝ := φ - 1

lemma phi_eq : φ = 1 + w := by unfold w; ring
lemma w_sq : w ^ 2 = 1 - w := by unfold w; nlinarith [goldenRatio_sq]
lemma w_lo : (0.61 : ℝ) < w := by
  have h := w_sq
  have : 0 < w := by unfold w; linarith [one_lt_goldenRatio]
  nlinarith
lemma w_hi : w < (0.62 : ℝ) := by
  have h := w_sq
  have := w_lo
  nlinarith
lemma w_pos : 0 < w := by linarith [w_lo]
lemma wpow_pos (n : ℕ) : 0 < w ^ n := pow_pos w_pos n
lemma wpow_add_two (n : ℕ) : w ^ (n + 2) = w ^ n - w ^ (n + 1) := by
  rw [pow_add, w_sq]; ring
lemma wpow_succ_lt (n : ℕ) : w ^ (n + 1) < w ^ n := by
  rw [pow_succ]; nlinarith [wpow_pos n, w_hi]
lemma psi_eq : ψ = -w := by unfold w; linarith [goldenRatio_add_goldenConj]

lemma fib_mul_phi (n : ℕ) : (Nat.fib n : ℝ) * φ = Nat.fib (n + 1) - (-w) ^ n := by
  have := fib_succ_sub_goldenRatio_mul_fib n
  rw [psi_eq] at this
  linarith

lemma lattice (q : ℕ) (t p : ℤ) : ∃ a b : ℤ,
    t = a * Nat.fib (q + 1) + b * Nat.fib q ∧ p = a * Nat.fib (q + 2) + b * Nat.fib (q + 1) := by
  induction q with
  | zero => exact ⟨t, p - t, by simp, by simp⟩
  | succ q ih =>
    obtain ⟨a, b, h1, h2⟩ := ih
    refine ⟨b, a - b, ?_, ?_⟩
    · rw [h1, Nat.fib_add_two (n := q)]; push_cast; ring
    · rw [h2, Nat.fib_add_two (n := q + 1)]; push_cast; ring

lemma gap_aux (q : ℕ) (t p : ℤ) (h0 : 0 < t) (h1 : t < Nat.fib (q + 2)) :
    ∃ a b : ℤ, (t : ℝ) * φ - p = -(a * (-w) ^ (q + 1)) - b * (-w) ^ q ∧
      ((1 ≤ a ∧ b ≤ 0) ∨ (a ≤ 0 ∧ 1 ≤ b)) := by
  obtain ⟨a, b, ht, hp⟩ := lattice q t p
  refine ⟨a, b, ?_, ?_⟩
  · have e1 := fib_mul_phi (q + 1)
    have e2 := fib_mul_phi q
    rw [ht, hp]
    push_cast
    linear_combination (a : ℝ) * e1 + (b : ℝ) * e2
  · rw [Nat.fib_add_two] at h1
    push_cast at h1
    have f1 : (0 : ℤ) ≤ Nat.fib q := by positivity
    have f2 : (0 : ℤ) ≤ Nat.fib (q + 1) := by positivity
    rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb
    · exfalso; nlinarith
    · right; exact ⟨ha, hb⟩
    · left; exact ⟨ha, hb⟩
    · exfalso; nlinarith

lemma gap_odd (q : ℕ) (hq : Odd q) (t p : ℤ) (h0 : 0 < t) (h1 : t < Nat.fib (q + 2)) :
    w ^ q ≤ (t : ℝ) * φ - p ∨ (t : ℝ) * φ - p ≤ -w ^ (q + 1) := by
  obtain ⟨a, b, h, hab⟩ := gap_aux q t p h0 h1
  rw [hq.neg_pow, hq.add_one.neg_pow] at h
  have A := wpow_pos q
  have B := wpow_pos (q + 1)
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · right
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (b : ℝ) ≤ 0 := by exact_mod_cast hb
    nlinarith
  · left
    have ha' : (a : ℝ) ≤ 0 := by exact_mod_cast ha
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith

lemma gap_even (q : ℕ) (hq : Even q) (t p : ℤ) (h0 : 0 < t) (h1 : t < Nat.fib (q + 2)) :
    w ^ (q + 1) ≤ (t : ℝ) * φ - p ∨ (t : ℝ) * φ - p ≤ -w ^ q := by
  obtain ⟨a, b, h, hab⟩ := gap_aux q t p h0 h1
  rw [hq.neg_pow, hq.add_one.neg_pow] at h
  have A := wpow_pos q
  have B := wpow_pos (q + 1)
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (b : ℝ) ≤ 0 := by exact_mod_cast hb
    nlinarith
  · right
    have ha' : (a : ℝ) ≤ 0 := by exact_mod_cast ha
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith

noncomputable def A (n : ℕ) : ℤ := ⌊(n : ℝ) * φ⌋
noncomputable def f (n : ℕ) : ℝ := (n : ℝ) * φ - A n

lemma f_nonneg (n : ℕ) : 0 ≤ f n := by unfold f A; linarith [Int.floor_le ((n : ℝ) * φ)]
lemma f_lt_one (n : ℕ) : f n < 1 := by unfold f A; linarith [Int.lt_floor_add_one ((n : ℝ) * φ)]
lemma f_pos {n : ℕ} (hn : 0 < n) : 0 < f n := by
  refine lt_of_le_of_ne (f_nonneg n) fun h => ?_
  have hi : Irrational ((n : ℝ) * φ) := goldenRatio_irrational.natCast_mul hn.ne'
  exact hi ⟨(A n : ℚ), by unfold f at h; push_cast; linarith⟩

lemma word_eq (n : ℕ) : fibWord n = A (n + 2) - A (n + 1) := by
  unfold fibWord A; push_cast; rfl

lemma A_shift (n t : ℕ) (p : ℤ) :
    A (n + t) = A n + p ↔ 0 ≤ f n + ((t : ℝ) * φ - p) ∧ f n + ((t : ℝ) * φ - p) < 1 := by
  have e : A (n + t) = A n + p ↔ (((A n + p : ℤ) : ℝ) ≤ ((n + t : ℕ) : ℝ) * φ ∧
      ((n + t : ℕ) : ℝ) * φ < ((A n + p : ℤ) : ℝ) + 1) := Int.floor_eq_iff
  rw [e]
  unfold f
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- the block of length `K+1` ending at `m` reappears `t` places later -/
def Ok (m K t : ℕ) : Prop := ∃ p : ℤ, ∀ n, m + 1 - K ≤ n → n ≤ m + 2 → A (n + t) = A n + p

lemma match_iff {m K : ℕ} (hK : K ≤ m) (t : ℕ) :
    (∀ j ≤ K, fibWord (m + t - j) = fibWord (m - j)) ↔ Ok m K t := by
  constructor
  · intro h
    refine ⟨A (m + 2 + t) - A (m + 2), ?_⟩
    have key : ∀ j ≤ K + 1, A (m + 2 - j + t) = A (m + 2 - j) + (A (m + 2 + t) - A (m + 2)) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := h j (by omega)
        rw [word_eq, word_eq] at h2
        rw [show m + t - j + 2 = m + 2 - j + t by omega,
          show m + t - j + 1 = m + 2 - (j + 1) + t by omega,
          show m - j + 2 = m + 2 - j by omega, show m - j + 1 = m + 2 - (j + 1) by omega] at h2
        linarith
    intro n h1 h2
    have := key (m + 2 - n) (by omega)
    rwa [show m + 2 - (m + 2 - n) = n by omega] at this
  · rintro ⟨p, h⟩ j hj
    rw [word_eq, word_eq]
    have h1 := h (m - j + 2) (by omega) (by omega)
    have h2 := h (m - j + 1) (by omega) (by omega)
    rw [show m + t - j + 2 = m - j + 2 + t by omega, show m + t - j + 1 = m - j + 1 + t by omega]
    linarith

lemma not_ok_fib {m K q : ℕ} (h : ¬ Ok m K (Nat.fib q)) :
    ∃ n, (m + 1 - K ≤ n ∧ n ≤ m + 2) ∧ (f n - (-w) ^ q < 0 ∨ 1 ≤ f n - (-w) ^ q) := by
  by_contra hc
  push Not at hc
  refine h ⟨Nat.fib (q + 1), fun n h1 h2 => ?_⟩
  rw [A_shift]
  have := hc n ⟨h1, h2⟩
  have e := fib_mul_phi q
  push_cast
  constructor <;> linarith [this.1, this.2]

/-- first return times are Fibonacci numbers -/
lemma return_fib {m K t : ℕ} (ht : 0 < t) (hok : Ok m K t)
    (hmin : ∀ t', 0 < t' → t' < t → ¬ Ok m K t') : ∃ r, t = Nat.fib r := by
  by_contra hne
  push Not at hne
  obtain ⟨q, hq0, h1, h2⟩ : ∃ q, 0 < q ∧ Nat.fib (q + 1) < t ∧ t < Nat.fib (q + 2) := by
    have h3 : 1 < t := by have := hne 1; simp at this; omega
    have g1 := Nat.fib_greatestFib_le t
    have g2 := Nat.lt_fib_greatestFib_add_one t
    have g3 := hne (Nat.greatestFib t)
    have g4 : 3 ≤ Nat.greatestFib t := by
      by_contra hlt
      have : Nat.fib (Nat.greatestFib t + 1) ≤ Nat.fib 3 := Nat.fib_mono (by omega)
      have e : Nat.fib 3 = 2 := rfl
      omega
    obtain ⟨q, hq⟩ : ∃ q, Nat.greatestFib t = q + 1 := ⟨Nat.greatestFib t - 1, by omega⟩
    rw [hq] at g1 g2 g3 g4
    exact ⟨q, by omega, lt_of_le_of_ne g1 (Ne.symm g3), g2⟩
  obtain ⟨p, hp⟩ := hok
  have b1 := hmin (Nat.fib (q + 1)) (Nat.fib_pos.2 (by omega)) h1
  have b2 := hmin (Nat.fib q) (Nat.fib_pos.2 hq0) (lt_of_le_of_lt Nat.fib_le_fib_succ h1)
  obtain ⟨n1, hn1, c1⟩ := not_ok_fib b1
  obtain ⟨n2, hn2, c2⟩ := not_ok_fib b2
  have d1 := (A_shift _ _ _).1 (hp n1 hn1.1 hn1.2)
  have d2 := (A_shift _ _ _).1 (hp n2 hn2.1 hn2.2)
  have A1 := wpow_pos q
  have A2 := wpow_pos (q + 1)
  have r1 := f_nonneg n1
  have r2 := f_nonneg n2
  have r3 := f_lt_one n1
  have r4 := f_lt_one n2
  have t0 : (0 : ℤ) < t := by exact_mod_cast ht
  have t1 : (t : ℤ) < Nat.fib (q + 2) := by exact_mod_cast h2
  rcases Nat.even_or_odd q with hq | hq
  · rw [hq.add_one.neg_pow] at c1
    rw [hq.neg_pow] at c2
    have g := gap_even q hq t p t0 t1
    push_cast at g
    rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rcases g with g | g <;> linarith [d1.1, d1.2, d2.1, d2.2]
  · rw [hq.add_one.neg_pow] at c1
    rw [hq.neg_pow] at c2
    have g := gap_odd q hq t p t0 t1
    push_cast at g
    rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;> rcases g with g | g <;> linarith [d1.1, d1.2, d2.1, d2.2]

lemma exists_ok {m K : ℕ} (hK : K ≤ m) : ∃ t, 0 < t ∧ Ok m K t := by
  have hε : ∃ ε > 0, ∀ n, m + 1 - K ≤ n → n ≤ m + 2 → ε ≤ f n ∧ f n + ε ≤ 1 := by
    have : ∀ M, ∃ ε > 0, ∀ n, 0 < n → n ≤ M → ε ≤ f n ∧ f n + ε ≤ 1 := by
      intro M
      induction M with
      | zero => exact ⟨1, one_pos, fun n h1 h2 => by omega⟩
      | succ M ih =>
        obtain ⟨ε, h0, h⟩ := ih
        have p1 := f_pos (Nat.succ_pos M)
        have p2 := f_lt_one (M + 1)
        refine ⟨min ε (min (f (M + 1)) (1 - f (M + 1))), lt_min h0 (lt_min p1 (by linarith)), ?_⟩
        intro n h1 h2
        have m1 := min_le_left ε (min (f (M + 1)) (1 - f (M + 1)))
        have m2 := min_le_right ε (min (f (M + 1)) (1 - f (M + 1)))
        have m3 := min_le_left (f (M + 1)) (1 - f (M + 1))
        have m4 := min_le_right (f (M + 1)) (1 - f (M + 1))
        rcases Nat.lt_or_ge n (M + 1) with h3 | h3
        · have := h n h1 (by omega)
          constructor <;> linarith [this.1, this.2]
        · obtain rfl : n = M + 1 := by omega
          constructor <;> linarith
    obtain ⟨ε, h0, h⟩ := this (m + 2)
    exact ⟨ε, h0, fun n h1 h2 => h n (by omega) h2⟩
  obtain ⟨ε, h0, h⟩ := hε
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one h0 (show w < 1 by linarith [w_hi])
  have hr' : w ^ (r + 1) < ε := (wpow_succ_lt r).trans hr
  refine ⟨Nat.fib (r + 1), Nat.fib_pos.2 (by omega), ?_⟩
  by_contra hc
  obtain ⟨n, hn, c⟩ := not_ok_fib hc
  have := h n hn.1 hn.2
  have A1 := wpow_pos (r + 1)
  rcases Nat.even_or_odd (r + 1) with hq | hq
  · rw [hq.neg_pow] at c; rcases c with c | c <;> linarith [this.1, this.2]
  · rw [hq.neg_pow] at c; rcases c with c | c <;> linarith [this.1, this.2]

section Seq
variable {m₀ k : ℕ} {m : ℕ → ℕ}

lemma le_index (hk : k ≤ m₀) (h : IsIndexSeq fibWord m₀ k m) (n : ℕ) : k + n ≤ m n := by
  induction n with
  | zero => rw [h.zero]; omega
  | succ n ih => have := (h.step n).1.1; omega

lemma step_ok (hk : k ≤ m₀) (h : IsIndexSeq fibWord m₀ k m) (n : ℕ) :
    ∃ t, 0 < t ∧ m (n + 1) = m n + t ∧ Ok (m n) (k + n) t ∧
      ∀ t', 0 < t' → t' < t → ¬ Ok (m n) (k + n) t' := by
  have hs := h.step n
  have hle := le_index hk h n
  have h1 := hs.1.1
  refine ⟨m (n + 1) - m n, by omega, by omega, ?_, ?_⟩
  · rw [← match_iff hle, show m n + (m (n + 1) - m n) = m (n + 1) by omega]
    exact hs.1.2
  · intro t' h0 h2 hok
    rw [← match_iff hle] at hok
    have := hs.2 (show m n + t' ∈ _ from ⟨by omega, hok⟩)
    omega

/-- **Existence and uniqueness** of the index sequence for every initial block. -/
theorem existsUnique_indexSeq (hk : k ≤ m₀) : ∃! m, IsIndexSeq fibWord m₀ k m := by
  classical
  have ex : ∀ M K, K ≤ M → ∃ i, M < i ∧ ∀ j ≤ K, fibWord (i - j) = fibWord (M - j) := by
    intro M K hK
    obtain ⟨t, h0, h⟩ := exists_ok hK
    exact ⟨M + t, by omega, (match_iff hK t).2 h⟩
  let nxt : ℕ → ℕ → ℕ := fun K M =>
    sInf {i | M < i ∧ ∀ j ≤ K, fibWord (i - j) = fibWord (M - j)}
  let m : ℕ → ℕ := fun n => Nat.rec m₀ (fun n M => nxt (k + n) M) n
  have hstep : ∀ n, k + n ≤ m n →
      IsLeast {i | m n < i ∧ ∀ j ≤ k + n, fibWord (i - j) = fibWord (m n - j)} (m (n + 1)) := by
    intro n hn
    exact ⟨Nat.sInf_mem (ex (m n) (k + n) hn), fun i hi => Nat.sInf_le hi⟩
  have hle : ∀ n, k + n ≤ m n := by
    intro n
    induction n with
    | zero => exact hk
    | succ n ih => have := (hstep n ih).1.1; omega
  refine ⟨m, ⟨rfl, fun n => hstep n (hle n)⟩, ?_⟩
  intro m' h'
  funext n
  induction n with
  | zero => exact h'.zero
  | succ n ih =>
    have h1 := h'.step n
    rw [ih] at h1
    exact h1.unique (hstep n (hle n))

/-- **A245922, A245979** (any initial block): every gap of the index sequence is a Fibonacci number. -/
theorem gaps_are_fibonacci (hk : k ≤ m₀) (h : IsIndexSeq fibWord m₀ k m) (n : ℕ) :
    ∃ r, m (n + 1) - m n = Nat.fib r := by
  obtain ⟨t, h0, h1, h2, h3⟩ := step_ok hk h n
  obtain ⟨r, hr⟩ := return_fib h0 h2 h3
  exact ⟨r, by omega⟩

/-- Existence and uniqueness of the limit-reverse. -/
theorem existsUnique_limitReverse (h : IsIndexSeq fibWord m₀ k m) :
    ∃! L, IsLimitReverse fibWord k m L := by
  have cons : ∀ d n, ∀ j ≤ k + n, fibWord (m (n + d) - j) = fibWord (m n - j) := by
    intro d
    induction d with
    | zero => intro n j _; rfl
    | succ d ih =>
      intro n j hj
      rw [← ih n j hj]
      exact (h.step (n + d)).1.2 j (by omega)
  refine ⟨fun j => fibWord (m j - j), fun n j hj => ?_, fun L' h' => ?_⟩
  · show fibWord (m j - j) = fibWord (m n - j)
    rw [← cons n j j (by omega), ← cons j n j hj, add_comm]
  · funext j
    exact h' j j (by omega)

/-- partial sums of the limit-reverse, minus the line of slope `φ` -/
noncomputable def P (L : ℕ → ℤ) (j : ℕ) : ℤ := ∑ i ∈ Finset.range j, L i
noncomputable def a (L : ℕ → ℤ) (j : ℕ) : ℝ := P L j - (j : ℝ) * φ

variable {L : ℕ → ℤ}

lemma P_eq (hk : k ≤ m₀) (h : IsIndexSeq fibWord m₀ k m) (hL : IsLimitReverse fibWord k m L)
    (n : ℕ) : ∀ j ≤ k + n + 1, P L j = A (m n + 2) - A (m n + 2 - j) := by
  have hle := le_index hk h n
  intro j
  induction j with
  | zero => intro _; simp [P]
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hL n j (by omega)
    rw [word_eq, show m n - j + 2 = m n + 2 - j by omega,
      show m n - j + 1 = m n + 2 - (j + 1) by omega] at h2
    have h3 : P L (j + 1) = P L j + L j := Finset.sum_range_succ _ _
    rw [h3, h1, h2]; ring

lemma a_eq (hk : k ≤ m₀) (h : IsIndexSeq fibWord m₀ k m) (hL : IsLimitReverse fibWord k m L)
    (n j : ℕ) (hj : j ≤ k + n + 1) : a L j = f (m n + 2 - j) - f (m n + 2) := by
  have hle := le_index hk h n
  unfold a f
  rw [P_eq hk h hL n j hj, Nat.cast_sub (by omega)]
  push_cast; ring

lemma a_lt (hk : k ≤ m₀) (h : IsIndexSeq fibWord m₀ k m) (hL : IsLimitReverse fibWord k m L)
    (i j : ℕ) : a L i < a L j + 1 := by
  rw [a_eq hk h hL (i + j) i (by omega), a_eq hk h hL (i + j) j (by omega)]
  linarith [f_lt_one (m (i + j) + 2 - i), f_nonneg (m (i + j) + 2 - j)]

lemma int_zero {z : ℤ} (h1 : (-1 : ℝ) < z) (h2 : (z : ℝ) < 1) : z = 0 := by
  have h3 : (-1 : ℤ) < z := by exact_mod_cast h1
  have h4 : z < (1 : ℤ) := by exact_mod_cast h2
  omega

lemma wpow_le_one (n : ℕ) : w ^ n ≤ 1 := pow_le_one₀ w_pos.le (by linarith [w_hi])

/-- if the line touches the prefix sums from below at `j₀`, positions shrink with the window -/
lemma u_lt (hk : k ≤ m₀) (h : IsIndexSeq fibWord m₀ k m) (hL : IsLimitReverse fibWord k m L)
    {j₀ : ℕ} (hmin : ∀ i, a L j₀ ≤ a L i) {r n : ℕ} (hr : Odd r)
    (hn : j₀ + Nat.fib r ≤ k + n + 1) : f (m n + 2 - j₀) < w ^ r := by
  by_contra hc
  push Not at hc
  have hle := le_index hk h n
  have h1 := hmin (j₀ + Nat.fib r)
  rw [a_eq hk h hL n _ hn, a_eq hk h hL n j₀ (by omega)] at h1
  have e := fib_mul_phi r
  rw [hr.neg_pow] at e
  have key : f (m n + 2 - j₀) - w ^ r = f (m n + 2 - (j₀ + Nat.fib r)) +
      ((A (m n + 2 - (j₀ + Nat.fib r)) - A (m n + 2 - j₀) + Nat.fib (r + 1) : ℤ) : ℝ) := by
    unfold f
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    linear_combination e
  have b1 := f_nonneg (m n + 2 - (j₀ + Nat.fib r))
  have b2 := f_lt_one (m n + 2 - (j₀ + Nat.fib r))
  have b3 := f_lt_one (m n + 2 - j₀)
  have b4 := wpow_pos r
  have hz := int_zero (z := A (m n + 2 - (j₀ + Nat.fib r)) - A (m n + 2 - j₀) + Nat.fib (r + 1))
    (by linarith) (by linarith)
  rw [hz] at key
  push_cast at key
  linarith

lemma ok_of (hk : k ≤ m₀) (h : IsIndexSeq fibWord m₀ k m) (hL : IsLimitReverse fibWord k m L)
    {j₀ : ℕ} (hmin : ∀ i, a L j₀ ≤ a L i) {q n : ℕ} (hq : Even q)
    (h1 : j₀ ≤ k + n + 1) (h2 : k + n + 1 < j₀ + Nat.fib (q + 3)) (h3 : j₀ < Nat.fib (q + 2))
    {t : ℕ} {p : ℤ} (g0 : 0 ≤ f (m n + 2 - j₀) + ((t : ℝ) * φ - p))
    (g1 : f (m n + 2 - j₀) + ((t : ℝ) * φ - p) < w ^ (q + 1)) : Ok (m n) (k + n) t := by
  have hle := le_index hk h n
  refine ⟨p, fun x hx1 hx2 => ?_⟩
  rw [A_shift]
  obtain ⟨j, hj, rfl⟩ : ∃ j, j ≤ k + n + 1 ∧ x = m n + 2 - j := ⟨m n + 2 - x, by omega, by omega⟩
  have e1 := a_eq hk h hL n j hj
  have e2 := a_eq hk h hL n j₀ h1
  have e3 := hmin j
  have b := wpow_pos (q + 1)
  have up : a L j - a L j₀ ≤ 1 - w ^ (q + 1) := by
    have lt1 := a_lt hk h hL j j₀
    rcases lt_trichotomy j j₀ with hlt | rfl | hgt
    · have g := gap_even q hq ((j₀ - j : ℕ) : ℤ) (P L j₀ - P L j + 1)
        (by exact_mod_cast Nat.sub_pos_of_lt hlt) (by exact_mod_cast (by omega : j₀ - j < Nat.fib (q + 2)))
      have ee : a L j - a L j₀ = ((((j₀ - j : ℕ) : ℤ)) : ℝ) * φ - ((P L j₀ - P L j + 1 : ℤ) : ℝ) + 1 := by
        unfold a
        rw [Int.cast_natCast, Nat.cast_sub hlt.le]
        push_cast; ring
      have := wpow_succ_lt q
      rcases g with g | g <;> linarith
    · linarith [wpow_le_one (q + 1)]
    · have g := gap_odd (q + 1) hq.add_one ((j - j₀ : ℕ) : ℤ) (P L j - P L j₀ - 1)
        (by exact_mod_cast Nat.sub_pos_of_lt hgt)
        (by exact_mod_cast (by omega : j - j₀ < Nat.fib (q + 3)))
      have ee : a L j - a L j₀ = 1 - ((((j - j₀ : ℕ) : ℤ) : ℝ) * φ - ((P L j - P L j₀ - 1 : ℤ) : ℝ)) := by
        unfold a
        rw [Int.cast_natCast, Nat.cast_sub hgt.le]
        push_cast; ring
      have := wpow_pos (q + 1 + 1)
      rcases g with g | g <;> linarith
  constructor <;> linarith

lemma u_step (hk : k ≤ m₀) (h : IsIndexSeq fibWord m₀ k m) (hL : IsLimitReverse fibWord k m L)
    {j₀ : ℕ} (hmin : ∀ i, a L j₀ ≤ a L i) {q n : ℕ} (hq : Even q)
    (h1 : j₀ + Nat.fib (q + 1) ≤ k + n + 1) (h2 : k + n + 1 < j₀ + Nat.fib (q + 3))
    (h3 : j₀ < Nat.fib (q + 2)) :
    ∃ J : ℤ, f (m (n + 1) + 2 - j₀) = f (m n + 2 - j₀) - w ^ (q + 2) + J * w ^ (q + 1) := by
  have hle := le_index hk h n
  obtain ⟨t, t0, ht, ⟨p, hp⟩, hleast⟩ := step_ok hk h n
  have hu := u_lt hk h hL hmin hq.add_one h1
  have hu' := u_lt hk h hL hmin (n := n + 1) hq.add_one (by omega)
  have sh := hp (m n + 2 - j₀) (by omega) (by omega)
  have eN : m (n + 1) + 2 - j₀ = m n + 2 - j₀ + t := by omega
  have eu : f (m (n + 1) + 2 - j₀) = f (m n + 2 - j₀) + ((t : ℝ) * φ - p) := by
    rw [eN]; unfold f; rw [sh]; push_cast; ring
  have n0 := f_nonneg (m n + 2 - j₀)
  have n1 := f_nonneg (m (n + 1) + 2 - j₀)
  have b1 := wpow_pos (q + 1)
  have b2 := wpow_pos (q + 2)
  have b3 := wpow_pos (q + 3)
  have c1 : w ^ (q + 3) = w ^ (q + 1) - w ^ (q + 2) := wpow_add_two (q + 1)
  have c2 : w ^ (q + 2) = w ^ q - w ^ (q + 1) := wpow_add_two q
  have c3 := wpow_le_one q
  have t0' : (0 : ℤ) < t := by exact_mod_cast t0
  have o2 : (-w) ^ (q + 2) = w ^ (q + 2) := (hq.add (by decide : Even 2)).neg_pow w
  have o3 : (-w) ^ (q + 3) = -w ^ (q + 3) := (hq.add_odd (by decide : Odd 3)).neg_pow w
  have e2 := fib_mul_phi (q + 2)
  have e3 := fib_mul_phi (q + 3)
  rw [o2] at e2
  rw [o3] at e3
  rcases le_or_gt (w ^ (q + 2)) (f (m n + 2 - j₀)) with hc | hc
  · refine ⟨0, ?_⟩
    have ok2 : Ok (m n) (k + n) (Nat.fib (q + 2)) :=
      ok_of hk h hL hmin hq (by omega) h2 h3 (p := Nat.fib (q + 3)) (by push_cast; linarith)
        (by push_cast; linarith)
    have tle : t ≤ Nat.fib (q + 2) := by
      by_contra hh; exact hleast _ (Nat.fib_pos.2 (by omega)) (by omega) ok2
    have teq : t = Nat.fib (q + 2) := by
      by_contra hh
      have g := gap_even q hq t p t0' (by exact_mod_cast (by omega : t < Nat.fib (q + 2)))
      push_cast at g
      rcases g with g | g <;> linarith
    rw [teq] at eu
    have hz := int_zero (z := (Nat.fib (q + 3) : ℤ) - p) (by push_cast; linarith) (by push_cast; linarith)
    have hz' : ((Nat.fib (q + 3) : ℤ) : ℝ) - p = 0 := by exact_mod_cast hz
    push_cast at hz' ⊢
    linarith
  · refine ⟨1, ?_⟩
    have ok3 : Ok (m n) (k + n) (Nat.fib (q + 3)) :=
      ok_of hk h hL hmin hq (by omega) h2 h3 (p := Nat.fib (q + 4)) (by push_cast; linarith)
        (by push_cast; linarith)
    have tle : t ≤ Nat.fib (q + 3) := by
      by_contra hh; exact hleast _ (Nat.fib_pos.2 (by omega)) (by omega) ok3
    have teq : t = Nat.fib (q + 3) := by
      by_contra hh
      have g := gap_odd (q + 1) hq.add_one t p t0' (by exact_mod_cast (by omega : t < Nat.fib (q + 3)))
      push_cast at g
      rcases g with g | g <;> linarith
    rw [teq] at eu
    have hz := int_zero (z := (Nat.fib (q + 4) : ℤ) - p) (by push_cast; linarith) (by push_cast; linarith)
    have hz' : ((Nat.fib (q + 4) : ℤ) : ℝ) - p = 0 := by exact_mod_cast hz
    push_cast at hz' ⊢
    linarith

lemma u_phase (hk : k ≤ m₀) (h : IsIndexSeq fibWord m₀ k m) (hL : IsLimitReverse fibWord k m L)
    {j₀ : ℕ} (hmin : ∀ i, a L j₀ ≤ a L i) {q : ℕ} (hq : Even q)
    (h1 : k + 1 ≤ Nat.fib (q + 1)) (h3 : j₀ < Nat.fib (q + 2)) :
    ∃ J : ℤ, f (m (j₀ + Nat.fib (q + 3) - (k + 1)) + 2 - j₀) =
      f (m (j₀ + Nat.fib (q + 1) - (k + 1)) + 2 - j₀) + w ^ (q + 1) * w ^ (q + 2)
        + J * w ^ (q + 1) := by
  have hf : Nat.fib (q + 3) = Nat.fib (q + 1) + Nat.fib (q + 2) := Nat.fib_add_two
  have key : ∀ i ≤ Nat.fib (q + 2), ∃ J : ℤ,
      f (m (j₀ + Nat.fib (q + 1) - (k + 1) + i) + 2 - j₀) =
        f (m (j₀ + Nat.fib (q + 1) - (k + 1)) + 2 - j₀) - i * w ^ (q + 2) + J * w ^ (q + 1) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨0, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨J, hJ⟩ := ih (by omega)
      obtain ⟨J', hJ'⟩ := u_step hk h hL hmin (n := j₀ + Nat.fib (q + 1) - (k + 1) + i) hq
        (by omega) (by omega) h3
      refine ⟨J + J', ?_⟩
      rw [← add_assoc, hJ', hJ]
      push_cast; ring
  obtain ⟨J, hJ⟩ := key _ le_rfl
  rw [show j₀ + Nat.fib (q + 1) - (k + 1) + Nat.fib (q + 2) = j₀ + Nat.fib (q + 3) - (k + 1) by omega] at hJ
  refine ⟨J - Nat.fib (q + 1), ?_⟩
  rw [hJ]
  have e2 := fib_mul_phi (q + 2)
  rw [(hq.add (by decide : Even 2)).neg_pow w, phi_eq] at e2
  have hf' : (Nat.fib (q + 3) : ℝ) = Nat.fib (q + 1) + Nat.fib (q + 2) := by exact_mod_cast hf
  have e : (Nat.fib (q + 2) : ℝ) * w = Nat.fib (q + 1) - w ^ (q + 2) := by
    have : (Nat.fib (q + 2 + 1) : ℝ) = Nat.fib (q + 3) := rfl
    rw [this] at e2; linarith
  have e' : w ^ (q + 2) = w ^ (q + 1) * w := pow_succ _ _
  push_cast
  linear_combination (-(w ^ (q + 1))) * e - (Nat.fib (q + 2) : ℝ) * e'

end Seq


/-- `y = a + b w` with Galois conjugate `z` -/
def IsC (y z : ℝ) : Prop := ∃ a b : ℤ, y = a + b * w ∧ z = a + b * (-1 - w)

lemma IsC.add {y z y' z' : ℝ} (h : IsC y z) (h' : IsC y' z') : IsC (y + y') (z + z') := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  obtain ⟨c, d, rfl, rfl⟩ := h'
  exact ⟨a + c, b + d, by push_cast; ring, by push_cast; ring⟩

lemma IsC.mul {y z y' z' : ℝ} (h : IsC y z) (h' : IsC y' z') : IsC (y * y') (z * z') := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  obtain ⟨c, d, rfl, rfl⟩ := h'
  have e := w_sq
  refine ⟨a * c + b * d, a * d + b * c - b * d, ?_, ?_⟩
  · push_cast; linear_combination ((b : ℝ) * d) * e
  · push_cast; linear_combination ((b : ℝ) * d) * e

lemma IsC.pow {y z : ℝ} (h : IsC y z) (n : ℕ) : IsC (y ^ n) (z ^ n) := by
  induction n with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma isC_int (a : ℤ) : IsC a a := ⟨a, 0, by simp, by simp⟩
lemma isC_w : IsC w (-1 - w) := ⟨0, 1, by simp, by simp⟩
lemma isC_phi : IsC φ (-w) := ⟨1, 1, by rw [phi_eq]; simp, by push_cast; ring⟩
lemma isC_s : IsC (1 + 2 * w) (-(1 + 2 * w)) := ⟨1, 2, by push_cast; ring, by push_cast; ring⟩

lemma IsC.one_le {y z : ℝ} (h : IsC y z) (hy : 0 < y) : 1 ≤ y * |z| := by
  obtain ⟨a, b, h1, h2⟩ := h
  have e := w_sq
  have hN : y * z = ((a * a - a * b - b * b : ℤ) : ℝ) := by
    rw [h1, h2]; push_cast; linear_combination (-(b : ℝ) * b) * e
  have hz : z ≠ 0 := by
    intro h0
    have hw : Irrational w := by
      have := goldenRatio_irrational.sub_intCast 1
      simpa [w] using this
    by_cases hb : b = 0
    · subst hb
      rw [h0] at h2
      have : (a : ℝ) = 0 := by simpa using h2.symm
      rw [h1, this] at hy
      simp at hy
    · refine hw ⟨(a - b) / b, ?_⟩
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      push_cast
      rw [div_eq_iff hb']
      rw [h0] at h2
      linarith
  have hne : (a * a - a * b - b * b : ℤ) ≠ 0 := by
    intro h0
    rw [h0] at hN
    push_cast at hN
    rcases mul_eq_zero.1 hN with h | h
    · linarith
    · exact hz h
  have h3 : (1 : ℝ) ≤ |((a * a - a * b - b * b : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  rw [← hN, abs_mul, abs_of_pos hy] at h3
  exact h3

/-- no sequence satisfies the renormalised recursion forever -/
lemma no_orbit (q₀ : ℕ) (U : ℕ → ℝ) (z₀ : ℝ) (h0 : IsC (U 0) z₀)
    (hpos : ∀ i, 0 < U i) (hlt : ∀ i, U i < w ^ (q₀ + 2 * i + 1))
    (hrec : ∀ i, ∃ J : ℤ, U (i + 1) = U i + w ^ (q₀ + 2 * i + 1) * w ^ (q₀ + 2 * i + 2)
      + J * w ^ (q₀ + 2 * i + 1)) : False := by
  have ew := w_sq
  have w0 := w_pos
  have w1 := w_lo
  have w2 := w_hi
  have hphi : φ ^ 2 = 2 + w := by rw [phi_eq]; linear_combination ew
  have hinv : ∀ n : ℕ, φ ^ n * w ^ n = 1 := by
    intro n
    rw [← mul_pow, phi_eq, show (1 + w) * w = 1 by linear_combination ew, one_pow]
  have pp : ∀ n : ℕ, 0 < φ ^ n := fun n => pow_pos goldenRatio_pos n
  set y : ℕ → ℝ := fun i => (1 + 2 * w) * (U i * φ ^ (q₀ + 2 * i + 1)) + φ ^ 2 * w ^ (q₀ + 2 * i + 2) with hy
  have v0 : ∀ i, 0 < U i * φ ^ (q₀ + 2 * i + 1) := fun i => mul_pos (hpos i) (pp _)
  have v1 : ∀ i, U i * φ ^ (q₀ + 2 * i + 1) < 1 := by
    intro i
    have := mul_lt_mul_of_pos_right (hlt i) (pp (q₀ + 2 * i + 1))
    rwa [mul_comm (w ^ _), hinv] at this
  have hy0 : ∀ i, 0 < y i := by
    intro i
    have := v0 i
    have := wpow_pos (q₀ + 2 * i + 2)
    simp only [hy, hphi]; positivity
  have hy5 : ∀ i, y i < 6 := by
    intro i
    have := v1 i
    have := wpow_le_one (q₀ + 2 * i + 2)
    simp only [hy, hphi]; nlinarith
  have hstep : ∀ i, ∃ J : ℤ, (J = 0 ∨ J = -1) ∧ y (i + 1) = (2 + w) * (y i + (1 + 2 * w) * J) := by
    intro i
    obtain ⟨J, hJ⟩ := hrec i
    have hX := hinv (q₀ + 2 * i + 1)
    have a1 := v0 i
    have a2 := v1 i
    have a3 := v0 (i + 1)
    have a4 := v1 (i + 1)
    have ev : U (i + 1) * φ ^ (q₀ + 2 * (i + 1) + 1) =
        (2 + w) * (U i * φ ^ (q₀ + 2 * i + 1) + w ^ (q₀ + 2 * i + 2) + J) := by
      rw [show q₀ + 2 * (i + 1) + 1 = q₀ + 2 * i + 1 + 2 by ring, pow_add φ, hphi, hJ]
      linear_combination ((2 + w) * (w ^ (q₀ + 2 * i + 2) + J)) * hX
    have b1 := wpow_pos (q₀ + 2 * i + 2)
    have b2 : w ^ (q₀ + 2 * i + 2) ≤ w ^ 2 := by
      rw [show q₀ + 2 * i + 2 = 2 + (q₀ + 2 * i) by ring, pow_add]
      nlinarith [wpow_le_one (q₀ + 2 * i), wpow_pos (q₀ + 2 * i)]
    refine ⟨J, ?_, ?_⟩
    · rw [ev] at a3 a4
      have c1 : 0 < U i * φ ^ (q₀ + 2 * i + 1) + w ^ (q₀ + 2 * i + 2) + J :=
        pos_of_mul_pos_right a3 (by linarith)
      have c2 : (J : ℝ) < 1 := by nlinarith
      have c3 : (-2 : ℝ) < J := by nlinarith
      have c2' : J < 1 := by exact_mod_cast c2
      have c3' : -2 < J := by exact_mod_cast c3
      omega
    · have ep : w ^ (q₀ + 2 * (i + 1) + 2) = w ^ (q₀ + 2 * i + 2) * (1 - w) := by
        rw [show q₀ + 2 * (i + 1) + 2 = q₀ + 2 * i + 2 + 2 by ring, pow_add w (q₀ + 2 * i + 2) 2, ew]
      simp only [hy]
      rw [ev, hphi, ep]
      ring
  have hz0 : ∃ z, IsC (y 0) z := by
    refine ⟨_, ((isC_s.mul (h0.mul (isC_phi.pow (q₀ + 2 * 0 + 1)))).add
      ((isC_phi.pow 2).mul (isC_w.pow (q₀ + 2 * 0 + 2))))⟩
  obtain ⟨z1, hz1⟩ := hz0
  have hz : ∀ i, ∃ z, IsC (y i) z ∧ |z| ≤ |z1| + 2 := by
    intro i
    induction i with
    | zero => exact ⟨z1, hz1, by linarith⟩
    | succ i ih =>
      obtain ⟨z, h1, h2⟩ := ih
      obtain ⟨J, hJ, h3⟩ := hstep i
      refine ⟨(-w) ^ 2 * (z + -(1 + 2 * w) * J), ?_, ?_⟩
      · rw [h3, ← hphi]
        exact (isC_phi.pow 2).mul (h1.add (isC_s.mul (isC_int J)))
      · have hJ' : |(J : ℝ)| ≤ 1 := by rcases hJ with rfl | rfl <;> simp
        have t1 : |z + -(1 + 2 * w) * J| ≤ |z| + (1 + 2 * w) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_neg, abs_of_pos (by linarith : 0 < 1 + 2 * w)]
          nlinarith
        rw [abs_mul, neg_sq, abs_of_pos (by positivity : 0 < w ^ 2), ew]
        have := abs_nonneg z1
        nlinarith [abs_nonneg (z + -(1 + 2 * w) * J)]
  set M := |z1| + 2 with hM
  have M0 : 0 < M := by have := abs_nonneg z1; linarith
  have hlow : ∀ i, 1 ≤ y i * M := by
    intro i
    obtain ⟨z, h1, h2⟩ := hz i
    exact (h1.one_le (hy0 i)).trans (mul_le_mul_of_nonneg_left h2 (hy0 i).le)
  obtain ⟨i₀, hi₀⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (8 * M) by positivity) (show w < 1 by linarith)
  have hJ0 : ∀ i, i₀ ≤ i → 2 * y i ≤ y (i + 1) := by
    intro i hi
    obtain ⟨J, hJ, h3⟩ := hstep i
    rcases hJ with rfl | rfl
    · rw [h3]; have := hy0 i; push_cast; nlinarith
    · exfalso
      have s1 : w ^ (q₀ + 2 * i + 2) ≤ w ^ i₀ := pow_le_pow_of_le_one w0.le (by linarith) (by omega)
      have s2 := wpow_pos (q₀ + 2 * i + 2)
      have s3 : y (i + 1) < 8 * w ^ (q₀ + 2 * i + 2) := by
        rw [h3]
        simp only [hy, hphi]
        have := v1 i
        push_cast
        nlinarith [mul_pos (show 0 < 2 + w by linarith) (mul_pos (show 0 < 1 + 2 * w by linarith) (sub_pos.2 this))]
      have s4 := hlow (i + 1)
      have s5 : w ^ i₀ * (8 * M) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hi₀
      nlinarith
  have hgrow : ∀ l, 2 ^ l * y i₀ ≤ y (i₀ + l) := by
    intro l
    induction l with
    | zero => simp
    | succ l ih => have := hJ0 (i₀ + l) (by omega); rw [← add_assoc, pow_succ]; linarith
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (6 * M) (show (1 : ℝ) < 2 by norm_num)
  have g1 := hgrow l
  have g2 := hy5 (i₀ + l)
  have g3 := hlow i₀
  have g4 : (0 : ℝ) < 2 ^ l := by positivity
  nlinarith

section Seq
variable {m₀ k : ℕ} {m : ℕ → ℕ} {L : ℕ → ℤ}

lemma no_touch (hk : k ≤ m₀) (h : IsIndexSeq fibWord m₀ k m) (hL : IsLimitReverse fibWord k m L)
    (j₀ : ℕ) : ¬ ∀ i, a L j₀ ≤ a L i := by
  intro hmin
  set q₀ := 2 * (k + j₀ + 5) with hq₀
  have hq : ∀ i, Even (q₀ + 2 * i) := fun i => ⟨k + j₀ + 5 + i, by omega⟩
  have g1 : ∀ i, k + 1 ≤ Nat.fib (q₀ + 2 * i + 1) := fun i =>
    le_trans (by omega) (Nat.le_fib_self (n := q₀ + 2 * i + 1) (by omega))
  have g2 : ∀ i, j₀ < Nat.fib (q₀ + 2 * i + 2) := fun i =>
    lt_of_lt_of_le (by omega) (Nat.le_fib_self (n := q₀ + 2 * i + 2) (by omega))
  refine no_orbit q₀ (fun i => f (m (j₀ + Nat.fib (q₀ + 2 * i + 1) - (k + 1)) + 2 - j₀)) _
    ⟨((m (j₀ + Nat.fib (q₀ + 2 * 0 + 1) - (k + 1)) + 2 - j₀ : ℕ) : ℤ) -
      A (m (j₀ + Nat.fib (q₀ + 2 * 0 + 1) - (k + 1)) + 2 - j₀),
      ((m (j₀ + Nat.fib (q₀ + 2 * 0 + 1) - (k + 1)) + 2 - j₀ : ℕ) : ℤ), ?_, rfl⟩ ?_ ?_ ?_
  · unfold f; rw [phi_eq]; push_cast; ring
  · intro i
    have := le_index hk h (j₀ + Nat.fib (q₀ + 2 * i + 1) - (k + 1))
    have := g1 i
    exact f_pos (by omega)
  · intro i
    have := g1 i
    exact u_lt hk h hL hmin (hq i).add_one (by omega)
  · intro i
    exact u_phase hk h hL hmin (hq i) (g1 i) (g2 i)

/-- **A245920 (Zabolotskii's formula), any initial block**: partial sums of the limit-reverse
are `⌊φ j + c⌋`. -/
theorem partialSums_eq_floor (hk : k ≤ m₀) (h : IsIndexSeq fibWord m₀ k m)
    (hL : IsLimitReverse fibWord k m L) :
    ∃ c : ℝ, ∀ j : ℕ, ⌊φ * j + c⌋ = ∑ i ∈ Finset.range j, L i := by
  have bdd : BddAbove (Set.range (a L)) := ⟨a L 0 + 1, by
    rintro _ ⟨i, rfl⟩; exact (a_lt hk h hL i 0).le⟩
  refine ⟨⨆ i, a L i, fun j => ?_⟩
  have h1 : a L j ≤ ⨆ i, a L i := le_ciSup bdd j
  have h2 : ⨆ i, a L i < a L j + 1 := by
    by_contra hc
    push Not at hc
    refine no_touch hk h hL j fun i => ?_
    have : ⨆ l, a L l ≤ a L i + 1 := ciSup_le fun l => (a_lt hk h hL l i).le
    linarith
  rw [Int.floor_eq_iff]
  have h3 : a L j = ((∑ i ∈ Finset.range j, L i : ℤ) : ℝ) - (j : ℝ) * φ := rfl
  rw [h3] at h1 h2
  constructor <;> linarith

/-- the limit-reverse is the difference sequence of `⌊φ n + c⌋`. -/
theorem limitReverse_sturmian (hk : k ≤ m₀) (h : IsIndexSeq fibWord m₀ k m)
    (hL : IsLimitReverse fibWord k m L) :
    ∃ c : ℝ, ∀ n : ℕ, L n = ⌊φ * (n + 1) + c⌋ - ⌊φ * n + c⌋ := by
  obtain ⟨c, hc⟩ := partialSums_eq_floor hk h hL
  refine ⟨c, fun n => ?_⟩
  have h1 := hc (n + 1)
  push_cast at h1
  rw [h1, hc n, Finset.sum_range_succ]; ring

end Seq


/-- window of admissible offsets when `fib (s+1) ≤ n + 5 < fib (s+2)` -/
def Win (s : ℕ) (e : ℝ) : Prop :=
  (Even s → -w ^ s ≤ e ∧ e < w ^ (s + 1)) ∧ (Odd s → -w ^ (s + 1) ≤ e ∧ e < w ^ s)

lemma win_diff {s : ℕ} {e e' : ℝ} (h : Win (s + 1) e) (h' : Win (s + 1) e') : |e - e'| < w ^ s := by
  have c : w ^ (s + 2) = w ^ s - w ^ (s + 1) := wpow_add_two s
  rw [abs_lt]
  rcases Nat.even_or_odd (s + 1) with hs | hs
  · have a := h.1 hs; have b := h'.1 hs
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  · have a := h.2 hs; have b := h'.2 hs
    constructor <;> linarith [a.1, a.2, b.1, b.2]

lemma win_move {s : ℕ} {e : ℝ} (h : Win s e) : Win s (e - (-w) ^ s) ∨ Win s (e - (-w) ^ (s + 1)) := by
  have b1 := wpow_pos s
  have b2 := wpow_pos (s + 1)
  have b3 := wpow_succ_lt s
  rcases Nat.even_or_odd s with hs | hs
  · have a := h.1 hs
    have no : ¬ Odd s := Nat.not_odd_iff_even.2 hs
    rw [hs.neg_pow, hs.add_one.neg_pow]
    rcases le_or_gt 0 e with he | he
    · left; exact ⟨fun _ => ⟨by linarith, by linarith [a.2]⟩, fun g => absurd g no⟩
    · right; exact ⟨fun _ => ⟨by linarith [a.1], by linarith⟩, fun g => absurd g no⟩
  · have a := h.2 hs
    have no : ¬ Even s := Nat.not_even_iff_odd.2 hs
    rw [hs.neg_pow, hs.add_one.neg_pow]
    rcases le_or_gt 0 e with he | he
    · right; exact ⟨fun g => absurd g no, fun _ => ⟨by linarith, by linarith [a.2]⟩⟩
    · left; exact ⟨fun g => absurd g no, fun _ => ⟨by linarith [a.1], by linarith⟩⟩

lemma win_iff {s n : ℕ} (hs : 4 ≤ s) (h1 : Nat.fib (s + 1) ≤ n + 5) (h2 : n + 5 < Nat.fib (s + 2))
    (e : ℝ) : Win s e ↔ ∀ i, 3 ≤ i → i ≤ n + 5 → f i - 1 ≤ e ∧ e < f i := by
  have f4 : 3 ≤ Nat.fib s := le_trans (by decide : 3 ≤ Nat.fib 4) (Nat.fib_mono hs)
  have f5 : Nat.fib s ≤ Nat.fib (s + 1) := Nat.fib_le_fib_succ
  have small : ∀ r, 1 ≤ r → w ^ r < 1 := fun r hr => pow_lt_one₀ w_pos.le (by linarith [w_hi]) (by omega)
  have fo : ∀ r, Odd r → 1 ≤ r → f (Nat.fib r) = w ^ r := by
    intro r ho hr
    have e := fib_mul_phi r
    rw [ho.neg_pow] at e
    have : A (Nat.fib r) = Nat.fib (r + 1) := by
      unfold A; rw [Int.floor_eq_iff, e]; push_cast
      constructor <;> linarith [wpow_pos r, small r hr]
    unfold f; rw [this, e]; push_cast; ring
  have fe : ∀ r, Even r → 1 ≤ r → f (Nat.fib r) = 1 - w ^ r := by
    intro r ho hr
    have e := fib_mul_phi r
    rw [ho.neg_pow] at e
    have : A (Nat.fib r) = Nat.fib (r + 1) - 1 := by
      unfold A; rw [Int.floor_eq_iff, e]; push_cast
      constructor <;> linarith [wpow_pos r, small r hr]
    unfold f; rw [this, e]; push_cast; ring
  have b1 := wpow_pos s
  have b2 := wpow_pos (s + 1)
  rcases Nat.even_or_odd s with ho | ho
  · have no : ¬ Odd s := Nat.not_odd_iff_even.2 ho
    constructor
    · intro h i hi1 hi2
      have a := h.1 ho
      have g := gap_even s ho i (A i) (by exact_mod_cast (by omega : 0 < i)) (by exact_mod_cast (by omega : i < Nat.fib (s + 2)))
      have g' := gap_even s ho i (A i + 1) (by exact_mod_cast (by omega : 0 < i)) (by exact_mod_cast (by omega : i < Nat.fib (s + 2)))
      have r1 := f_nonneg i
      have r2 := f_lt_one i
      have r3 : f i = (i : ℝ) * φ - A i := rfl
      push_cast at g g'
      constructor
      · rcases g' with g' | g' <;> linarith [a.1]
      · rcases g with g | g <;> linarith [a.2]
    · intro h
      refine ⟨fun _ => ?_, fun g => absurd g no⟩
      have a := h _ f4 (by omega)
      have b := h _ (f4.trans f5) h1
      rw [fe s ho (by omega)] at a
      rw [fo (s + 1) ho.add_one (by omega)] at b
      constructor <;> linarith [a.1, b.2]
  · have no : ¬ Even s := Nat.not_even_iff_odd.2 ho
    constructor
    · intro h i hi1 hi2
      have a := h.2 ho
      have g := gap_odd s ho i (A i) (by exact_mod_cast (by omega : 0 < i)) (by exact_mod_cast (by omega : i < Nat.fib (s + 2)))
      have g' := gap_odd s ho i (A i + 1) (by exact_mod_cast (by omega : 0 < i)) (by exact_mod_cast (by omega : i < Nat.fib (s + 2)))
      have r1 := f_nonneg i
      have r2 := f_lt_one i
      have r3 : f i = (i : ℝ) * φ - A i := rfl
      push_cast at g g'
      constructor
      · rcases g' with g' | g' <;> linarith [a.1]
      · rcases g with g | g <;> linarith [a.2]
    · intro h
      refine ⟨fun g => absurd g no, fun _ => ?_⟩
      have a := h _ f4 (by omega)
      have b := h _ (f4.trans f5) h1
      rw [fo s ho (by omega)] at a
      rw [fe (s + 1) ho.add_one (by omega)] at b
      constructor <;> linarith [b.1, a.2]

variable {m : ℕ → ℕ}

/-- signed offset of `(m n + 5) φ` from the integer `p` -/
noncomputable def off (m : ℕ → ℕ) (n : ℕ) (p : ℤ) : ℝ := ((m n + 5 : ℕ) : ℝ) * φ - p

lemma ok_iff_win (h : IsIndexSeq fibWord 3 1 m) {s n : ℕ} (hs : 4 ≤ s)
    (h1 : Nat.fib (s + 1) ≤ n + 5) (h2 : n + 5 < Nat.fib (s + 2)) {p : ℤ} (hw : Win s (off m n p))
    (t : ℕ) : Ok (m n) (1 + n) t ↔ ∃ p' : ℤ, Win s (off m n p + ((t : ℝ) * φ - p')) := by
  have hle := le_index (by norm_num) h n
  have hw' := (win_iff hs h1 h2 _).1 hw
  have m3 : n + 3 ≤ m n := by
    clear hw hw'
    clear hs h1 h2
    induction n with
    | zero => rw [h.zero]
    | succ n ih => have := (h.step n).1.1; have := ih (le_index (by norm_num) h n); omega
  have ff : ∀ i, 3 ≤ i → i ≤ n + 5 → f (m n + 5 - i) = 1 - f i + off m n p := by
    intro i hi1 hi2
    have b := hw' i hi1 hi2
    have r : ((m n + 5 - i : ℕ) : ℝ) * φ = ((p - 1 - A i : ℤ) : ℝ) + (1 - f i + off m n p) := by
      unfold off f; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have : A (m n + 5 - i) = p - 1 - A i := by
      unfold A at *
      rw [Int.floor_eq_iff, r]
      constructor <;> linarith [b.1, b.2]
    unfold f at *
    rw [this, r]; ring
  unfold Ok
  refine exists_congr fun p' => ?_
  rw [win_iff hs h1 h2]
  constructor
  · intro H i hi1 hi2
    have := (A_shift _ _ _).1 (H (m n + 5 - i) (by omega) (by omega))
    rw [ff i hi1 hi2] at this
    constructor <;> linarith [this.1, this.2]
  · intro H x hx1 hx2
    rw [A_shift]
    obtain ⟨i, hi1, hi2, rfl⟩ : ∃ i, 3 ≤ i ∧ i ≤ n + 5 ∧ x = m n + 5 - i :=
      ⟨m n + 5 - x, by omega, by omega, by omega⟩
    have b := H i hi1 hi2
    rw [ff i hi1 hi2]
    constructor <;> linarith [b.1, b.2]

lemma win_step (h : IsIndexSeq fibWord 3 1 m) {s n : ℕ} (hs : 4 ≤ s)
    (h1 : Nat.fib (s + 1) ≤ n + 5) (h2 : n + 5 < Nat.fib (s + 2)) {p : ℤ} (hw : Win s (off m n p)) :
    ∃ p' J : ℤ, Win s (off m (n + 1) p') ∧
      off m (n + 1) p' = off m n p - (-w) ^ s + J * (-w) ^ (s - 1) := by
  obtain ⟨t, t0, ht, hok, hleast⟩ := step_ok (by norm_num) h n
  obtain ⟨r, hr⟩ := return_fib t0 hok hleast
  obtain ⟨p', hp'⟩ := (ok_iff_win h hs h1 h2 hw t).1 hok
  have r0 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h'
    · simp at hr; omega
    · exact h'
  have rle : r ≤ s + 1 := by
    by_contra hc
    have big : ∀ r', r' ≤ s + 1 → Nat.fib r' < t := by
      intro r' hr'
      rw [hr]
      calc Nat.fib r' ≤ Nat.fib (s + 1) := Nat.fib_mono hr'
        _ < Nat.fib (s + 2) := Nat.fib_lt_fib_succ (by omega)
        _ ≤ Nat.fib r := Nat.fib_mono (by omega)
    have good : ∀ r', 1 ≤ r' → r' ≤ s + 1 → ¬ Win s (off m n p - (-w) ^ r') := by
      intro r' hr1 hr2 hW
      refine hleast _ (Nat.fib_pos.2 hr1) (big r' hr2) ((ok_iff_win h hs h1 h2 hw _).2 ⟨Nat.fib (r' + 1), ?_⟩)
      have e := fib_mul_phi r'
      push_cast
      rwa [show off m n p + ((Nat.fib r' : ℝ) * φ - Nat.fib (r' + 1)) = off m n p - (-w) ^ r' by linarith]
    rcases win_move hw with g | g
    · exact good s (by omega) (by omega) g
    · exact good (s + 1) (by omega) le_rfl g
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have d := win_diff hp' hw
  have e := fib_mul_phi r
  have ab : |(-w) ^ r| = w ^ r := by rw [abs_pow, abs_neg, abs_of_pos w_pos]
  have ab1 := abs_le.1 ab.le
  have wr : w ^ r ≤ w := by
    calc w ^ r ≤ w ^ 1 := pow_le_pow_of_le_one w_pos.le (by linarith [w_hi]) r0
      _ = w := pow_one w
  have ws : w ^ s' ≤ w ^ 3 := pow_le_pow_of_le_one w_pos.le (by linarith [w_hi]) (by omega)
  have w3 : w ^ 3 = 2 * w - 1 := by have := w_sq; rw [pow_succ, this]; linarith [this, sq w]
  rw [show off m n p + ((t : ℝ) * φ - p') - off m n p = (t : ℝ) * φ - p' by ring, hr, e, abs_lt] at d
  have hz := int_zero (z := (Nat.fib (r + 1) : ℤ) - p') (by push_cast; linarith [w_hi, d.1, d.2, ab1.1, ab1.2])
    (by push_cast; linarith [w_hi, d.1, d.2, ab1.1, ab1.2])
  have hz' : ((Nat.fib (r + 1) : ℤ) : ℝ) - p' = 0 := by exact_mod_cast hz
  push_cast at hz'
  have rge : s' + 1 ≤ r := by
    by_contra hc
    have : w ^ s' ≤ w ^ r := pow_le_pow_of_le_one w_pos.le (by linarith [w_hi]) (by omega)
    have : |(-w) ^ r| < w ^ s' := by rw [abs_lt]; constructor <;> linarith [d.1, d.2]
    linarith
  have eo : off m (n + 1) (p + p') = off m n p - (-w) ^ r := by
    unfold off
    rw [ht, hr]
    push_cast
    linear_combination e + hz'
  refine ⟨p + p', if r = s' + 1 then 0 else -1, ?_, ?_⟩
  · rw [eo]
    have : off m n p + ((t : ℝ) * φ - p') = off m n p - (-w) ^ r := by rw [hr]; linear_combination e + hz'
    rwa [this] at hp'
  · rw [eo]
    simp only [Nat.add_sub_cancel]
    split_ifs with hh
    · rw [hh]; push_cast; ring
    · obtain rfl : r = s' + 2 := by omega
      have := w_sq
      push_cast
      rw [pow_add (-w) s' 2, pow_succ (-w) s']
      linear_combination (-(-w) ^ s') * this

lemma win_target {s : ℕ} (r : ℕ) (hr' : s + 1 ≤ r) : Win s (-w ^ r) := by
  have b0 := wpow_pos r
  have b1 : w ^ r ≤ w ^ (s + 1) := pow_le_pow_of_le_one w_pos.le (by linarith [w_hi]) hr'
  have b2 := wpow_succ_lt s
  have b3 := wpow_pos (s + 1)
  exact ⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => ⟨by linarith, by linarith⟩⟩

/-- at step `F_q - 5` the index is `F_{2q-4} - 5` -/
lemma index_at_fib (h : IsIndexSeq fibWord 3 1 m) (d : ℕ) :
    m (Nat.fib (d + 5) - 5) + 5 = Nat.fib (2 * d + 6) := by
  induction d with
  | zero => show m 0 + 5 = 8; rw [h.zero]
  | succ d ih =>
    have f5 : 5 ≤ Nat.fib (d + 5) := le_trans (by decide : 5 ≤ Nat.fib 5) (Nat.fib_mono (by omega))
    have f6 : Nat.fib (d + 6) = Nat.fib (d + 4) + Nat.fib (d + 5) := Nat.fib_add_two
    have ev : Even (2 * d + 6) := ⟨d + 3, by ring⟩
    have ev' : Even (2 * d + 8) := ⟨d + 4, by ring⟩
    have start : off m (Nat.fib (d + 5) - 5) (Nat.fib (2 * d + 7)) = -w ^ (2 * d + 6) := by
      unfold off
      rw [ih]
      have e := fib_mul_phi (2 * d + 6)
      rw [ev.neg_pow] at e
      push_cast; linarith
    have key : ∀ i ≤ Nat.fib (d + 4), ∃ p J : ℤ, Win (d + 4) (off m (Nat.fib (d + 5) - 5 + i) p) ∧
        off m (Nat.fib (d + 5) - 5 + i) p =
          -w ^ (2 * d + 6) - i * (-w) ^ (d + 4) + J * (-w) ^ (d + 3) := by
      intro i
      induction i with
      | zero =>
        intro _
        refine ⟨Nat.fib (2 * d + 7), 0, ?_, ?_⟩
        · rw [add_zero, start]; exact win_target _ (by omega)
        · rw [add_zero, start]; simp
      | succ i ihi =>
        intro hi
        obtain ⟨p, J, w1, w2⟩ := ihi (by omega)
        obtain ⟨p', J', w3, w4⟩ := win_step h (by omega : 4 ≤ d + 4)
          (show Nat.fib (d + 5) ≤ Nat.fib (d + 5) - 5 + i + 5 by omega)
          (show Nat.fib (d + 5) - 5 + i + 5 < Nat.fib (d + 6) by omega) w1
        refine ⟨p', J + J', w3, ?_⟩
        rw [← add_assoc, w4, w2, show d + 4 - 1 = d + 3 by omega]
        push_cast; ring
    obtain ⟨p, J, w1, w2⟩ := key _ le_rfl
    rw [show Nat.fib (d + 5) - 5 + Nat.fib (d + 4) = Nat.fib (d + 6) - 5 by omega] at w1 w2
    have e4 := fib_mul_phi (d + 4)
    have f5' : (Nat.fib (d + 4 + 1) : ℝ) = Nat.fib (d + 3) + Nat.fib (d + 4) := by
      exact_mod_cast (Nat.fib_add_two : Nat.fib (d + 3 + 2) = _)
    rw [f5', phi_eq] at e4
    have val : off m (Nat.fib (d + 6) - 5) p =
        -w ^ (2 * d + 8) + ((J + Nat.fib (d + 3) : ℤ) : ℝ) * (-w) ^ (d + 3) := by
      have x1 : w ^ (2 * d + 6) = (-w) ^ (d + 3) * (-w) ^ (d + 3) := by
        rw [← pow_add, show d + 3 + (d + 3) = 2 * d + 6 by ring, ev.neg_pow]
      have x2 : w ^ (2 * d + 8) = (-w) ^ (d + 3) * (-w) ^ (d + 3) * w ^ 2 := by
        rw [show 2 * d + 8 = 2 * d + 6 + 2 by ring, pow_add, x1]
      have x3 : (-w) ^ (d + 4) = (-w) ^ (d + 3) * (-w) := pow_succ _ _
      have q := w_sq
      rw [w2, x2, x1, x3]
      rw [x3] at e4
      push_cast
      linear_combination ((-w) ^ (d + 3)) * e4 + ((-w) ^ (d + 3) * (-w) ^ (d + 3)) * q
    have dd := win_diff (s := d + 3) w1 (win_target (s := d + 4) (2 * d + 8) (by omega))
    have J0 : J + Nat.fib (d + 3) = 0 := by
      rw [val, show ∀ x y : ℝ, -x + y - -x = y by intros; ring, abs_mul, abs_pow, abs_neg,
        abs_of_pos w_pos] at dd
      have : |((J + Nat.fib (d + 3) : ℤ) : ℝ)| < 1 := by
        by_contra hc
        push Not at hc
        nlinarith [wpow_pos (d + 3)]
      rw [abs_lt] at this
      exact int_zero this.1 this.2
    rw [J0] at val
    have e8 := fib_mul_phi (2 * d + 8)
    rw [ev'.neg_pow] at e8
    unfold off at val
    push_cast at val
    have lin : ((m (Nat.fib (d + 6) - 5) : ℝ) + 5 - Nat.fib (2 * d + 8)) * φ = p - Nat.fib (2 * d + 9) := by
      linarith
    show m (Nat.fib (d + 6) - 5) + 5 = Nat.fib (2 * d + 8)
    by_contra hne
    have hz : ((m (Nat.fib (d + 6) - 5) : ℤ) + 5 - Nat.fib (2 * d + 8)) ≠ 0 := by omega
    have irr := goldenRatio_irrational.intCast_mul hz
    refine irr ⟨((p - Nat.fib (2 * d + 9) : ℤ) : ℚ), ?_⟩
    push_cast
    linarith

/-- **A245977 (Mathar)**: for initial block `(s(2), s(3))` the limit-reverse is `A014675` with its first
two terms removed, i.e. `A245977(n) = A082389(n+2) = floor((n+4)φ) - floor((n+3)φ)`. -/
theorem limitReverse_two_three (h : IsIndexSeq fibWord 3 1 m) {L : ℕ → ℤ}
    (hL : IsLimitReverse fibWord 1 m L) (n : ℕ) : L n = fibWord (n + 2) := by
  have idx := index_at_fib h n
  have f1 : n + 5 ≤ Nat.fib (n + 5) := Nat.le_fib_self (by omega)
  have f2 : 2 * n + 6 ≤ Nat.fib (2 * n + 6) := Nat.le_fib_self (by omega)
  rw [hL (Nat.fib (n + 5) - 5) n (by omega)]
  set M := m (Nat.fib (n + 5) - 5) with hM
  have ev : Even (2 * n + 6) := ⟨n + 3, by ring⟩
  have e := fib_mul_phi (2 * n + 6)
  rw [ev.neg_pow] at e
  have refl : ∀ i, 0 < i → i ≤ 2 * n + 6 → A (Nat.fib (2 * n + 6) - i) = Nat.fib (2 * n + 7) - 1 - A i := by
    intro i hi1 hi2
    have lt : i < Nat.fib (2 * n + 6 + 2) := by
      have : Nat.fib (2 * n + 6) < Nat.fib (2 * n + 6 + 2) :=
        lt_of_lt_of_le (Nat.fib_lt_fib_succ (by omega)) Nat.fib_le_fib_succ
      omega
    have g := gap_even _ ev i (A i + 1) (by exact_mod_cast hi1) (by exact_mod_cast lt)
    have r1 := f_nonneg i
    have r2 := f_lt_one i
    have r3 : f i = (i : ℝ) * φ - A i := rfl
    have b := wpow_pos (2 * n + 6)
    have b' := wpow_pos (2 * n + 6 + 1)
    push_cast at g
    have r : ((Nat.fib (2 * n + 6) - i : ℕ) : ℝ) * φ =
        ((Nat.fib (2 * n + 7) - 1 - A i : ℤ) : ℝ) + (1 - f i - w ^ (2 * n + 6)) := by
      rw [Nat.cast_sub (by omega), r3]; push_cast; linear_combination e
    change ⌊_⌋ = _
    rw [Int.floor_eq_iff, r]
    rcases g with g | g <;> constructor <;> linarith
  rw [word_eq, word_eq]
  have q1 := refl (n + 3) (by omega) (by omega)
  have q2 := refl (n + 4) (by omega) (by omega)
  rw [show M - n + 2 = Nat.fib (2 * n + 6) - (n + 3) by omega,
    show M - n + 1 = Nat.fib (2 * n + 6) - (n + 4) by omega, q1, q2]
  ring

/-- **A245922**: `S*(0,0)`, initial block `(s(0))`. -/
theorem A245922_fibonacci {m : ℕ → ℕ} (h : IsIndexSeq fibWord 0 0 m) (n : ℕ) :
    ∃ r, m (n + 1) - m n = Nat.fib r := gaps_are_fibonacci le_rfl h n

/-- **A245979**: `S*(3,1)`, initial block `(s(2), s(3))`. -/
theorem A245979_fibonacci {m : ℕ → ℕ} (h : IsIndexSeq fibWord 3 1 m) (n : ℕ) :
    ∃ r, m (n + 1) - m n = Nat.fib r := gaps_are_fibonacci (by norm_num) h n

/-- **A245920**: first differences of `⌊φ n + c⌋` for some real `c`. -/
theorem A245920_sturmian {m : ℕ → ℕ} (h : IsIndexSeq fibWord 0 0 m) {L : ℕ → ℤ}
    (hL : IsLimitReverse fibWord 0 m L) :
    ∃ c : ℝ, ∀ n : ℕ, L n = ⌊φ * (n + 1) + c⌋ - ⌊φ * n + c⌋ := limitReverse_sturmian le_rfl h hL

end LimitReverseFibonacci

#print axioms LimitReverseFibonacci.existsUnique_indexSeq
#print axioms LimitReverseFibonacci.existsUnique_limitReverse
#print axioms LimitReverseFibonacci.gaps_are_fibonacci
#print axioms LimitReverseFibonacci.limitReverse_sturmian
#print axioms LimitReverseFibonacci.A245922_fibonacci
#print axioms LimitReverseFibonacci.A245979_fibonacci
#print axioms LimitReverseFibonacci.A245920_sturmian
#print axioms LimitReverseFibonacci.limitReverse_two_three
