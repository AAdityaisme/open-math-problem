-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
OEIS conjectures. New: A391137 and A374318. Formalized here but settled earlier by others:
A225294 (markprizmic1-source/oeis-conjecture-proofs, 2026-12-07) and A140488 (one-index shift of the
formula published in A140485, June 2026). Every definition is the one in the OEIS name line.
-/

namespace LightBundleB

/-! ## A391137 -/

/-- A391137: numbers `k` such that the divisors of `k^2 + 1` are all of the form `m^2 + 1`. -/
def IsA391137 (k : ℕ) : Prop := ∀ d, d ∣ k ^ 2 + 1 → ∃ m, d = m ^ 2 + 1

/-- A005574: numbers `k` such that `k^2 + 1` is prime. -/
def IsA005574 (k : ℕ) : Prop := (k ^ 2 + 1).Prime

lemma two_primes {a b m : ℕ} (hp : (a ^ 2 + 1).Prime) (hq : (b ^ 2 + 1).Prime)
    (hab : a < b) (h : (a ^ 2 + 1) * (b ^ 2 + 1) = m ^ 2 + 1) : a = 1 ∧ b = 2 := by
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h0
    · norm_num at hp
    · exact h0
  have ha2 : 0 < a ^ 2 := by positivity
  have hab2 : a ^ 2 < b ^ 2 := Nat.pow_lt_pow_left hab (by norm_num)
  have hmq : m < b ^ 2 + 1 := by
    by_contra hc
    have h1 := Nat.pow_le_pow_left (not_lt.1 hc) 2
    nlinarith
  have hbm : b < m := by
    refine lt_of_pow_lt_pow_left₀ 2 (by omega) ?_
    nlinarith
  have hdvd : b ^ 2 + 1 ∣ (m - b) * (m + b) := by
    refine ⟨a ^ 2, ?_⟩
    zify [hbm.le]
    zify at h
    linarith
  have hsum : m + b = b ^ 2 + 1 := by
    rcases hq.dvd_mul.1 hdvd with h1 | h1
    · have := Nat.le_of_dvd (by omega) h1
      omega
    · obtain ⟨c, hc⟩ := h1
      have hb2 : b ≤ b ^ 2 := by nlinarith
      have : c < 2 := by nlinarith
      interval_cases c <;> omega
  have hab1 : a + 1 = b := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have hm : m = c ^ 2 + c + 1 := by nlinarith
    subst hm
    have h2 : (a ^ 2 + 1) * ((c + 1) ^ 2 + 1) = (c ^ 2 + 1) * ((c + 1) ^ 2 + 1) := by
      rw [h]; ring
    have h3 := Nat.eq_of_mul_eq_mul_right (by positivity) h2
    have h4 : a ^ 2 = c ^ 2 := by omega
    rw [Nat.pow_left_injective (n := 2) (by norm_num) h4]
  subst hab1
  rcases Nat.even_or_odd a with he | ho
  · have : Even ((a + 1) ^ 2 + 1) := by
      have := he.add_one
      exact (this.pow).add_one
    have := (hq.even_iff).1 this
    nlinarith
  · have : Even (a ^ 2 + 1) := (ho.pow).add_one
    have := (hp.even_iff).1 this
    have : a = 1 := by nlinarith
    omega

/-- The conjecture in A391137: the sequence is the union of `{0, 3}` and A005574. -/
theorem A391137_conjecture : {k | IsA391137 k} = {0, 3} ∪ {k | IsA005574 k} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    by_cases hk0 : k = 0
    · exact Or.inl (Or.inl hk0)
    by_cases hpr : IsA005574 k
    · exact Or.inr hpr
    refine Or.inl (Or.inr ?_)
    have hN : k ^ 2 + 1 ≠ 1 := by simp [hk0]
    obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd hN
    obtain ⟨c, hc⟩ := hpN
    have hc1 : c ≠ 1 := by
      rintro rfl
      exact hpr (by unfold IsA005574; rw [hc, mul_one]; exact hp)
    obtain ⟨q, hq, e, rfl⟩ := Nat.exists_prime_and_dvd hc1
    have hpq : p * q ∣ k ^ 2 + 1 := ⟨e, by rw [hc]; ring⟩
    obtain ⟨m, hm⟩ := h _ hpq
    obtain ⟨a, rfl⟩ := h p ((Dvd.intro _ rfl).trans hpq)
    obtain ⟨b, rfl⟩ := h q ((Dvd.intro_left _ rfl).trans hpq)
    have key : ∀ x y n : ℕ, (x ^ 2 + 1).Prime → (y ^ 2 + 1).Prime →
        (x ^ 2 + 1) * (y ^ 2 + 1) = n ^ 2 + 1 → (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by
      intro x y n hx hy hxy
      rcases lt_trichotomy x y with hlt | rfl | hlt
      · exact Or.inl (two_primes hx hy hlt hxy)
      · exfalso
        have h1 := hx.two_le
        have h2 : n < x ^ 2 + 1 := by nlinarith
        nlinarith
      · have := two_primes hy hx hlt (by rw [mul_comm]; exact hxy)
        exact Or.inr ⟨this.2, this.1⟩
    have h10 : k ^ 2 + 1 = 10 * e := by
      rcases key a b m hp hq hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hc] <;> ring
    have he : e = 1 := by
      by_contra he1
      obtain ⟨r, hr, f, rfl⟩ := Nat.exists_prime_and_dvd he1
      obtain ⟨c, rfl⟩ := h r ⟨10 * f, by rw [h10]; ring⟩
      obtain ⟨m₁, h₁⟩ := h ((1 ^ 2 + 1) * (c ^ 2 + 1)) ⟨5 * f, by rw [h10]; ring⟩
      obtain ⟨m₂, h₂⟩ := h ((2 ^ 2 + 1) * (c ^ 2 + 1)) ⟨2 * f, by rw [h10]; ring⟩
      have k1 := key 1 c m₁ (by norm_num) hr h₁
      have k2 := key 2 c m₂ (by norm_num) hr h₂
      omega
    subst he
    have : k ^ 2 = 3 ^ 2 := by omega
    exact Nat.pow_left_injective (n := 2) (by norm_num) this
  · rintro ((rfl | rfl) | hpr) d hd
    · exact ⟨0, by simpa using hd⟩
    · have hd' : d ∈ Nat.divisors 10 := by simpa using hd
      have : Nat.divisors 10 = {1, 2, 5, 10} := by decide
      rw [this] at hd'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd'
      rcases hd' with rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
    · rcases (Nat.dvd_prime hpr).1 hd with rfl | rfl
      exacts [⟨0, rfl⟩, ⟨k, rfl⟩]

/-! ## A374318 -/

/-- `IsRow n b` says that `b` is the row `b_n` in the name of A374318: `b (n+1) = 0`, and for
`k = 1..n`, `b k = b (k+1) - k` if `b (k+1) ≥ k`, otherwise `b k = b (k+1) + k`. -/
def IsRow (n : ℕ) (b : ℕ → ℕ) : Prop :=
  b (n + 1) = 0 ∧ ∀ k, 1 ≤ k → k ≤ n → b k = if k ≤ b (k + 1) then b (k + 1) - k else b (k + 1) + k

/-- The process run downwards: `run n j` is `b_n (n + 1 - j)`. -/
def run (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if n - j ≤ run n j then run n j - (n - j) else run n j + (n - j)

/-- A374318: `a(n) = b_n(1)`. -/
def A374318 (n : ℕ) : ℕ := run n n

lemma isRow_run (n : ℕ) : IsRow n (fun k => run n (n + 1 - k)) := by
  refine ⟨by simp [run], fun k h1 hn => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
  have e1 : k + j + 1 - k = j + 1 := by omega
  have e2 : k + j + 1 - (k + 1) = j := by omega
  have e3 : k + j - j = k := by omega
  simp only [e1, e2, run, e3]

/-- `A374318 n` is `b 1` for every row `b` satisfying the recurrence in the OEIS name. -/
theorem A374318_spec {n : ℕ} {b : ℕ → ℕ} (hb : IsRow n b) : b 1 = A374318 n := by
  have key : ∀ j, j ≤ n → b (n + 1 - j) = run n j := by
    intro j
    induction j with
    | zero => intro _; simpa [run] using hb.1
    | succ j ih =>
      intro hj
      have h := hb.2 (n - j) (by omega) (by omega)
      have e : n - j + 1 = n + 1 - j := by omega
      rw [e, ih (by omega)] at h
      have e' : n + 1 - (j + 1) = n - j := by omega
      rw [e', h, run]
  simpa [A374318] using key n le_rfl

lemma run_bound (n j : ℕ) (hj : j < n) : run n j ≤ 2 * (n - j) + 1 := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    have := ih (by omega)
    rw [run]
    split_ifs <;> omega

lemma run_parity (n j : ℕ) (hj : j ≤ n) :
    (2 * run n j + (n - j) * (n - j + 1)) % 4 = (n * (n + 1)) % 4 := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    have h := ih (by omega)
    obtain ⟨t, rfl⟩ : ∃ t, n = j + 1 + t := ⟨n - (j + 1), by omega⟩
    have e1 : j + 1 + t - j = t + 1 := by omega
    have e2 : j + 1 + t - (j + 1) = t := by omega
    rw [e1] at h
    rw [run, e1, e2, ← h]
    have e3 : (t + 1) * (t + 1 + 1) = t * (t + 1) + 2 * (t + 1) := by ring
    rw [e3]
    split_ifs <;> omega

/-- First conjecture in A374318: the sequence only contains 0's, 1's and 2's. -/
theorem A374318_le_two (n : ℕ) : A374318 n = 0 ∨ A374318 n = 1 ∨ A374318 n = 2 := by
  unfold A374318
  cases n with
  | zero => simp [run]
  | succ n =>
    have h := run_bound (n + 1) n (by omega)
    have e : n + 1 - n = 1 := by omega
    rw [e] at h
    rw [run, e]
    split_ifs <;> omega

/-- A042963: numbers congruent to 1 or 2 mod 4. -/
def IsA042963 (n : ℕ) : Prop := n % 4 = 1 ∨ n % 4 = 2

/-- Second conjecture in A374318: `a(n) = 1` iff `n` belongs to A042963. -/
theorem A374318_eq_one_iff (n : ℕ) : A374318 n = 1 ↔ IsA042963 n := by
  have h2 := A374318_le_two n
  have hp := run_parity n n le_rfl
  unfold A374318 at *
  unfold IsA042963
  simp only [Nat.sub_self, zero_mul, add_zero] at hp
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> simp [Nat.mul_mod, Nat.add_mod, h] at hp ⊢ <;> omega

/-- Both conjectures for any rows `b n` satisfying the recurrence in the OEIS name. -/
theorem A374318_conjecture (b : ℕ → ℕ → ℕ) (hb : ∀ n, 0 < n → IsRow n (b n)) (n : ℕ) (hn : 0 < n) :
    (b n 1 = 0 ∨ b n 1 = 1 ∨ b n 1 = 2) ∧ (b n 1 = 1 ↔ IsA042963 n) := by
  rw [A374318_spec (hb n hn)]
  exact ⟨A374318_le_two n, A374318_eq_one_iff n⟩

/-! ## A140488 -/

/-- `d` is a positive number that does not divide `n`. -/
def NonDiv (n d : ℕ) : Prop := 0 < d ∧ ¬ d ∣ n

instance (n : ℕ) : DecidablePred (NonDiv n) := fun d => by unfold NonDiv; infer_instance

/-- The map `n ↦ n +` the second-smallest number that does not divide `n`. -/
noncomputable def step (n : ℕ) : ℕ := n + Nat.nth (NonDiv n) 1

/-- A140488 (offset 1): the trajectory of 5 under `step`; the value at `0` is unused. -/
noncomputable def A140488 (n : ℕ) : ℕ := step^[n - 1] 5

lemma step_eq {n d : ℕ} (h : NonDiv n d ∧ Nat.count (NonDiv n) d = 1) : step n = n + d := by
  unfold step
  rw [← h.2, Nat.nth_count h.1]

lemma nonDiv_congr {n r d : ℕ} (h : n % 420 = r % 420) (hd : d < 8) : NonDiv n d ↔ NonDiv r d := by
  unfold NonDiv
  interval_cases d <;> omega

/-- The second-smallest non-divisor of `r`, when it is at most 8. -/
def nd (r : ℕ) : ℕ := ((List.range 9).filter fun d => decide (NonDiv r d)).getD 1 0

/-- Residues mod 420 met by the trajectory of 5. -/
def orbit : List ℕ := [2, 5, 6, 8, 11, 13, 14, 16, 18, 21, 23, 25, 26, 28, 30, 33, 37, 40, 46, 50, 54, 59, 62, 66, 71, 74, 78, 83, 86, 90, 97, 100, 106, 110, 114, 119, 122, 126, 131, 134, 138, 143, 146, 150, 157, 160, 166, 170, 174, 179, 182, 186, 191, 194, 198, 203, 206, 210, 218, 222, 227, 230, 234, 239, 242, 246, 251, 254, 258, 263, 266, 270, 277, 280, 286, 290, 294, 299, 302, 306, 311, 314, 318, 323, 326, 330, 337, 340, 346, 350, 354, 359, 362, 366, 371, 374, 378, 383, 386, 390, 397, 400, 406, 410, 414, 419]

set_option maxRecDepth 100000 in
lemma orbit_closed : ∀ r ∈ orbit, (NonDiv r (nd r) ∧ Nat.count (NonDiv r) (nd r) = 1) ∧
    (nd r < 8 ∨ nd r = 8 ∧ r % 4 ≠ 0) ∧ (r + nd r) % 420 ∈ orbit := by
  decide +kernel

lemma step_orbit {n : ℕ} (h : n % 420 ∈ orbit) :
    step n = n + nd (n % 420) ∧ step n % 420 ∈ orbit := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := orbit_closed _ h
  have hm : n % 420 = n % 420 % 420 := by omega
  have hs : step n = n + nd (n % 420) := by
    refine step_eq ⟨?_, ?_⟩
    · rcases h3 with h3 | ⟨h3, h5⟩
      · exact (nonDiv_congr hm h3).2 h1
      · rw [h3]
        exact ⟨by norm_num, by omega⟩
    · rw [← h2, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      congr 1
      refine Finset.filter_congr fun x hx => nonDiv_congr hm ?_
      have := Finset.mem_range.1 hx
      omega
  refine ⟨hs, ?_⟩
  rw [hs, Nat.add_mod, ← Nat.add_mod_mod, Nat.add_mod] at *
  simpa [Nat.add_mod] using h4

lemma A140488_mem (n : ℕ) : A140488 (n + 1) % 420 ∈ orbit := by
  induction n with
  | zero => simp [A140488, orbit]
  | succ n ih =>
    have : A140488 (n + 1 + 1) = step (A140488 (n + 1)) := by
      simp [A140488, Function.iterate_succ_apply']
    rw [this]
    exact (step_orbit ih).2

lemma A140488_succ (n : ℕ) :
    A140488 (n + 1 + 1) = A140488 (n + 1) + nd (A140488 (n + 1) % 420) := by
  have : A140488 (n + 1 + 1) = step (A140488 (n + 1)) := by
    simp [A140488, Function.iterate_succ_apply']
  rw [this]
  exact (step_orbit (A140488_mem n)).1

lemma A140488_iterate (n : ℕ) : A140488 (n + 1) = (fun x => x + nd (x % 420))^[n] 5 := by
  induction n with
  | zero => simp [A140488]
  | succ n ih => rw [A140488_succ, ih, Function.iterate_succ_apply']

/-- The formula conjectured in A140488: `a(n+98) = a(n) + 420` for `n ≥ 9`. -/
theorem A140488_conjecture (n : ℕ) (hn : 9 ≤ n) : A140488 (n + 98) = A140488 n + 420 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show 9 + 98 = 106 + 1 from rfl, show 9 = 8 + 1 from rfl, A140488_iterate, A140488_iterate]
    decide +kernel
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : m + 1 + 1 + 98 = (m + 98) + 1 + 1 := by omega
    have e' : m + 98 + 1 = m + 1 + 98 := by omega
    rw [e, A140488_succ, e', ih, A140488_succ, Nat.add_mod_right]
    omega

/-! ## A225294 -/

open PowerSeries

section
variable {R : Type*} [CommRing R]

/-- The `n`-th summand `x^n / ∏_{k=1..n} (1 - k x A)`. Each factor has constant coefficient 1 and
`invOfUnit _ 1` is its inverse. -/
noncomputable def term (A : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  X ^ n * ∏ k ∈ Finset.Icc 1 n, invOfUnit (1 - (k : R⟦X⟧) * X * A) 1

/-- `A` satisfies `A = ∑_{n ≥ 0} x^n / ∏_{k=1..n} (1 - k x A)`. The sum is read coefficientwise:
the summands with `n > d` do not contribute to the coefficient of `x^d`. -/
def IsGF (A : R⟦X⟧) : Prop :=
  ∀ d, coeff d A = coeff d (∑ n ∈ Finset.range (d + 1), term A n)

lemma factor_mul (A : R⟦X⟧) (k : ℕ) :
    (1 - (k : R⟦X⟧) * X * A) * invOfUnit (1 - (k : R⟦X⟧) * X * A) 1 = 1 :=
  mul_invOfUnit _ _ (by simp)

lemma coeff_term_of_lt (A : R⟦X⟧) {d n : ℕ} (h : d < n) : coeff d (term A n) = 0 := by
  rw [term, coeff_X_pow_mul', ite_eq_right (by omega)]

lemma coeff_sum_term (A : R⟦X⟧) {d N : ℕ} (h : d < N) :
    coeff d (∑ n ∈ Finset.range N, term A n) = coeff d (∑ n ∈ Finset.range (d + 1), term A n) := by
  simp only [map_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => coeff_term_of_lt A ?_
  simpa using hn

lemma term_succ (A : R⟦X⟧) (n : ℕ) :
    term A (n + 1) = X * term A n * invOfUnit (1 - ((n + 1 : ℕ) : R⟦X⟧) * X * A) 1 := by
  rw [term, term, Finset.prod_Icc_succ_top (by omega)]
  ring

lemma factor_congr {A B : R⟦X⟧} {d : ℕ} (h : X ^ d ∣ A - B) (k : ℕ) :
    X ^ (d + 1) ∣ invOfUnit (1 - (k : R⟦X⟧) * X * A) 1 - invOfUnit (1 - (k : R⟦X⟧) * X * B) 1 := by
  obtain ⟨c, hc⟩ := h
  have hA := factor_mul A k
  have hB := factor_mul B k
  set a := invOfUnit (1 - (k : R⟦X⟧) * X * A) 1
  set b := invOfUnit (1 - (k : R⟦X⟧) * X * B) 1
  refine ⟨a * b * k * c, ?_⟩
  linear_combination b * hA - a * hB + a * b * k * X * hc

lemma term_congr {A B : R⟦X⟧} {d : ℕ} (h : X ^ d ∣ A - B) (n : ℕ) :
    X ^ (d + 1) ∣ term A n - term B n := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨e, he⟩ := factor_congr h (n + 1)
    rw [term_succ, term_succ]
    set a := invOfUnit (1 - ((n + 1 : ℕ) : R⟦X⟧) * X * A) 1
    set b := invOfUnit (1 - ((n + 1 : ℕ) : R⟦X⟧) * X * B) 1
    refine ⟨X * c * a + X * term B n * e, ?_⟩
    linear_combination X * a * hc + X * term B n * he

/-- The right-hand side of the functional equation. -/
noncomputable def rhs (A : R⟦X⟧) : R⟦X⟧ :=
  mk fun d => coeff d (∑ n ∈ Finset.range (d + 1), term A n)

lemma isGF_iff (A : R⟦X⟧) : IsGF A ↔ rhs A = A := by
  constructor
  · intro h
    ext d
    rw [rhs, coeff_mk, h d]
  · intro h d
    conv_lhs => rw [← h, rhs, coeff_mk]

lemma rhs_congr {A B : R⟦X⟧} {d : ℕ} (h : X ^ d ∣ A - B) : X ^ (d + 1) ∣ rhs A - rhs B := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, rhs, rhs, coeff_mk, coeff_mk, ← map_sub, ← Finset.sum_sub_distrib]
  exact X_pow_dvd_iff.1 (Finset.dvd_sum fun n _ => term_congr h n) m hm

lemma eq_of_forall_dvd {A B : R⟦X⟧} (h : ∀ d : ℕ, X ^ d ∣ A - B) : A = B := by
  ext d
  have := X_pow_dvd_iff.1 (h (d + 1)) d (by omega)
  rwa [map_sub, sub_eq_zero] at this

lemma isGF_unique {A B : R⟦X⟧} (hA : IsGF A) (hB : IsGF B) : A = B := by
  refine eq_of_forall_dvd fun d => ?_
  induction d with
  | zero => simp
  | succ d ih =>
    have := rhs_congr ih
    rwa [(isGF_iff A).1 hA, (isGF_iff B).1 hB] at this

/-- The functional equation in the name of A225294 has exactly one power series solution. -/
theorem A225294_existsUnique : ∃! A : R⟦X⟧, IsGF A := by
  let P : ℕ → R⟦X⟧ := fun i => rhs^[i] 0
  have hs : ∀ i, P (i + 1) = rhs (P i) := fun i => Function.iterate_succ_apply' _ _ _
  have h1 : ∀ i, X ^ i ∣ P (i + 1) - P i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [hs (i + 1), hs i]; exact rhs_congr (by rwa [← hs i])
  have h2 : ∀ i j, X ^ i ∣ P (i + j) - P i := by
    intro i j
    induction j with
    | zero => simp
    | succ j ih =>
      have := dvd_add ((pow_dvd_pow X (by omega : i ≤ i + j)).trans (h1 (i + j))) ih
      rwa [sub_add_sub_cancel] at this
  let A : R⟦X⟧ := mk fun d => coeff d (P (d + 1))
  have h3 : ∀ i, X ^ i ∣ A - P i := by
    intro i
    rw [X_pow_dvd_iff]
    intro m hm
    obtain ⟨j, rfl⟩ : ∃ j, i = m + 1 + j := ⟨i - (m + 1), by omega⟩
    have := X_pow_dvd_iff.1 (h2 (m + 1) j) m (by omega)
    rw [map_sub, sub_eq_zero] at this
    rw [map_sub, coeff_mk, this, sub_self]
  refine ⟨A, (isGF_iff A).2 (eq_of_forall_dvd fun d => ?_), fun B hB => isGF_unique hB ?_⟩
  · have h4 := (pow_dvd_pow X (by omega : d ≤ d + 1)).trans (rhs_congr (h3 d))
    rw [← hs] at h4
    have h5 := (pow_dvd_pow X (by omega : d ≤ d + 1)).trans (h3 (d + 1))
    have := dvd_sub h4 h5
    rwa [sub_sub_sub_cancel_right] at this
  · refine (isGF_iff A).2 (eq_of_forall_dvd fun d => ?_)
    have h4 := (pow_dvd_pow X (by omega : d ≤ d + 1)).trans (rhs_congr (h3 d))
    rw [← hs] at h4
    have h5 := (pow_dvd_pow X (by omega : d ≤ d + 1)).trans (h3 (d + 1))
    have := dvd_sub h4 h5
    rwa [sub_sub_sub_cancel_right] at this

lemma map_term {S : Type*} [CommRing S] (f : R →+* S) (A : R⟦X⟧) (n : ℕ) :
    PowerSeries.map f (term A n) = term (PowerSeries.map f A) n := by
  have h : ∀ k : ℕ, PowerSeries.map f (invOfUnit (1 - (k : R⟦X⟧) * X * A) 1) =
      invOfUnit (1 - (k : S⟦X⟧) * X * PowerSeries.map f A) 1 := by
    intro k
    have h1 := congrArg (PowerSeries.map f) (factor_mul A k)
    have h2 := factor_mul (PowerSeries.map f A) k
    simp only [map_mul, map_sub, map_one, map_natCast, PowerSeries.map_X] at h1
    set a := PowerSeries.map f (invOfUnit (1 - (k : R⟦X⟧) * X * A) 1)
    set b := invOfUnit (1 - (k : S⟦X⟧) * X * PowerSeries.map f A) 1
    linear_combination b * h1 - a * h2
  simp only [term, map_mul, map_pow, PowerSeries.map_X, map_prod, h]

lemma IsGF.map {S : Type*} [CommRing S] (f : R →+* S) {A : R⟦X⟧} (h : IsGF A) :
    IsGF (PowerSeries.map f A) := by
  intro d
  rw [coeff_map, h d, ← coeff_map, map_sum]
  simp only [map_term]

end

/-- When `2 = 0` the solution is `1 + x`. -/
lemma isGF_mod_two {R : Type*} [CommRing R] (h2 : (2 : R) = 0) {B : R⟦X⟧} (h : IsGF B) : B = 1 + X := by
  have two : (2 : R⟦X⟧) = 0 := by
    rw [← map_ofNat (C (R := R)) 2, h2, map_zero]
  have hV := factor_mul B 1
  rw [Nat.cast_one, one_mul] at hV
  set V := invOfUnit (1 - X * B) 1 with hVdef
  have hterm : ∀ j, term B (2 * j) = (X ^ 2 * V) ^ j ∧
      term B (2 * j + 1) = (X ^ 2 * V) ^ j * (X * V) := by
    have hodd : ∀ j : ℕ, ((2 * j + 1 : ℕ) : R⟦X⟧) = 1 := by
      intro j; push_cast; rw [two]; ring
    have heven : ∀ j : ℕ, ((2 * j + 1 + 1 : ℕ) : R⟦X⟧) = 0 := by
      intro j; push_cast; linear_combination ((j : R⟦X⟧) + 1) * two
    have hinv : invOfUnit (1 : R⟦X⟧) 1 = 1 := by
      have := mul_invOfUnit (1 : R⟦X⟧) 1 (by simp)
      rwa [one_mul] at this
    intro j
    induction j with
    | zero =>
      refine ⟨by simp [term], ?_⟩
      rw [term_succ, hodd, one_mul, ← hVdef]
      simp [term]
    | succ j ih =>
      have h0 : term B (2 * (j + 1)) = (X ^ 2 * V) ^ (j + 1) := by
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, term_succ, heven, ih.2]
        rw [zero_mul, zero_mul, sub_zero, hinv]
        ring
      refine ⟨h0, ?_⟩
      rw [term_succ, hodd, one_mul, ← hVdef, h0]
      ring
  have hsum : ∀ m, (∑ n ∈ Finset.range (2 * m), term B n) * (1 - X ^ 2 * V) =
      (1 + X * V) * (1 - (X ^ 2 * V) ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        (hterm m).1, (hterm m).2]
      linear_combination ih
  have heq : B * (1 - X ^ 2 * V) = 1 + X * V := by
    refine eq_of_forall_dvd fun d => ?_
    have h1 : X ^ d ∣ B - ∑ n ∈ Finset.range (2 * d), term B n := by
      rw [X_pow_dvd_iff]
      intro m hm
      rw [map_sub, h m, coeff_sum_term B (by omega : m < 2 * d), sub_self]
    obtain ⟨c, hc⟩ := h1
    refine ⟨c * (1 - X ^ 2 * V) - (1 + X * V) * (X * V) ^ d, ?_⟩
    have e : (X ^ 2 * V) ^ d = X ^ d * (X * V) ^ d := by rw [← mul_pow]; ring
    have := hsum d
    rw [e] at this
    linear_combination (1 - X ^ 2 * V) * hc + this
  have hfac : (B - (1 + X)) * (1 - X * B) = 0 := by
    linear_combination (1 - X * B) * heq + (B * X ^ 2 + X) * hV + B * X ^ 2 * two
  have := congrArg (· * V) hfac
  simp only [mul_assoc, hV, mul_one, zero_mul] at this
  exact sub_eq_zero.1 this

/-- The conjecture in A225294: all terms `a(n)` for `n > 1` are even. -/
theorem A225294_conjecture {A : ℤ⟦X⟧} (hA : IsGF A) (n : ℕ) (hn : 1 < n) : Even (coeff n A) := by
  have h := congrArg (coeff n) (isGF_mod_two (by decide) (hA.map (Int.castRingHom (ZMod 2))))
  rw [coeff_map, map_add, coeff_one, coeff_X, ite_eq_right (by omega), ite_eq_right (by omega),
    add_zero] at h
  exact (ZMod.intCast_eq_zero_iff_even).1 h

end LightBundleB

#print axioms LightBundleB.A391137_conjecture
#print axioms LightBundleB.A374318_conjecture
#print axioms LightBundleB.A225294_existsUnique
#print axioms LightBundleB.A225294_conjecture
#print axioms LightBundleB.A140488_conjecture
