-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
OEIS A140401 (Fred Lunnon, Jun 20 2008).
S is the set of sums of three distinct elements of A140398, or of A140399, or of A140400, the classes of
A140397(n) = floor(3 phi n) - 3 floor(phi n). "It appears that" the complement of S consists of
F_k, F_k + F_{k-3}, F_k + F_{k-2}, F_{2k} + F_{2k-5}, F_{2k+1} - F_{2k-4}, F_{2k+1} + F_{2k-3}
with all subscripts positive.
Proof: the norm form N^2 + N M - M^2 of Z[phi] decides representability, and multiplication by phi^4,
which is -1 modulo 3, reduces both directions to a finite fundamental domain.
-/
import Mathlib

namespace LunnonThreeSums

open Real

/-- A140397. -/
noncomputable def A140397 (n : ℕ) : ℤ := ⌊3 * goldenRatio * n⌋ - 3 * ⌊goldenRatio * n⌋

/-- A140398. -/
def A140398 : Set ℕ := {n | 1 ≤ n ∧ A140397 n = 0}

/-- A140399. -/
def A140399 : Set ℕ := {n | 1 ≤ n ∧ A140397 n = 1}

/-- A140400. -/
def A140400 : Set ℕ := {n | 1 ≤ n ∧ A140397 n = 2}

/-- Sums of three distinct elements of `X`. -/
def threeSums (X : Set ℕ) : Set ℕ :=
  {N | ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ N = a + b + c}

/-- The set `S` in the name of A140401. -/
def S : Set ℕ := threeSums A140398 ∪ threeSums A140399 ∪ threeSums A140400

/-- A140401: the positive integers outside `S`. -/
def A140401 : Set ℕ := {N | 1 ≤ N ∧ N ∉ S}

/-- Lunnon's conjectured description; every subscript is required to be positive. -/
def lunnonList : Set ℕ :=
  {N | ∃ k, 1 ≤ k ∧ N = Nat.fib k} ∪
  {N | ∃ k, 1 ≤ k - 3 ∧ N = Nat.fib k + Nat.fib (k - 3)} ∪
  {N | ∃ k, 1 ≤ k - 2 ∧ N = Nat.fib k + Nat.fib (k - 2)} ∪
  {N | ∃ k, 1 ≤ 2 * k - 5 ∧ N = Nat.fib (2 * k) + Nat.fib (2 * k - 5)} ∪
  {N | ∃ k, 1 ≤ 2 * k - 4 ∧ N = Nat.fib (2 * k + 1) - Nat.fib (2 * k - 4)} ∪
  {N | ∃ k, 1 ≤ 2 * k - 3 ∧ N = Nat.fib (2 * k + 1) + Nat.fib (2 * k - 3)}

/-! ### Two cones in the lattice -/

def Low (a q : ℤ) : Prop := 0 < a ∧ 0 < 9 * a ^ 2 + 3 * a * q - q ^ 2

def High (a q : ℤ) : Prop := 0 < q ∧ 9 * a ^ 2 + 3 * a * q - q ^ 2 < 0

def Rep (P : ℤ → ℤ → Prop) (N M : ℤ) : Prop :=
  ∃ a b c q r t : ℤ, P a q ∧ P b r ∧ P c t ∧ ¬(a = b ∧ q = r) ∧ ¬(a = c ∧ q = t) ∧
    ¬(b = c ∧ r = t) ∧ (3 : ℤ) ∣ q - r ∧ (3 : ℤ) ∣ q - t ∧ a + b + c = N ∧ q + r + t = 3 * M

lemma low_up {a q : ℤ} (h : Low a q) : Low (2 * a + q) (9 * a + 5 * q) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, by nlinarith⟩
  by_contra h3
  push Not at h3
  nlinarith [mul_nonneg h1.le (sub_nonneg.2 h3), mul_pos h1 h1, sq_nonneg (q + 2 * a)]

lemma low_down {a q : ℤ} (h : Low a q) : Low (5 * a - q) (-9 * a + 2 * q) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, by nlinarith⟩
  by_contra h3
  push Not at h3
  nlinarith [mul_nonneg h1.le (sub_nonneg.2 h3), mul_pos h1 h1, sq_nonneg (q - 5 * a)]

lemma high_up {a q : ℤ} (h : High a q) : High (2 * a + q) (9 * a + 5 * q) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, by nlinarith⟩
  by_contra h3
  push Not at h3
  nlinarith [mul_nonneg h1.le (sub_nonneg.2 h3), mul_pos h1 h1, sq_nonneg (9 * a + 5 * q)]

lemma high_down {a q : ℤ} (h : High a q) : High (5 * a - q) (-9 * a + 2 * q) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, by nlinarith⟩
  by_contra h3
  push Not at h3
  nlinarith [mul_nonneg h1.le (sub_nonneg.2 h3), mul_pos h1 h1, sq_nonneg (9 * a - 2 * q)]

lemma rep_down {P : ℤ → ℤ → Prop} (hP : ∀ {a q}, P a q → P (5 * a - q) (-9 * a + 2 * q))
    {N M : ℤ} (h : Rep P N M) : Rep P (5 * N - 3 * M) (-3 * N + 2 * M) := by
  obtain ⟨a, b, c, q, r, t, ha, hb, hc, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨_, _, _, _, _, _, hP ha, hP hb, hP hc, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

lemma rep_up {P : ℤ → ℤ → Prop} (hP : ∀ {a q}, P a q → P (2 * a + q) (9 * a + 5 * q))
    {N M : ℤ} (h : Rep P (5 * N - 3 * M) (-3 * N + 2 * M)) : Rep P N M := by
  obtain ⟨a, b, c, q, r, t, ha, hb, hc, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨_, _, _, _, _, _, hP ha, hP hb, hP hc, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

/-! ### The fundamental domain -/

def ELow (n : ℤ) : Prop := n = 1 ∨ n = 4 ∨ n = 5 ∨ n = 9 ∨ n = 11

def EHigh (n : ℤ) : Prop := n = 1 ∨ n = 4 ∨ n = 5

instance : DecidablePred ELow := fun _ => by unfold ELow; infer_instance
instance : DecidablePred EHigh := fun _ => by unfold EHigh; infer_instance
instance (a q : ℤ) : Decidable (Low a q) := by unfold Low; infer_instance
instance (a q : ℤ) : Decidable (High a q) := by unfold High; infer_instance

lemma low_bounds {a q : ℤ} (h : Low a q) : -2 * a < q ∧ q < 5 * a := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> by_contra h3 <;> push Not at h3 <;> nlinarith [mul_pos h1 h1]

lemma high_bounds {a q : ℤ} (h : High a q) : -5 * q < 9 * a ∧ 4 * a < q := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> by_contra h3 <;> push Not at h3 <;> nlinarith [mul_pos h1 h1]

lemma low_base_not {N M : ℤ} (h1 : 0 < N) (h2 : -N < 3 * M) (h3 : 3 * M ≤ 4 * N)
    (hE : ELow (N ^ 2 + N * M - M ^ 2)) : ¬ Rep Low N M := by
  have hN : N ≤ 4 := by
    by_contra h
    push Not at h
    have : 5 * N ^ 2 ≤ 9 * (N ^ 2 + N * M - M ^ 2) := by nlinarith
    rcases hE with h | h | h | h | h <;> nlinarith
  rintro ⟨a, b, c, q, r, t, ha, hb, hc, e1, e2, e3, e4, e5, e6, e7⟩
  have ba := low_bounds ha
  have bb := low_bounds hb
  have bc := low_bounds hc
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc
  obtain rfl : c = N - a - b := by omega
  obtain rfl : t = 3 * M - q - r := by omega
  have ha3 : a ≤ 2 := by omega
  have hb3 : b ≤ 2 := by omega
  have hM1 : -2 < M := by omega
  have hM2 : M ≤ 5 := by omega
  interval_cases N <;> interval_cases a <;> interval_cases b <;> first
    | omega
    | (interval_cases M <;> first
        | omega
        | (exfalso; revert hE; decide))

lemma high_base_not {N M : ℤ} (h1 : 0 < M) (h2 : -4 * M < 3 * N) (h3 : 3 * N ≤ M)
    (hE : EHigh (M ^ 2 - M * N - N ^ 2)) : ¬ Rep High N M := by
  have hM : M ≤ 3 := by
    by_contra h
    push Not at h
    have : 5 * M ^ 2 ≤ 9 * (M ^ 2 - M * N - N ^ 2) := by nlinarith
    rcases hE with h | h | h <;> nlinarith
  rintro ⟨a, b, c, q, r, t, ha, hb, hc, e1, e2, e3, e4, e5, e6, e7⟩
  have ba := high_bounds ha
  have bb := high_bounds hb
  have bc := high_bounds hc
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc
  obtain rfl : c = N - a - b := by omega
  obtain rfl : t = 3 * M - q - r := by omega
  have hq : q ≤ 7 := by omega
  have hr : r ≤ 7 := by omega
  have hN1 : -4 < N := by omega
  have hN2 : N ≤ 1 := by omega
  interval_cases M <;> interval_cases q <;> interval_cases r <;> first
    | omega
    | (interval_cases N <;> first
        | (exfalso; revert hE; decide)
        | omega)

/-- Bounded search for a representation, used only on the finite part of the domain. -/
def search (P : ℤ → ℤ → Bool) (N M : ℤ) : Bool :=
  let I : List ℤ := (List.range 9).map (fun i => (i : ℤ) - 4)
  let J : List ℤ := (List.range 24).map (fun i => (i : ℤ) - 6)
  I.any fun a => J.any fun q => P a q && I.any fun b => J.any fun r =>
    P b r && decide ((q - r) % 3 = 0) && P (N - a - b) (3 * M - q - r) &&
    decide ((q - (3 * M - q - r)) % 3 = 0) && decide (¬(a = b ∧ q = r)) &&
    decide (¬(a = N - a - b ∧ q = 3 * M - q - r)) && decide (¬(b = N - a - b ∧ r = 3 * M - q - r))

lemma search_sound {P : ℤ → ℤ → Prop} [∀ a q, Decidable (P a q)] {N M : ℤ}
    (h : search (fun a q => decide (P a q)) N M = true) : Rep P N M := by
  simp only [search, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨a, -, q, -, ha, b, -, r, -, ⟨⟨⟨⟨⟨hb, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨a, b, _, q, r, _, ha, hb, h2, h4, h5, h6, Int.dvd_of_emod_eq_zero h1,
    Int.dvd_of_emod_eq_zero h3, by ring, by ring⟩

lemma low_base_rep {N M : ℤ} (h1 : 0 < N) (h2 : -N < 3 * M) (h3 : 3 * M ≤ 4 * N)
    (hE : ¬ ELow (N ^ 2 + N * M - M ^ 2)) : Rep Low N M := by
  by_cases hN : 8 ≤ N
  · refine ⟨1, 1, N - 2, 0, 3, 3 * M - 3, by decide, by decide, ⟨by omega, ?_⟩, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega⟩
    nlinarith [mul_nonneg (by omega : 0 ≤ 4 * N - 3 * M) (by omega : 0 ≤ 3 * M + N)]
  · push Not at hN
    have hM1 : -3 < M := by omega
    have hM2 : M ≤ 9 := by omega
    interval_cases N <;> interval_cases M <;> first
      | omega
      | (exfalso; revert hE; decide)
      | exact search_sound (by decide +kernel)

lemma high_base_rep {N M : ℤ} (h1 : 0 < M) (h2 : -4 * M < 3 * N) (h3 : 3 * N ≤ M)
    (hE : ¬ EHigh (M ^ 2 - M * N - N ^ 2)) : Rep High N M := by
  by_cases hM : 8 ≤ M
  · refine ⟨0, -1, N + 1, 3, 3, 3 * M - 6, by decide, by decide, ⟨by omega, ?_⟩, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega⟩
    nlinarith [mul_nonneg (by omega : 0 ≤ 4 * M + 3 * N) (by omega : 0 ≤ M - 3 * N)]
  · push Not at hM
    have hN1 : -10 < N := by omega
    have hN2 : N ≤ 2 := by omega
    interval_cases M <;> interval_cases N <;> first
      | omega
      | (exfalso; revert hE; decide)
      | exact search_sound (by decide +kernel)

theorem low_iff (n : ℕ) : ∀ N M : ℤ, N ≤ n → 0 < N → -N < 3 * M → 0 < N ^ 2 + N * M - M ^ 2 →
    (Rep Low N M ↔ ¬ ELow (N ^ 2 + N * M - M ^ 2)) := by
  induction n with
  | zero => intro N M h h'; push_cast at h; omega
  | succ n ih =>
    intro N M hn h1 h2 hQ
    by_cases h3 : 3 * M ≤ 4 * N
    · exact ⟨fun h hE => low_base_not h1 h2 h3 hE h, low_base_rep h1 h2 h3⟩
    · push Not at h3
      have hpos : 0 < 5 * N - 3 * M := by nlinarith
      have e : (5 * N - 3 * M) ^ 2 + (5 * N - 3 * M) * (-3 * N + 2 * M) - (-3 * N + 2 * M) ^ 2
          = N ^ 2 + N * M - M ^ 2 := by ring
      have := ih (5 * N - 3 * M) (-3 * N + 2 * M) (by push_cast at hn; omega) hpos (by omega)
        (by rw [e]; exact hQ)
      rw [e] at this
      exact ⟨fun h => this.1 (rep_down low_down h), fun h => rep_up low_up (this.2 h)⟩

theorem high_iff (n : ℕ) : ∀ N M : ℤ, M ≤ n → 0 < M → -4 * M < 3 * N → 0 < M ^ 2 - M * N - N ^ 2 →
    (Rep High N M ↔ ¬ EHigh (M ^ 2 - M * N - N ^ 2)) := by
  induction n with
  | zero => intro N M h h'; push_cast at h; omega
  | succ n ih =>
    intro N M hn h1 h2 hQ
    by_cases h3 : 3 * N ≤ M
    · exact ⟨fun h hE => high_base_not h1 h2 h3 hE h, high_base_rep h1 h2 h3⟩
    · push Not at h3
      have hpos : 0 < -3 * N + 2 * M := by nlinarith
      have e : (-3 * N + 2 * M) ^ 2 - (-3 * N + 2 * M) * (5 * N - 3 * M) - (5 * N - 3 * M) ^ 2
          = M ^ 2 - M * N - N ^ 2 := by ring
      have := ih (5 * N - 3 * M) (-3 * N + 2 * M) (by push_cast at hn; omega) hpos (by omega)
        (by rw [e]; exact hQ)
      rw [e] at this
      exact ⟨fun h => this.1 (rep_down high_down h), fun h => rep_up high_up (this.2 h)⟩

/-! ### The exceptional norms give exactly the list -/

/-- `(N, M)` is `(p, q)` times a power of `phi ^ 4`. -/
def Orbit (p q N M : ℤ) : Prop :=
  (N = p ∧ M = q) ∨ ∃ j : ℕ, N = Nat.fib (4 * j + 3) * p + Nat.fib (4 * j + 4) * q ∧
    M = Nat.fib (4 * j + 4) * p + Nat.fib (4 * j + 5) * q

lemma orbit_up {p q N M : ℤ} (h : Orbit p q (5 * N - 3 * M) (-3 * N + 2 * M)) : Orbit p q N M := by
  right
  rcases h with ⟨h1, h2⟩ | ⟨j, h1, h2⟩
  · refine ⟨0, ?_, ?_⟩ <;> norm_num [Nat.fib_add_two] <;> omega
  · have e3 : Nat.fib (4 * j + 5) = Nat.fib (4 * j + 3) + Nat.fib (4 * j + 4) := Nat.fib_add_two
    have e4 : Nat.fib (4 * j + 6) = Nat.fib (4 * j + 4) + Nat.fib (4 * j + 5) := Nat.fib_add_two
    have e5 : Nat.fib (4 * j + 7) = Nat.fib (4 * j + 5) + Nat.fib (4 * j + 6) := Nat.fib_add_two
    have e6 : Nat.fib (4 * j + 8) = Nat.fib (4 * j + 6) + Nat.fib (4 * j + 7) := Nat.fib_add_two
    have e7 : Nat.fib (4 * j + 9) = Nat.fib (4 * j + 7) + Nat.fib (4 * j + 8) := Nat.fib_add_two
    refine ⟨j + 1, ?_, ?_⟩
    · rw [show 4 * (j + 1) + 3 = 4 * j + 7 by ring, show 4 * (j + 1) + 4 = 4 * j + 8 by ring,
        e6, e5, e4, e3]
      rw [e3] at h2
      push_cast at h1 h2 ⊢
      linear_combination 2 * h1 + 3 * h2
    · rw [show 4 * (j + 1) + 4 = 4 * j + 8 by ring, show 4 * (j + 1) + 5 = 4 * j + 9 by ring,
        e7, e6, e5, e4, e3]
      rw [e3] at h2
      push_cast at h1 h2 ⊢
      linear_combination 3 * h1 + 5 * h2

def lowBases : List (ℤ × ℤ) :=
  [(1, 0), (1, 1), (2, 0), (2, 2), (2, 1), (3, 4), (3, 0), (3, 3), (3, 1), (3, 2), (4, -1), (4, 5)]

def highBases : List (ℤ × ℤ) := [(-1, 1), (0, 1), (-2, 2), (0, 2), (-1, 2), (1, 3)]

lemma low_orbit (n : ℕ) : ∀ N M : ℤ, N ≤ n → 0 < N → -N < 3 * M → ELow (N ^ 2 + N * M - M ^ 2) →
    ∃ b ∈ lowBases, Orbit b.1 b.2 N M := by
  induction n with
  | zero => intro N M h h'; push_cast at h; omega
  | succ n ih =>
    intro N M hn h1 h2 hE
    have hQ : 0 < N ^ 2 + N * M - M ^ 2 := by rcases hE with h | h | h | h | h <;> omega
    by_cases h3 : 3 * M ≤ 4 * N
    · have hN : N ≤ 4 := by
        by_contra h
        push Not at h
        have : 5 * N ^ 2 ≤ 9 * (N ^ 2 + N * M - M ^ 2) := by nlinarith
        rcases hE with h | h | h | h | h <;> nlinarith
      have : (N, M) ∈ lowBases := by
        have hM1 : -2 < M := by omega
        have hM2 : M ≤ 5 := by omega
        interval_cases N <;> interval_cases M <;> first
          | omega
          | decide
          | (exfalso; revert hE; decide)
      exact ⟨(N, M), this, Or.inl ⟨rfl, rfl⟩⟩
    · push Not at h3
      have hpos : 0 < 5 * N - 3 * M := by nlinarith
      have e : (5 * N - 3 * M) ^ 2 + (5 * N - 3 * M) * (-3 * N + 2 * M) - (-3 * N + 2 * M) ^ 2
          = N ^ 2 + N * M - M ^ 2 := by ring
      obtain ⟨b, hb, ho⟩ := ih (5 * N - 3 * M) (-3 * N + 2 * M) (by push_cast at hn; omega) hpos
        (by omega) (by rw [e]; exact hE)
      exact ⟨b, hb, orbit_up ho⟩

lemma high_orbit (n : ℕ) : ∀ N M : ℤ, M ≤ n → 0 < M → -4 * M < 3 * N →
    EHigh (M ^ 2 - M * N - N ^ 2) → ∃ b ∈ highBases, Orbit b.1 b.2 N M := by
  induction n with
  | zero => intro N M h h'; push_cast at h; omega
  | succ n ih =>
    intro N M hn h1 h2 hE
    have hQ : 0 < M ^ 2 - M * N - N ^ 2 := by rcases hE with h | h | h <;> omega
    by_cases h3 : 3 * N ≤ M
    · have hM : M ≤ 3 := by
        by_contra h
        push Not at h
        have : 5 * M ^ 2 ≤ 9 * (M ^ 2 - M * N - N ^ 2) := by nlinarith
        rcases hE with h | h | h <;> nlinarith
      have : (N, M) ∈ highBases := by
        have hN1 : -4 < N := by omega
        have hN2 : N ≤ 1 := by omega
        interval_cases M <;> interval_cases N <;> first
          | omega
          | decide
          | (exfalso; revert hE; decide)
      exact ⟨(N, M), this, Or.inl ⟨rfl, rfl⟩⟩
    · push Not at h3
      have hpos : 0 < -3 * N + 2 * M := by nlinarith
      have e : (-3 * N + 2 * M) ^ 2 - (-3 * N + 2 * M) * (5 * N - 3 * M) - (5 * N - 3 * M) ^ 2
          = M ^ 2 - M * N - N ^ 2 := by ring
      obtain ⟨b, hb, ho⟩ := ih (5 * N - 3 * M) (-3 * N + 2 * M) (by push_cast at hn; omega) hpos
        (by omega) (by rw [e]; exact hE)
      exact ⟨b, hb, orbit_up ho⟩

lemma listed_iff {N : ℕ} : N ∈ lunnonList ↔
    (∃ k, 1 ≤ k ∧ N = Nat.fib k) ∨ (∃ k, 1 ≤ k ∧ N = Nat.fib (k + 3) + Nat.fib k) ∨
    (∃ k, 1 ≤ k ∧ N = Nat.fib (k + 2) + Nat.fib k) ∨
    (∃ k, N = Nat.fib (2 * k + 6) + Nat.fib (2 * k + 1)) ∨
    (∃ k, N = Nat.fib (2 * k + 7) - Nat.fib (2 * k + 2)) ∨
    (∃ k, N = Nat.fib (2 * k + 5) + Nat.fib (2 * k + 1)) := by
  simp only [lunnonList, Set.mem_union, Set.mem_ofPred_eq, or_assoc]
  refine or_congr Iff.rfl (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))))
  · exact ⟨fun ⟨k, h, e⟩ => ⟨k - 3, h, by rw [e, show k - 3 + 3 = k by omega]⟩,
      fun ⟨k, h, e⟩ => ⟨k + 3, by omega, by rw [e, show k + 3 - 3 = k by omega]⟩⟩
  · exact ⟨fun ⟨k, h, e⟩ => ⟨k - 2, h, by rw [e, show k - 2 + 2 = k by omega]⟩,
      fun ⟨k, h, e⟩ => ⟨k + 2, by omega, by rw [e, show k + 2 - 2 = k by omega]⟩⟩
  · exact ⟨fun ⟨k, h, e⟩ => ⟨k - 3, by rw [e, show 2 * (k - 3) + 6 = 2 * k by omega,
        show 2 * (k - 3) + 1 = 2 * k - 5 by omega]⟩,
      fun ⟨k, e⟩ => ⟨k + 3, by omega, by rw [e, show 2 * (k + 3) = 2 * k + 6 by omega,
        show 2 * k + 6 - 5 = 2 * k + 1 by omega]⟩⟩
  · exact ⟨fun ⟨k, h, e⟩ => ⟨k - 3, by rw [e, show 2 * (k - 3) + 7 = 2 * k + 1 by omega,
        show 2 * (k - 3) + 2 = 2 * k - 4 by omega]⟩,
      fun ⟨k, e⟩ => ⟨k + 3, by omega, by rw [e, show 2 * (k + 3) + 1 = 2 * k + 7 by omega,
        show 2 * (k + 3) - 4 = 2 * k + 2 by omega]⟩⟩
  · exact ⟨fun ⟨k, h, e⟩ => ⟨k - 2, by rw [e, show 2 * (k - 2) + 5 = 2 * k + 1 by omega,
        show 2 * (k - 2) + 1 = 2 * k - 3 by omega]⟩,
      fun ⟨k, e⟩ => ⟨k + 2, by omega, by rw [e, show 2 * (k + 2) + 1 = 2 * k + 5 by omega,
        show 2 * (k + 2) - 3 = 2 * k + 1 by omega]⟩⟩

lemma fibs (m : ℕ) : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) ∧
    Nat.fib (m + 3) = Nat.fib m + 2 * Nat.fib (m + 1) ∧
    Nat.fib (m + 4) = 2 * Nat.fib m + 3 * Nat.fib (m + 1) ∧
    Nat.fib (m + 5) = 3 * Nat.fib m + 5 * Nat.fib (m + 1) ∧
    Nat.fib (m + 6) = 5 * Nat.fib m + 8 * Nat.fib (m + 1) ∧
    Nat.fib (m + 7) = 8 * Nat.fib m + 13 * Nat.fib (m + 1) ∧
    Nat.fib (m + 8) = 13 * Nat.fib m + 21 * Nat.fib (m + 1) := by
  have h2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  have h3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
  have h4 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
  have h5 : Nat.fib (m + 5) = Nat.fib (m + 3) + Nat.fib (m + 4) := Nat.fib_add_two
  have h6 : Nat.fib (m + 6) = Nat.fib (m + 4) + Nat.fib (m + 5) := Nat.fib_add_two
  have h7 : Nat.fib (m + 7) = Nat.fib (m + 5) + Nat.fib (m + 6) := Nat.fib_add_two
  have h8 : Nat.fib (m + 8) = Nat.fib (m + 6) + Nat.fib (m + 7) := Nat.fib_add_two
  omega

lemma small_listed {N : ℕ} (h : 1 ≤ N) (h' : N ≤ 13) : N ∈ lunnonList := by
  rw [listed_iff]
  interval_cases N
  · exact Or.inl ⟨1, by decide, by decide⟩
  · exact Or.inl ⟨3, by decide, by decide⟩
  · exact Or.inl ⟨4, by decide, by decide⟩
  · exact Or.inr (Or.inr (Or.inl ⟨2, by decide, by decide⟩))
  · exact Or.inl ⟨5, by decide, by decide⟩
  · exact Or.inr (Or.inl ⟨2, by decide, by decide⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨3, by decide, by decide⟩))
  · exact Or.inl ⟨6, by decide, by decide⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by decide⟩)))
  · exact Or.inr (Or.inl ⟨3, by decide, by decide⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨4, by decide, by decide⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by decide⟩))))
  · exact Or.inl ⟨7, by decide, by decide⟩

lemma listed_of_low {N : ℕ} {M : ℤ} (h1 : 0 < N) (h2 : 0 ≤ M)
    (hE : ELow ((N : ℤ) ^ 2 + N * M - M ^ 2)) : N ∈ lunnonList := by
  obtain ⟨b, hb, ho⟩ := low_orbit N N M le_rfl (by omega) (by omega) hE
  by_cases hs : N ≤ 13
  · exact small_listed h1 hs
  rw [listed_iff]
  rcases ho with ⟨h, -⟩ | ⟨j, h, -⟩
  · simp only [lowBases, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only at h; omega
  · obtain ⟨f2, f3, f4, f5, f6, f7, f8⟩ := fibs (4 * j)
    simp only [lowBases, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only at h
    · exact Or.inl ⟨4 * j + 3, by omega, by omega⟩
    · exact Or.inl ⟨4 * j + 5, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨4 * j + 1, by omega, by
        rw [show 4 * j + 1 + 3 = 4 * j + 4 by ring]; omega⟩)
    · exact Or.inr (Or.inl ⟨4 * j + 3, by omega, by
        rw [show 4 * j + 3 + 3 = 4 * j + 6 by ring]; omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨4 * j + 3, by omega, by
        rw [show 4 * j + 3 + 2 = 4 * j + 5 by ring]; omega⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨4 * j + 5, by omega, by
        rw [show 4 * j + 5 + 2 = 4 * j + 7 by ring]; omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨2 * j, by
        rw [show 2 * (2 * j) + 5 = 4 * j + 5 by ring, show 2 * (2 * j) + 1 = 4 * j + 1 by ring]
        omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨2 * j + 1, by
        rw [show 2 * (2 * j + 1) + 5 = 4 * j + 7 by ring,
          show 2 * (2 * j + 1) + 1 = 4 * j + 3 by ring]
        omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2 * j, by
        rw [show 2 * (2 * j) + 6 = 4 * j + 6 by ring, show 2 * (2 * j) + 1 = 4 * j + 1 by ring]
        omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2 * j, by
        rw [show 2 * (2 * j) + 7 = 4 * j + 7 by ring, show 2 * (2 * j) + 2 = 4 * j + 2 by ring]
        omega⟩))))
    · obtain _ | j := j
      · norm_num [Nat.fib_add_two] at h; omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2 * j + 1, by
          rw [show 2 * (2 * j + 1) + 7 = 4 * (j + 1) + 5 by ring,
            show 2 * (2 * j + 1) + 2 = 4 * (j + 1) by ring]
          omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2 * j + 1, by
        rw [show 2 * (2 * j + 1) + 6 = 4 * j + 8 by ring,
          show 2 * (2 * j + 1) + 1 = 4 * j + 3 by ring]
        omega⟩)))

lemma listed_of_high {N : ℕ} {M : ℤ} (h1 : 0 < N) (h2 : 0 < M)
    (hE : EHigh (M ^ 2 - M * N - (N : ℤ) ^ 2)) : N ∈ lunnonList := by
  obtain ⟨b, hb, ho⟩ := high_orbit M.toNat N M (by omega) h2 (by omega) hE
  by_cases hs : N ≤ 13
  · exact small_listed h1 hs
  rw [listed_iff]
  rcases ho with ⟨h, -⟩ | ⟨j, h, -⟩
  · simp only [highBases, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> · simp only at h; omega
  · obtain ⟨f2, f3, f4, f5, f6, f7, f8⟩ := fibs (4 * j)
    simp only [highBases, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at h
    · exact Or.inl ⟨4 * j + 2, by omega, by omega⟩
    · exact Or.inl ⟨4 * j + 4, by omega, by omega⟩
    · obtain _ | j := j
      · norm_num [Nat.fib_add_two] at h; omega
      · exact Or.inr (Or.inl ⟨4 * (j + 1), by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨4 * j + 2, by omega, by
        rw [show 4 * j + 2 + 3 = 4 * j + 5 by ring]; omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨4 * j + 2, by omega, by
        rw [show 4 * j + 2 + 2 = 4 * j + 4 by ring]; omega⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨4 * j + 4, by omega, by
        rw [show 4 * j + 4 + 2 = 4 * j + 6 by ring]; omega⟩))

lemma cassini (m : ℕ) : (Nat.fib m : ℤ) ^ 2 + Nat.fib m * Nat.fib (m + 1) - (Nat.fib (m + 1) : ℤ) ^ 2
    = -(-1) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show m + 1 + 1 = m + 2 by ring, Nat.fib_add_two]
    push_cast
    rw [pow_succ]
    linear_combination -ih

/-- Every listed number has an exceptional norm with a nonnegative second coordinate. -/
lemma norm_of_listed {N : ℕ} (h : N ∈ lunnonList) : ∃ M : ℤ, 0 ≤ M ∧
    (ELow ((N : ℤ) ^ 2 + N * M - M ^ 2) ∨ EHigh (M ^ 2 - M * N - (N : ℤ) ^ 2)) := by
  rw [listed_iff] at h
  unfold ELow EHigh
  rcases h with ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩
  · refine ⟨Nat.fib (k + 1), by positivity, ?_⟩
    have c := cassini k
    rw [h]
    rcases neg_one_pow_eq_or ℤ k with e | e <;> rw [e] at c
    · right; left; linarith
    · left; left; linarith
  · obtain ⟨f2, f3, f4, f5, f6, f7, f8⟩ := fibs k
    have c := cassini k
    refine ⟨2 * (Nat.fib k + 2 * Nat.fib (k + 1)), by positivity, ?_⟩
    have hN : (N : ℤ) = 2 * (Nat.fib k + Nat.fib (k + 1)) := by rw [h, f3]; push_cast; ring
    rw [hN]
    rcases neg_one_pow_eq_or ℤ k with e | e <;> rw [e] at c
    · right; right; left; linear_combination (-4) * c
    · left; right; left; linear_combination 4 * c
  · obtain ⟨f2, f3, f4, f5, f6, f7, f8⟩ := fibs k
    have c := cassini k
    refine ⟨Nat.fib k + 3 * Nat.fib (k + 1), by positivity, ?_⟩
    have hN : (N : ℤ) = 2 * Nat.fib k + Nat.fib (k + 1) := by rw [h, f2]; push_cast; ring
    rw [hN]
    rcases neg_one_pow_eq_or ℤ k with e | e <;> rw [e] at c
    · right; right; right; linear_combination (-5) * c
    · left; right; right; left; linear_combination 5 * c
  all_goals
    obtain ⟨f2, f3, f4, f5, f6, f7, f8⟩ := fibs (2 * k)
    have c := cassini (2 * k)
    rw [Even.neg_one_pow (even_two_mul k)] at c
  · refine ⟨9 * Nat.fib (2 * k) + 14 * Nat.fib (2 * k + 1), by positivity, ?_⟩
    have hN : (N : ℤ) = 5 * Nat.fib (2 * k) + 9 * Nat.fib (2 * k + 1) := by
      rw [h, f6]; push_cast; ring
    rw [hN]
    left; right; right; right; right; linear_combination (-11) * c
  · refine ⟨12 * Nat.fib (2 * k) + 19 * Nat.fib (2 * k + 1), by positivity, ?_⟩
    have hN : (N : ℤ) = 7 * Nat.fib (2 * k) + 12 * Nat.fib (2 * k + 1) := by
      rw [h, f7, f2]; omega
    rw [hN]
    left; right; right; right; right; linear_combination (-11) * c
  · refine ⟨6 * Nat.fib (2 * k) + 9 * Nat.fib (2 * k + 1), by positivity, ?_⟩
    have hN : (N : ℤ) = 3 * Nat.fib (2 * k) + 6 * Nat.fib (2 * k + 1) := by
      rw [h, f5]; push_cast; ring
    rw [hN]
    left; right; right; right; left; linear_combination (-9) * c

/-! ### The golden ratio side -/

lemma phi_sq : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq

lemma phi_lb : (1.61803 : ℝ) < goldenRatio := by
  have h := phi_sq
  have := one_lt_goldenRatio
  nlinarith

lemma phi_ub : goldenRatio < (1.61804 : ℝ) := by
  have h := phi_sq
  have := one_lt_goldenRatio
  nlinarith

lemma ne_phi {a : ℕ} (ha : 0 < a) (q : ℤ) : (q : ℝ) ≠ 3 * goldenRatio * a := by
  have h := (goldenRatio_irrational.natCast_mul (m := 3 * a) (by omega)).ne_int q
  intro h'
  apply h
  rw [h']
  push_cast
  ring

lemma low_factor (a q : ℝ) : (3 * goldenRatio * a - q) * (3 * a * (goldenRatio - 1) + q)
    = 9 * a ^ 2 + 3 * a * q - q ^ 2 := by
  linear_combination 9 * a ^ 2 * phi_sq

lemma low_of_lt {a : ℕ} (ha : 0 < a) {q : ℤ} (hq : 0 ≤ q) (h : (q : ℝ) < 3 * goldenRatio * a) :
    Low a q := by
  refine ⟨by exact_mod_cast ha, ?_⟩
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (0 : ℝ) < a * (goldenRatio - 1) := mul_pos ha' (sub_pos.2 one_lt_goldenRatio)
  have h2 := mul_pos (sub_pos.2 h) (by linarith : (0 : ℝ) < 3 * a * (goldenRatio - 1) + q)
  rw [low_factor] at h2
  exact_mod_cast h2

lemma high_of_gt {a : ℕ} (ha : 0 < a) {q : ℤ} (h : 3 * goldenRatio * a < (q : ℝ)) :
    High a q := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h0 : (0 : ℝ) < 3 * goldenRatio * a := by have := goldenRatio_pos; positivity
  have hq : (0 : ℝ) < q := h0.trans h
  refine ⟨by exact_mod_cast hq, ?_⟩
  have h1 : (0 : ℝ) < a * (goldenRatio - 1) := mul_pos ha' (sub_pos.2 one_lt_goldenRatio)
  have h2 := mul_pos (sub_pos.2 h) (by linarith : (0 : ℝ) < 3 * a * (goldenRatio - 1) + q)
  have h3 : (9 : ℝ) * a ^ 2 + 3 * a * q - q ^ 2 < 0 := by
    rw [← low_factor]; linarith
  exact_mod_cast h3

lemma lt_of_low {a q : ℤ} (h : Low a q) : (q : ℝ) < 3 * goldenRatio * a := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (0 : ℝ) < a := by exact_mod_cast h1
  have h2' : (0 : ℝ) < 9 * (a : ℝ) ^ 2 + 3 * a * q - (q : ℝ) ^ 2 := by exact_mod_cast h2
  rw [← low_factor] at h2'
  have h3 : (0 : ℝ) < a * (goldenRatio - 1) := mul_pos h1' (sub_pos.2 one_lt_goldenRatio)
  by_contra h4
  push Not at h4
  have h5 : (0 : ℝ) < a * goldenRatio := mul_pos h1' goldenRatio_pos
  exact absurd h2' (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

lemma gt_of_high {a q : ℤ} (h : High a q) : 3 * goldenRatio * a < (q : ℝ) := by
  have hb := (high_bounds h).1
  obtain ⟨h1, h2⟩ := h
  have h1' : (0 : ℝ) < q := by exact_mod_cast h1
  have h2' : 9 * (a : ℝ) ^ 2 + 3 * a * q - (q : ℝ) ^ 2 < 0 := by exact_mod_cast h2
  rw [← low_factor] at h2'
  have hb' : (-5 : ℝ) * q < 9 * a := by exact_mod_cast hb
  by_contra h4
  push Not at h4
  have h5 : (0 : ℝ) < a := by
    by_contra h6
    push Not at h6
    have := mul_nonneg_of_nonpos_of_nonpos h6 (neg_nonpos.2 goldenRatio_pos.le)
    linarith
  have h3 : (0 : ℝ) < a * (goldenRatio - 1) := mul_pos h5 (sub_pos.2 one_lt_goldenRatio)
  exact absurd h2' (not_lt.2 (mul_nonneg (by linarith) (by linarith)))

lemma A140397_eq (a : ℕ) : A140397 a = ⌊3 * goldenRatio * a⌋ % 3 := by
  unfold A140397
  have h1 := Int.floor_le (goldenRatio * a)
  have h2 := Int.lt_floor_add_one (goldenRatio * a)
  have h3 : 3 * ⌊goldenRatio * a⌋ ≤ ⌊3 * goldenRatio * a⌋ := by
    rw [Int.le_floor]; push_cast; linarith
  have h4 : ⌊3 * goldenRatio * a⌋ < 3 * ⌊goldenRatio * a⌋ + 3 := by
    rw [Int.floor_lt]; push_cast; linarith
  omega

lemma mem_S_iff {N : ℕ} : N ∈ S ↔ ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    N = a + b + c ∧ ⌊3 * goldenRatio * a⌋ % 3 = ⌊3 * goldenRatio * b⌋ % 3 ∧
    ⌊3 * goldenRatio * a⌋ % 3 = ⌊3 * goldenRatio * c⌋ % 3 := by
  simp only [S, threeSums, A140398, A140399, A140400, Set.mem_union, Set.mem_ofPred_eq,
    A140397_eq]
  constructor
  · rintro ((⟨a, ha, b, hb, c, hc, h⟩ | ⟨a, ha, b, hb, c, hc, h⟩) | ⟨a, ha, b, hb, c, hc, h⟩) <;>
      exact ⟨a, b, c, ha.1, hb.1, hc.1, h.1, h.2.1, h.2.2.1, h.2.2.2, by omega, by omega⟩
  · rintro ⟨a, b, c, ha, hb, hc, h1, h2, h3, h4, h5, h6⟩
    have h7 : ⌊3 * goldenRatio * a⌋ % 3 = 0 ∨ ⌊3 * goldenRatio * a⌋ % 3 = 1 ∨
      ⌊3 * goldenRatio * a⌋ % 3 = 2 := by omega
    rcases h7 with h | h | h
    · exact Or.inl (Or.inl ⟨a, ⟨ha, h⟩, b, ⟨hb, by omega⟩, c, ⟨hc, by omega⟩, h1, h2, h3, h4⟩)
    · exact Or.inl (Or.inr ⟨a, ⟨ha, h⟩, b, ⟨hb, by omega⟩, c, ⟨hc, by omega⟩, h1, h2, h3, h4⟩)
    · exact Or.inr ⟨a, ⟨ha, h⟩, b, ⟨hb, by omega⟩, c, ⟨hc, by omega⟩, h1, h2, h3, h4⟩

/-- A sum of three distinct members of one class is represented in both cones. -/
lemma rep_of_mem_S {N : ℕ} (h : N ∈ S) : Rep Low N ⌊goldenRatio * N⌋ ∧
    Rep High N (⌊goldenRatio * N⌋ + 1) := by
  obtain ⟨a, b, c, ha, hb, hc, h1, h2, h3, h4, h5, h6⟩ := mem_S_iff.1 h
  have key : ∀ x : ℕ, 1 ≤ x → (0 : ℤ) ≤ ⌊3 * goldenRatio * x⌋ ∧
      ((⌊3 * goldenRatio * x⌋ : ℤ) : ℝ) < 3 * goldenRatio * x ∧
      3 * goldenRatio * x < ((⌊3 * goldenRatio * x⌋ + 1 : ℤ) : ℝ) := by
    intro x hx
    refine ⟨Int.floor_nonneg.2 (by have := goldenRatio_pos; positivity),
      lt_of_le_of_ne (Int.floor_le _) (ne_phi hx _), ?_⟩
    push_cast
    exact Int.lt_floor_add_one _
  obtain ⟨a0, a1, a2⟩ := key a ha
  obtain ⟨b0, b1, b2⟩ := key b hb
  obtain ⟨c0, c1, c2⟩ := key c hc
  have la := low_of_lt ha a0 a1
  have lb := low_of_lt hb b0 b1
  have lc := low_of_lt hc c0 c1
  have ga := high_of_gt ha a2
  have gb := high_of_gt hb b2
  have gc := high_of_gt hc c2
  generalize ⌊3 * goldenRatio * a⌋ = q at *
  generalize ⌊3 * goldenRatio * b⌋ = r at *
  generalize ⌊3 * goldenRatio * c⌋ = t at *
  obtain ⟨k, hk⟩ : ∃ k, q + r + t = 3 * k := ⟨(q + r + t) / 3, by omega⟩
  have hkr : (q : ℝ) + r + t = 3 * k := by exact_mod_cast hk
  have hNr : (N : ℝ) = a + b + c := by rw [h4]; push_cast; ring
  have hfl : ⌊goldenRatio * N⌋ = k := by
    rw [Int.floor_eq_iff, hNr]
    push_cast at a2 b2 c2
    constructor <;> linarith
  rw [hfl]
  exact ⟨⟨a, b, c, q, r, t, la, lb, lc, by omega, by omega, by omega, by omega, by omega,
      by omega, hk⟩,
    ⟨a, b, c, q + 1, r + 1, t + 1, ga, gb, gc, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega⟩⟩

lemma norm_factor (n m : ℝ) :
    (goldenRatio * n - m) * (n * (goldenRatio - 1) + m) = n ^ 2 + n * m - m ^ 2 := by
  linear_combination n ^ 2 * phi_sq

lemma not_mem_of_floor {N : ℕ} (hN : 0 < N) {k : ℤ} (hk : ⌊goldenRatio * N⌋ = k)
    (hE : ELow ((N : ℤ) ^ 2 + N * k - k ^ 2) ∨ EHigh ((k + 1) ^ 2 - (k + 1) * N - (N : ℤ) ^ 2)) :
    N ∉ S := by
  intro h
  obtain ⟨h1, h2⟩ := rep_of_mem_S h
  rw [hk] at h1 h2
  have hk0 : 0 ≤ k := by
    rw [← hk]; exact Int.floor_nonneg.2 (by have := goldenRatio_pos; positivity)
  rcases hE with hE | hE
  · refine (low_iff N N k le_rfl (by omega) (by omega) ?_).1 h1 hE
    rcases hE with h | h | h | h | h <;> omega
  · refine (high_iff (k + 1).toNat N (k + 1) (by omega) (by omega) (by omega) ?_).1 h2 hE
    rcases hE with h | h | h <;> omega

lemma not_mem_of_listed {N : ℕ} (hN : 1 ≤ N) (h : N ∈ lunnonList) : N ∉ S := by
  have lb := phi_lb
  have ub := phi_ub
  by_cases hs : N ≤ 13
  · have fl : ∀ k : ℤ, (k : ℝ) ≤ goldenRatio * N → goldenRatio * N < k + 1 →
        ⌊goldenRatio * N⌋ = k := fun k h1 h2 => Int.floor_eq_iff.2 ⟨h1, h2⟩
    interval_cases N
    · exact not_mem_of_floor hN (fl 1 (by push_cast; linarith) (by push_cast; linarith)) (by decide)
    · exact not_mem_of_floor hN (fl 3 (by push_cast; linarith) (by push_cast; linarith)) (by decide)
    · exact not_mem_of_floor hN (fl 4 (by push_cast; linarith) (by push_cast; linarith)) (by decide)
    · exact not_mem_of_floor hN (fl 6 (by push_cast; linarith) (by push_cast; linarith)) (by decide)
    · exact not_mem_of_floor hN (fl 8 (by push_cast; linarith) (by push_cast; linarith)) (by decide)
    · exact not_mem_of_floor hN (fl 9 (by push_cast; linarith) (by push_cast; linarith)) (by decide)
    · exact not_mem_of_floor hN (fl 11 (by push_cast; linarith) (by push_cast; linarith)) (by decide)
    · exact not_mem_of_floor hN (fl 12 (by push_cast; linarith) (by push_cast; linarith)) (by decide)
    · exact not_mem_of_floor hN (fl 14 (by push_cast; linarith) (by push_cast; linarith)) (by decide)
    · exact not_mem_of_floor hN (fl 16 (by push_cast; linarith) (by push_cast; linarith)) (by decide)
    · exact not_mem_of_floor hN (fl 17 (by push_cast; linarith) (by push_cast; linarith)) (by decide)
    · exact not_mem_of_floor hN (fl 19 (by push_cast; linarith) (by push_cast; linarith)) (by decide)
    · exact not_mem_of_floor hN (fl 21 (by push_cast; linarith) (by push_cast; linarith)) (by decide)
  · obtain ⟨M, hM, hE⟩ := norm_of_listed h
    have hNr : (14 : ℝ) ≤ N := by exact_mod_cast (by omega : 14 ≤ N)
    have hMr : (0 : ℝ) ≤ M := by exact_mod_cast hM
    have hfac := norm_factor N M
    have hv : (8 : ℝ) < N * (goldenRatio - 1) := by nlinarith
    have hpn : (22 : ℝ) < goldenRatio * N := by nlinarith
    rcases hE with hE | hE
    · have hb : 0 < (N : ℤ) ^ 2 + N * M - M ^ 2 ∧ (N : ℤ) ^ 2 + N * M - M ^ 2 ≤ 11 := by
        rcases hE with h | h | h | h | h <;> omega
      have hb1 : (0 : ℝ) < (N : ℝ) ^ 2 + N * M - (M : ℝ) ^ 2 := by exact_mod_cast hb.1
      have hb2 : (N : ℝ) ^ 2 + N * M - (M : ℝ) ^ 2 ≤ 11 := by exact_mod_cast hb.2
      rw [← hfac] at hb1 hb2
      have hu : 0 < goldenRatio * N - M := pos_of_mul_pos_left hb1 (by linarith)
      refine not_mem_of_floor hN (Int.floor_eq_iff.2 ⟨by linarith, ?_⟩) (Or.inl hE)
      by_contra h1
      push Not at h1
      nlinarith [mul_nonneg (by linarith : 0 ≤ goldenRatio * N - M - 1) hMr,
        mul_nonneg hu.le (by linarith : 0 ≤ N * (goldenRatio - 1) - 8)]
    · have hb : 0 < M ^ 2 - M * N - (N : ℤ) ^ 2 ∧ M ^ 2 - M * N - (N : ℤ) ^ 2 ≤ 5 := by
        rcases hE with h | h | h <;> omega
      have hb1 : (0 : ℝ) < (M : ℝ) ^ 2 - M * N - (N : ℝ) ^ 2 := by exact_mod_cast hb.1
      have hb2 : (M : ℝ) ^ 2 - M * N - (N : ℝ) ^ 2 ≤ 5 := by exact_mod_cast hb.2
      have e : (M : ℝ) ^ 2 - M * N - (N : ℝ) ^ 2
          = (M - goldenRatio * N) * (N * (goldenRatio - 1) + M) := by linear_combination hfac
      rw [e] at hb1 hb2
      have hu : 0 < M - goldenRatio * N := pos_of_mul_pos_left hb1 (by linarith)
      refine not_mem_of_floor hN (k := M - 1) (Int.floor_eq_iff.2 ⟨?_, by push_cast; linarith⟩)
        (Or.inr (by rwa [sub_add_cancel]))
      by_contra h1
      push_cast at h1
      push Not at h1
      nlinarith [mul_nonneg (by linarith : 0 ≤ M - goldenRatio * N - 1)
        (by linarith : 0 ≤ N * (goldenRatio - 1) + M)]

lemma mem_of_not_listed {N : ℕ} (hN : 1 ≤ N) (h : N ∉ lunnonList) : N ∈ S := by
  have lb := phi_lb
  have ub := phi_ub
  have h14 : 14 ≤ N := by
    by_contra h'
    exact h (small_listed hN (by omega))
  have h16 : N ≠ 16 := by
    rintro rfl
    exact h (listed_iff.2 (Or.inr (Or.inl ⟨4, by decide, by decide⟩)))
  have hM0 : 0 ≤ ⌊goldenRatio * N⌋ := Int.floor_nonneg.2 (by have := goldenRatio_pos; positivity)
  have hM1 := Int.floor_le (goldenRatio * N)
  have hM2 := Int.lt_floor_add_one (goldenRatio * N)
  generalize ⌊goldenRatio * N⌋ = M at *
  have hNr : (14 : ℝ) ≤ N := by exact_mod_cast h14
  have hMr : (0 : ℝ) ≤ M := by exact_mod_cast hM0
  have hne : (M : ℝ) ≠ goldenRatio * N := fun e =>
    ne_phi (by omega : 0 < N) (3 * M) (by push_cast; rw [e]; ring)
  have hlt : (M : ℝ) < goldenRatio * N := lt_of_le_of_ne hM1 hne
  have hw : (0 : ℝ) < N * (goldenRatio - 1) + M := by nlinarith
  have fl : ∀ {x : ℕ} {q : ℤ}, (q : ℝ) ≤ 3 * goldenRatio * x → 3 * goldenRatio * x < q + 1 →
      ⌊3 * goldenRatio * x⌋ = q := fun h1 h2 => Int.floor_eq_iff.2 ⟨h1, h2⟩
  rw [mem_S_iff]
  by_cases c1 : 3 * goldenRatio * N - 3 * M ≤ 1
  · have hQ : 0 < (N : ℤ) ^ 2 + N * M - M ^ 2 := by
      have := mul_pos (sub_pos.2 hlt) hw
      rw [norm_factor] at this
      exact_mod_cast this
    obtain ⟨a, b, c, q, r, t, ha, hb, hc, e1, e2, e3, e4, e5, e6, e7⟩ :=
      (low_iff N N M le_rfl (by omega) (by omega) hQ).2
        fun hE => h (listed_of_low (by omega) hM0 hE)
    have la := lt_of_low ha
    have lb' := lt_of_low hb
    have lc := lt_of_low hc
    have a0 := ha.1
    have b0 := hb.1
    have c0 := hc.1
    lift a to ℕ using a0.le
    lift b to ℕ using b0.le
    lift c to ℕ using c0.le
    have s1 : (a : ℝ) + b + c = N := by exact_mod_cast e6
    have s2 : (q : ℝ) + r + t = 3 * M := by exact_mod_cast e7
    push_cast at la lb' lc
    rw [← s1] at c1
    refine ⟨a, b, c, by omega, by omega, by omega, ?_⟩
    have Fa := fl la.le (by linarith)
    have Fb := fl lb'.le (by linarith)
    have Fc := fl lc.le (by linarith)
    have n1 : a ≠ b := by rintro rfl; exact e1 ⟨rfl, Fa.symm.trans Fb⟩
    have n2 : a ≠ c := by rintro rfl; exact e2 ⟨rfl, Fa.symm.trans Fc⟩
    have n3 : b ≠ c := by rintro rfl; exact e3 ⟨rfl, Fb.symm.trans Fc⟩
    rw [Fa, Fb, Fc]
    omega
  by_cases c2 : 2 ≤ 3 * goldenRatio * N - 3 * M
  · have hQ : 0 < (M + 1) ^ 2 - (M + 1) * N - (N : ℤ) ^ 2 := by
      have := mul_pos (sub_pos.2 hM2) (by linarith : (0 : ℝ) < N * (goldenRatio - 1) + (M + 1))
      have e := norm_factor N (M + 1)
      have h' : (0 : ℝ) < ((M : ℝ) + 1) ^ 2 - (M + 1) * N - (N : ℝ) ^ 2 := by linarith
      exact_mod_cast h'
    obtain ⟨a, b, c, q, r, t, ha, hb, hc, e1, e2, e3, e4, e5, e6, e7⟩ :=
      (high_iff (M + 1).toNat N (M + 1) (by omega) (by omega) (by omega) hQ).2
        fun hE => h (listed_of_high (by omega) (by omega) hE)
    have la := gt_of_high ha
    have lb' := gt_of_high hb
    have lc := gt_of_high hc
    have s1 : (a : ℝ) + b + c = N := by exact_mod_cast e6
    have s2 : (q : ℝ) + r + t = 3 * (M + 1) := by exact_mod_cast e7
    rw [← s1] at c2
    have pos : ∀ {x y : ℤ}, High x y → (y : ℝ) - 1 < 3 * goldenRatio * x → 0 < x := by
      intro x y hxy hlt'
      have hy : (1 : ℝ) ≤ y := by exact_mod_cast hxy.1
      by_contra h6
      push Not at h6
      have h7 : (x : ℝ) ≤ 0 := by exact_mod_cast h6
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h7 (neg_nonpos.2 goldenRatio_pos.le)]
    have a1 : (q : ℝ) - 1 ≤ 3 * goldenRatio * a := by linarith
    have b1 : (r : ℝ) - 1 ≤ 3 * goldenRatio * b := by linarith
    have c1' : (t : ℝ) - 1 ≤ 3 * goldenRatio * c := by linarith
    have a0 := pos ha (by linarith)
    have b0 := pos hb (by linarith)
    have c0 := pos hc (by linarith)
    lift a to ℕ using a0.le
    lift b to ℕ using b0.le
    lift c to ℕ using c0.le
    push_cast at la lb' lc a1 b1 c1'
    refine ⟨a, b, c, by omega, by omega, by omega, ?_⟩
    have Fa := fl (q := q - 1) (x := a) (by push_cast; linarith) (by push_cast; linarith)
    have Fb := fl (q := r - 1) (x := b) (by push_cast; linarith) (by push_cast; linarith)
    have Fc := fl (q := t - 1) (x := c) (by push_cast; linarith) (by push_cast; linarith)
    have n1 : a ≠ b := by rintro rfl; have := Fa.symm.trans Fb; exact e1 ⟨rfl, by omega⟩
    have n2 : a ≠ c := by rintro rfl; have := Fa.symm.trans Fc; exact e2 ⟨rfl, by omega⟩
    have n3 : b ≠ c := by rintro rfl; have := Fb.symm.trans Fc; exact e3 ⟨rfl, by omega⟩
    rw [Fa, Fb, Fc]
    omega
  push Not at c1 c2
  have f2 : ⌊3 * goldenRatio * (2 : ℕ)⌋ = 9 := fl (by norm_num; linarith) (by norm_num; linarith)
  have f5 : ⌊3 * goldenRatio * (5 : ℕ)⌋ = 24 := fl (by norm_num; linarith) (by norm_num; linarith)
  have f7 : ⌊3 * goldenRatio * (7 : ℕ)⌋ = 33 := fl (by norm_num; linarith) (by norm_num; linarith)
  by_cases c3 : 3 * goldenRatio * N - 3 * M < 1.9
  · refine ⟨2, 5, N - 7, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    have hc : ((N - 7 : ℕ) : ℝ) = N - 7 := by rw [Nat.cast_sub (by omega)]; norm_num
    have f : ⌊3 * goldenRatio * ((N - 7 : ℕ) : ℝ)⌋ = 3 * M - 33 := by
      apply fl <;> rw [hc] <;> push_cast <;> linarith
    rw [f2, f5, f]
    omega
  · push Not at c3
    refine ⟨2, 7, N - 9, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    have hc : ((N - 9 : ℕ) : ℝ) = N - 9 := by rw [Nat.cast_sub (by omega)]; norm_num
    have f : ⌊3 * goldenRatio * ((N - 9 : ℕ) : ℝ)⌋ = 3 * M - 42 := by
      apply fl <;> rw [hc] <;> push_cast <;> linarith
    rw [f2, f7, f]
    omega

lemma listed_pos {N : ℕ} (h : N ∈ lunnonList) : 1 ≤ N := by
  rw [listed_iff] at h
  rcases h with ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | ⟨k, hk, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩
  · have := Nat.fib_pos.2 (by omega : 0 < k); omega
  · have := Nat.fib_pos.2 (by omega : 0 < k); omega
  · have := Nat.fib_pos.2 (by omega : 0 < k); omega
  · have := Nat.fib_pos.2 (by omega : 0 < 2 * k + 1); omega
  · obtain ⟨f2, f3, f4, f5, f6, f7, f8⟩ := fibs (2 * k)
    have := Nat.fib_pos.2 (by omega : 0 < 2 * k + 1); omega
  · have := Nat.fib_pos.2 (by omega : 0 < 2 * k + 1); omega

/-- Lunnon's description of A140401 is correct. -/
theorem lunnon_conjecture : A140401 = lunnonList := by
  ext N
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h
    exact h2 (mem_of_not_listed h1 h)
  · intro h
    exact ⟨listed_pos h, not_mem_of_listed (listed_pos h) h⟩

end LunnonThreeSums

#print axioms LunnonThreeSums.lunnon_conjecture
