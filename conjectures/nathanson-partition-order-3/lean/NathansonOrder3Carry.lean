-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Conj.NathansonOrder3

/-!
# Nathanson order 3, minimal direction: the carry calculus

`conjectures/nathanson-partition-order-3/RESULT.md`, section 3.1 (facts F1–F4, Lemmas T and O).

A representation `n = e₁ + e₂ + e₃` with `eₜ ∈ A χ` is recorded by `d b` (how many summands have
binary digit `b`), the carries `c b` (`c 0 = 0`), the digits `N b` of `n` and the multiplicity
`m col` of each colour among the summands. `Carry` collects the facts about these that the proof
uses; every case argument of the paper is then arithmetic on them.
-/

namespace NathansonOrder3

open Finset

/-- The facts about a representation that the case analysis uses. -/
structure Carry (χ : ℕ → Fin 3) (N : ℕ → ℕ) (m : Fin 3 → ℕ) (d c : ℕ → ℕ) : Prop where
  eqn : ∀ b, d b + c b = 2 * c (b + 1) + N b
  c0 : c 0 = 0
  dm : ∀ b, d b ≤ m (χ b)
  N1 : ∀ b, N b ≤ 1
  msum : m 0 + m 1 + m 2 = 3
  pos : ∀ col, 1 ≤ m col → ∃ b, χ b = col ∧ 1 ≤ d b
  ev : ∃ Q, ∀ q, Q ≤ q → c q = 0

/-- `b` is not immediately preceded by a position of colour `X`. -/
def Lead (χ : ℕ → Fin 3) (X : Fin 3) (b : ℕ) : Prop := b = 0 ∨ χ (b - 1) ≠ X

lemma fin3_cover : ∀ i j k c : Fin 3, i ≠ j → i ≠ k → j ≠ k → c = i ∨ c = j ∨ c = k := by
  decide

lemma fin3_sum (m : Fin 3 → ℕ) : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    m i + m j + m k = m 0 + m 1 + m 2 := by
  intro i j k hij hik hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> omega

/-- Downward induction from `b` to every `q ≤ b`. -/
lemma down {P : ℕ → Prop} {b : ℕ} (hb : P b) (hstep : ∀ q, q < b → P (q + 1) → P q) :
    ∀ q, q ≤ b → P q := by
  have key : ∀ t, t ≤ b → P (b - t) := by
    intro t
    induction t with
    | zero => intro _; simpa using hb
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 : b - t = (b - (t + 1)) + 1 := by omega
      rw [h2] at h1
      exact hstep _ (by omega) h1
  intro q hq
  have := key (b - q) (by omega)
  rwa [show b - (b - q) = q by omega] at this

section abstract

variable {χ : ℕ → Fin 3} {N : ℕ → ℕ} {m : Fin 3 → ℕ} {d c : ℕ → ℕ}

namespace Carry

lemma m_le (h : Carry χ N m d c) (col : Fin 3) : m col ≤ 3 := by
  have := h.msum
  fin_cases col <;> simp <;> omega

lemma d_le (h : Carry χ N m d c) (b : ℕ) : d b ≤ 3 := (h.dm b).trans (h.m_le _)

lemma c_le_two (h : Carry χ N m d c) : ∀ b, c b ≤ 2
  | 0 => by rw [h.c0]; omega
  | b + 1 => by
    have := h.eqn b; have := h.d_le b; have := c_le_two h b; omega

/-- (F3) for two-colour types. -/
lemma c_le_one (h : Carry χ N m d c) (hm : ∀ col, m col ≤ 2) : ∀ b, c b ≤ 1
  | 0 => by rw [h.c0]; omega
  | b + 1 => by
    have := h.eqn b; have := (h.dm b).trans (hm _); have := c_le_one h hm b; omega

/-- (F4): three different colours, so no carries and the digits of `n` are the `d b`. -/
lemma canon (h : Carry χ N m d c) (hm : ∀ col, m col ≤ 1) : ∀ b, c b = 0 ∧ d b = N b
  | 0 => by
    have := h.eqn 0; have := (h.dm 0).trans (hm _); have := h.N1 0
    rw [h.c0] at *; omega
  | b + 1 => by
    have := (canon h hm b).1
    have h1 := h.eqn b; have := (h.dm b).trans (hm _); have := h.N1 b
    have hc : c (b + 1) = 0 := by omega
    have := h.eqn (b + 1); have := (h.dm (b + 1)).trans (hm _); have := h.N1 (b + 1)
    omega

/-! ### Lemma T: two-colour types -/

section two

variable (h : Carry χ N m d c) (hm : ∀ col, m col ≤ 2)
include h hm

/-- (T1). -/
lemma t1 {b : ℕ} (hb : m (χ b) = 0) (hN : N b = 1) : c b = 1 := by
  have := h.eqn b; have := h.dm b; have := h.c_le_one hm b; omega

lemma up {q : ℕ} (hc : c (q + 1) = 1) : 1 ≤ m (χ q) := by
  have := h.eqn q; have := h.dm q; have := h.c_le_one hm q; have := h.N1 q; omega

lemma stepN {q : ℕ} (hc : c (q + 1) = 1) (hN : N q = 1) : c q = 1 ∧ 2 ≤ m (χ q) := by
  have := h.eqn q; have := h.dm q; have := (h.dm q).trans (hm _); have := h.c_le_one hm q
  omega

lemma stepM {q : ℕ} (hc : c (q + 1) = 1) (h1 : m (χ q) ≤ 1) : c q = 1 ∧ N q = 0 := by
  have := h.eqn q; have := h.dm q; have := h.c_le_one hm q; have := h.N1 q; omega

/-- (T3), in the form used: going down from a carry `1`, every position met either has digit 1 in
`n` or a colour used at most once. -/
lemma descent2 {b : ℕ} (hb : c b = 1)
    (hcond : ∀ q < b, 1 ≤ m (χ q) → N q = 1 ∨ m (χ q) ≤ 1) : False := by
  have := down (P := fun q => c q = 1) hb (fun q hq hc => by
    rcases hcond q hq (h.up hm hc) with hN | h1
    · exact (h.stepN hm hc hN).1
    · exact (h.stepM hm hc h1).1) 0 (Nat.zero_le _)
  rw [h.c0] at this; omega

end two

/-! ### Lemma O: one-colour types -/

section mono

variable (h : Carry χ N m d c) {col : Fin 3} (h3 : m col = 3)
include h h3

lemma mono_zero {c' : Fin 3} (hc' : c' ≠ col) : m c' = 0 := by
  have := h.msum
  fin_cases col <;> fin_cases c' <;> simp_all <;> omega

lemma mono_d {b : ℕ} (hb : χ b ≠ col) : d b = 0 := by
  have := h.dm b; rw [h.mono_zero h3 hb] at this; omega

/-- (O1). -/
lemma o1 {b : ℕ} (hb : χ b ≠ col) (hN : N b = 1) : c b = 1 := by
  have := h.eqn b; have := h.mono_d h3 hb; have := h.c_le_two b; omega

/-- (O2). -/
lemma o2 {q : ℕ} (hc : c (q + 1) = 1) (hq : χ q ≠ col) : c q = 2 ∧ N q = 0 := by
  have := h.eqn q; have := h.mono_d h3 hq; have := h.c_le_two q; have := h.N1 q; omega

/-- A carry `2` cannot be sustained down to position 0 while every position of the colour below
it has digit 1. -/
lemma odesc {q : ℕ} (hq : c q = 2) (hcond : ∀ q' < q, χ q' = col → N q' = 1) : False := by
  have := down (P := fun q => c q = 2) hq (fun p hp hc => by
    have e := h.eqn p; have := h.c_le_two p; have := h.d_le p
    by_cases hpc : χ p = col
    · have := hcond p hp hpc; omega
    · have := h.mono_d h3 hpc; omega) 0 (Nat.zero_le _)
  rw [h.c0] at this; omega

/-- (O3). -/
lemma o3 (hno : ∀ b, χ b = col → χ (b + 1) ≠ col) : ∀ b, c b ≤ 1 := by
  have key : ∀ b, c b ≤ 1 ∧ c (b + 1) ≤ 1 := by
    intro b
    induction b with
    | zero =>
      have := h.eqn 0; have := h.d_le 0; rw [h.c0] at *; omega
    | succ b ih =>
      refine ⟨ih.2, ?_⟩
      have e1 := h.eqn (b + 1); have := h.d_le (b + 1); have := h.c_le_two (b + 2)
      by_contra hc
      have hd : 2 ≤ d (b + 1) := by omega
      have hcol : χ (b + 1) = col := by
        by_contra hne; have := h.mono_d h3 hne; omega
      have hb : χ b ≠ col := fun hb => hno b hb hcol
      have := h.mono_d h3 hb; have := h.eqn b; omega
  exact fun b => (key b).1

end mono

/-- Zero carry at `Q` and zero digits of `n` on `[L, Q)` force `d = 0` on `[L, Q)`. -/
lemma backZero (h : Carry χ N m d c) {L Q : ℕ} (hQ : c Q = 0)
    (hN : ∀ q, L ≤ q → q < Q → N q = 0) : ∀ q, L ≤ q → q < Q → d q = 0 := by
  have := down (P := fun q => L ≤ q → c q = 0) (fun _ => hQ) (fun q hq hc hL => by
    have := hc (by omega); have := h.eqn q; have := hN q hL hq; omega)
  intro q hL hq
  have := this (q + 1) hq (by omega); have := h.eqn q; have := hN q hL hq; omega

end Carry

end abstract

/-! ### From a representation to its carry data -/

/-- Indicator of membership. -/
def ind (F : Finset ℕ) (b : ℕ) : ℕ := if b ∈ F then 1 else 0

lemma ind_le (F : Finset ℕ) (b : ℕ) : ind F b ≤ 1 := by unfold ind; split_ifs <;> omega

lemma bit_val (F : Finset ℕ) (b : ℕ) : val F / 2 ^ b % 2 = ind F b := by
  have hmem : b ∈ F ↔ (val F).testBit b := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
    unfold val
    rw [Finset.toFinset_bitIndices_sum_two_pow]
  have ht := @Nat.testBit_eq_decide_div_mod_eq b (val F)
  unfold ind
  rcases Nat.mod_two_eq_zero_or_one (val F / 2 ^ b) with h0 | h1
  · rw [h0]
    have : b ∉ F := by rw [hmem, ht]; simp [h0]
    simp [this]
  · rw [h1]
    have : b ∈ F := by rw [hmem, ht]; simp [h1]
    simp [this]

/-- The carry into position `b` when adding three numbers. -/
def cr (e₁ e₂ e₃ b : ℕ) : ℕ := (e₁ % 2 ^ b + e₂ % 2 ^ b + e₃ % 2 ^ b) / 2 ^ b

lemma digit_eq (e₁ e₂ e₃ b : ℕ) :
    e₁ / 2 ^ b % 2 + e₂ / 2 ^ b % 2 + e₃ / 2 ^ b % 2 + cr e₁ e₂ e₃ b =
      2 * cr e₁ e₂ e₃ (b + 1) + (e₁ + e₂ + e₃) / 2 ^ b % 2 := by
  set P := 2 ^ b with hP
  have hPpos : 0 < P := by positivity
  have h2P : 2 ^ (b + 1) = 2 * P := by rw [pow_succ]; ring
  set S := e₁ % P + e₂ % P + e₃ % P with hS
  set n := e₁ + e₂ + e₃ with hn
  have hSmod : S % P = n % P := by
    rw [hS, hn]; simp [Nat.add_mod]
  have hS1 : S = P * (S / P) + n % P := by rw [← hSmod]; exact (Nat.div_add_mod S P).symm
  have ms : ∀ x, x % 2 ^ (b + 1) = x % P + P * (x / P % 2) := fun x => Nat.mod_pow_succ
  set T := e₁ % 2 ^ (b + 1) + e₂ % 2 ^ (b + 1) + e₃ % 2 ^ (b + 1) with hT
  have hT1 : T = S + P * (e₁ / P % 2 + e₂ / P % 2 + e₃ / P % 2) := by
    rw [hT, ms, ms, ms, hS]; ring
  have hTmod : T % 2 ^ (b + 1) = n % 2 ^ (b + 1) := by
    rw [hT, hn]; simp [Nat.add_mod]
  have hT2 : T = 2 ^ (b + 1) * (T / 2 ^ (b + 1)) + n % 2 ^ (b + 1) := by
    rw [← hTmod]; exact (Nat.div_add_mod T _).symm
  have hcr : cr e₁ e₂ e₃ b = S / P := rfl
  have hcr1 : cr e₁ e₂ e₃ (b + 1) = T / 2 ^ (b + 1) := rfl
  rw [hcr, hcr1, h2P]
  rw [ms n, h2P] at hT2
  apply Nat.eq_of_mul_eq_mul_left hPpos
  have key : P * (S / P) + n % P + P * (e₁ / P % 2 + e₂ / P % 2 + e₃ / P % 2) =
      2 * P * (T / (2 * P)) + (n % P + P * (n / P % 2)) := by
    rw [← hS1, ← hT1]; exact hT2
  linarith [key]

lemma ite_fin3 (k : Fin 3) :
    (if k = 0 then 1 else 0) + (if k = 1 then 1 else 0) + (if k = 2 then 1 else 0) = 1 := by
  fin_cases k <;> rfl

/-- A representation by three elements of `A χ`, with supports and colours. -/
structure RepData (χ : ℕ → Fin 3) (n : ℕ) where
  F₁ : Finset ℕ
  F₂ : Finset ℕ
  F₃ : Finset ℕ
  k₁ : Fin 3
  k₂ : Fin 3
  k₃ : Fin 3
  ne₁ : F₁.Nonempty
  ne₂ : F₂.Nonempty
  ne₃ : F₃.Nonempty
  col₁ : ∀ b ∈ F₁, χ b = k₁
  col₂ : ∀ b ∈ F₂, χ b = k₂
  col₃ : ∀ b ∈ F₃, χ b = k₃
  sum : val F₁ + val F₂ + val F₃ = n

namespace RepData

variable {χ : ℕ → Fin 3} {n : ℕ} (R : RepData χ n)

def d (b : ℕ) : ℕ := ind R.F₁ b + ind R.F₂ b + ind R.F₃ b

def c (b : ℕ) : ℕ := cr (val R.F₁) (val R.F₂) (val R.F₃) b

def m (col : Fin 3) : ℕ :=
  (if R.k₁ = col then 1 else 0) + (if R.k₂ = col then 1 else 0) + (if R.k₃ = col then 1 else 0)

lemma ind_col {F : Finset ℕ} {k : Fin 3} (hF : ∀ b ∈ F, χ b = k) (b : ℕ) :
    ind F b ≤ if k = χ b then 1 else 0 := by
  unfold ind
  by_cases hb : b ∈ F
  · simp [hb, hF b hb]
  · simp [hb]

lemma val_le_two_pow (F : Finset ℕ) (e : ℕ) (q : ℕ) (hF : val F ≤ e) (he : e < 2 ^ q) :
    val F % 2 ^ q = val F := Nat.mod_eq_of_lt (by omega)

theorem carry : Carry χ (fun b => n / 2 ^ b % 2) R.m R.d R.c where
  eqn b := by
    have := digit_eq (val R.F₁) (val R.F₂) (val R.F₃) b
    simp only [bit_val, R.sum] at this
    simpa [d, c] using this
  c0 := by simp [c, cr, Nat.mod_one]
  dm b := by
    have h1 := ind_col R.col₁ b; have h2 := ind_col R.col₂ b; have h3 := ind_col R.col₃ b
    simp only [d, m]
    omega
  N1 b := by have := Nat.mod_lt (n / 2 ^ b) (show 2 > 0 by norm_num); omega
  msum := by
    have := ite_fin3 R.k₁; have := ite_fin3 R.k₂; have := ite_fin3 R.k₃
    simp only [m]; omega
  pos col hcol := by
    simp only [m] at hcol
    by_cases h1 : R.k₁ = col
    · obtain ⟨b, hb⟩ := R.ne₁
      refine ⟨b, (R.col₁ b hb).trans h1, ?_⟩
      have : ind R.F₁ b = 1 := by simp [ind, hb]
      simp only [d]; omega
    by_cases h2 : R.k₂ = col
    · obtain ⟨b, hb⟩ := R.ne₂
      refine ⟨b, (R.col₂ b hb).trans h2, ?_⟩
      have : ind R.F₂ b = 1 := by simp [ind, hb]
      simp only [d]; omega
    by_cases h3 : R.k₃ = col
    · obtain ⟨b, hb⟩ := R.ne₃
      refine ⟨b, (R.col₃ b hb).trans h3, ?_⟩
      have : ind R.F₃ b = 1 := by simp [ind, hb]
      simp only [d]; omega
    simp [h1, h2, h3] at hcol
  ev := by
    refine ⟨n, fun q hq => ?_⟩
    have hlt : n < 2 ^ q := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right
      (by norm_num) hq)
    have hs := R.sum
    simp only [c, cr]
    rw [val_le_two_pow R.F₁ n q (by omega) hlt, val_le_two_pow R.F₂ n q (by omega) hlt,
      val_le_two_pow R.F₃ n q (by omega) hlt, hs]
    exact Nat.div_eq_of_lt hlt

end RepData

/-- Every element of `A χ` has a support of one colour. -/
lemma mem_A {χ : ℕ → Fin 3} {e : ℕ} (he : e ∈ A χ) :
    ∃ F : Finset ℕ, ∃ k : Fin 3, F.Nonempty ∧ (∀ b ∈ F, χ b = k) ∧ val F = e := by
  obtain ⟨F, hne, hmono, hval⟩ := he
  obtain ⟨b₀, hb₀⟩ := hne
  exact ⟨F, χ b₀, ⟨b₀, hb₀⟩, fun b hb => hmono b hb b₀ hb₀, hval⟩

lemma repData_of {χ : ℕ → Fin 3} {n e₁ e₂ e₃ : ℕ} (h₁ : e₁ ∈ A χ) (h₂ : e₂ ∈ A χ)
    (h₃ : e₃ ∈ A χ) (hs : e₁ + e₂ + e₃ = n) :
    ∃ R : RepData χ n, val R.F₁ = e₁ ∧ val R.F₂ = e₂ ∧ val R.F₃ = e₃ := by
  obtain ⟨F₁, k₁, n₁, c₁, v₁⟩ := mem_A h₁
  obtain ⟨F₂, k₂, n₂, c₂, v₂⟩ := mem_A h₂
  obtain ⟨F₃, k₃, n₃, c₃, v₃⟩ := mem_A h₃
  exact ⟨⟨F₁, F₂, F₃, k₁, k₂, k₃, n₁, n₂, n₃, c₁, c₂, c₃, by rw [v₁, v₂, v₃, hs]⟩, v₁, v₂, v₃⟩

lemma finset_eq_of_ind {F G : Finset ℕ} (h : ∀ b, ind F b = ind G b) : F = G := by
  ext b
  have := h b
  unfold ind at this
  by_cases hF : b ∈ F <;> by_cases hG : b ∈ G <;> simp_all

end NathansonOrder3

#print axioms NathansonOrder3.RepData.carry
#print axioms NathansonOrder3.Carry.canon
#print axioms NathansonOrder3.Carry.descent2
#print axioms NathansonOrder3.Carry.o3
