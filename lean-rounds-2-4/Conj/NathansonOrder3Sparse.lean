-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Conj.NathansonOrder3Carry

/-!
# Nathanson order 3, minimal direction: Propositions D2 and D4

`RESULT.md` section 3.5. Colours `x, y, z` distinct, `0 ∈ W_x`, `1 ∈ W_z`, and (S1): every
`x`-position `s ≥ 1` has `s + 1 ∈ W_y`. For `r ≥ 2` with `r ∈ W_z`, `n = 3 + 2 ^ r`:

* (D2) every representation of `n` contains `1`;
* (D4) if moreover `r - 1 ∉ W_z`, every representation of `n` contains `2`.

The proofs run on the carry calculus of `NathansonOrder3Carry` with digits `N = 1` exactly at
`0, 1, r`.
-/

namespace NathansonOrder3

open Finset

section abstract

variable {χ : ℕ → Fin 3} {N : ℕ → ℕ} {m : Fin 3 → ℕ} {d c : ℕ → ℕ}

namespace Carry

/-- Zero carry at `Q` and zero digits on `[L, Q)` force zero carries on `[L, Q]`. -/
lemma backZeroC (h : Carry χ N m d c) {L Q : ℕ} (hQ : c Q = 0)
    (hN : ∀ q, L ≤ q → q < Q → N q = 0) : ∀ q, L ≤ q → q ≤ Q → c q = 0 := by
  have := down (P := fun q => L ≤ q → c q = 0) (fun _ => hQ) (fun q hq hc hL => by
    have := hc (by omega); have := h.eqn q; have := hN q hL hq; omega)
  exact fun q hL hq => this q hq hL

variable (h : Carry χ N m d c) {x y z : Fin 3} {r : ℕ}
  (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h0 : χ 0 = x) (h1 : χ 1 = z)
  (hS1 : ∀ s, 1 ≤ s → χ s = x → χ (s + 1) = y) (hr2 : 2 ≤ r) (hr : χ r = z)
  (hN0 : N 0 = 1) (hN1 : N 1 = 1) (hNr : N r = 1)
  (hNo : ∀ b, b ≠ 0 → b ≠ 1 → b ≠ r → N b = 0)
include h hxy hxz hyz h0 h1 hS1 hr2 hr hN0 hN1 hNr hNo

omit h0 hN0 in
/-- All three summands of colour `x` is impossible. -/
lemma sp_not_mono (h3 : m x = 3) : False := by
  have c1 : c 1 = 1 := h.o1 h3 (by rw [h1]; exact hxz.symm) hN1
  have c2 : c 2 = 0 := by
    have : d 1 + c 1 = 2 * c 2 + N 1 := h.eqn 1; have := h.mono_d h3 (b := 1) (by rw [h1]; exact hxz.symm); omega
  have cr : c r = 1 := h.o1 h3 (by rw [hr]; exact hxz.symm) hNr
  have := down (P := fun q => 2 ≤ q → 1 ≤ c q) (fun _ => by omega) (fun q hq hc hq2 => by
    have hc1 := hc (by omega)
    have e := h.eqn q
    have := hNo q (by omega) (by omega) (by omega)
    have := h.d_le q
    by_cases hqx : χ q = x
    · have hy := hS1 q (by omega) hqx
      have hq1r : q + 1 ≠ r := fun e => by rw [e, hr] at hy; exact hyz hy.symm
      have := hNo (q + 1) (by omega) (by omega) hq1r
      have := h.mono_d h3 (b := q + 1) (by rw [hy]; exact hxy.symm)
      have := h.eqn (q + 1)
      omega
    · have := h.mono_d h3 hqx; omega) 2 hr2
  have := this le_rfl
  omega

/-- The common part of D2 and D4: one digit at position `0`, no carry into `1`, every `m ≤ 2`,
and every position of colour `x` or `y` that is not a digit of `n` carries no summand digit. -/
lemma sp_common : d 0 = 1 ∧ c 1 = 0 ∧ 1 ≤ m x ∧ 1 ≤ m z ∧ (∀ col, m col ≤ 2) ∧
    (∀ b, χ b = y → N b = 0 → d b = 0) ∧ (∀ s, 2 ≤ s → χ s = x → d s = 0) := by
  have hsum := (fin3_sum m x y z hxy hxz hyz).trans h.msum
  have e0 : d 0 + c 0 = 2 * c 1 + N 0 := h.eqn 0
  rw [h.c0, hN0] at e0
  have d0x := h.dm 0
  rw [h0] at d0x
  have := h.d_le 0
  have := h.m_le x
  have d0 : d 0 = 1 := by
    by_contra hne
    exact h.sp_not_mono hxy hxz hyz h1 hS1 hr2 hr hN1 hNr hNo (by omega)
  have c1 : c 1 = 0 := by omega
  have e1 : d 1 + c 1 = 2 * c 2 + N 1 := h.eqn 1
  have d1z := h.dm 1
  rw [h1] at d1z
  have mz : 1 ≤ m z := by omega
  have two : ∀ col, m col ≤ 2 := fun col => by
    rcases fin3_cover x y z col hxy hxz hyz with e | e | e <;> rw [e] <;> omega
  have yz : ∀ b, χ b = y → N b = 0 → d b = 0 := by
    intro b hb hNb
    have := h.dm b
    rw [hb] at this
    by_cases my : m y = 0
    · omega
    · have one : ∀ col, m col ≤ 1 := fun col => by
        rcases fin3_cover x y z col hxy hxz hyz with e | e | e <;> rw [e] <;> omega
      rw [(h.canon one b).2, hNb]
  refine ⟨d0, c1, by omega, mz, two, yz, fun s hs hsx => ?_⟩
  have hy := hS1 s (by omega) hsx
  have hs1r : s + 1 ≠ r := fun e => by rw [e, hr] at hy; exact hyz hy.symm
  have hsr : s ≠ r := fun e => by rw [e, hr] at hsx; exact hxz hsx.symm
  have := yz (s + 1) hy (hNo _ (by omega) (by omega) hs1r)
  have := h.eqn (s + 1); have := h.eqn s; have := h.c_le_one two (s + 1)
  have := hNo (s + 1) (by omega) (by omega) hs1r; have := hNo s (by omega) (by omega) hsr
  omega

/-- D4's carry statement: if also `r - 1 ∉ W_z`, there are no carries, so `d = N`. -/
lemma sp_noCarry (hr1 : χ (r - 1) ≠ z) : ∀ b, d b = N b := by
  obtain ⟨d0, c1, -, -, two, yz, xz⟩ :=
    h.sp_common hxy hxz hyz h0 h1 hS1 hr2 hr hN0 hN1 hNr hNo
  have hr3 : 3 ≤ r := by
    by_contra hlt
    have : r - 1 = 1 := by omega
    rw [this, h1] at hr1; exact hr1 rfl
  have dr1 : d (r - 1) = 0 := by
    have := hNo (r - 1) (by omega) (by omega) (by omega)
    rcases fin3_cover x y z (χ (r - 1)) hxy hxz hyz with e | e | e
    · exact xz _ (by omega) e
    · exact yz _ e this
    · exact absurd e hr1
  have cr : c r = 0 := by
    have := h.eqn (r - 1); have := h.c_le_one two (r - 1); have := h.c_le_one two r
    have := hNo (r - 1) (by omega) (by omega) (by omega)
    rw [show r - 1 + 1 = r by omega] at *
    omega
  have low := h.backZero cr (L := 2) (fun q hq hqr => hNo q (by omega) (by omega) (by omega))
  have lowC := h.backZeroC cr (L := 2) (fun q hq hqr => hNo q (by omega) (by omega) (by omega))
  have dr : d r = 1 ∧ c (r + 1) = 0 := by
    have := h.eqn r; have := h.dm r; rw [hr] at this; have := two z; omega
  obtain ⟨Q, hQ⟩ := h.ev
  have high := h.backZero (hQ (max Q (r + 1)) (le_max_left _ _)) (L := r + 1)
    (fun q hq _ => hNo q (by omega) (by omega) (by omega))
  intro b
  rcases Nat.lt_or_ge b 2 with hb | hb
  · interval_cases b
    · rw [d0, hN0]
    · have : d 1 + c 1 = 2 * c 2 + N 1 := h.eqn 1; have := lowC 2 le_rfl (by omega); omega
  rcases Nat.lt_or_ge b r with hbr | hbr
  · rw [low b hb hbr, hNo b (by omega) (by omega) (by omega)]
  rcases Nat.eq_or_lt_of_le hbr with rfl | hbr
  · rw [dr.1, hNr]
  rcases Nat.lt_or_ge b (max Q (r + 1)) with hbQ | hbQ
  · rw [high b (by omega) hbQ, hNo b (by omega) (by omega) (by omega)]
  · have := h.eqn b; have := hQ b (by omega); have := hQ (b + 1) (by omega)
    have := hNo b (by omega) (by omega) (by omega)
    omega

end Carry

end abstract

/-! ### Concrete statements -/

lemma RepData.exists_summand {χ : ℕ → Fin 3} {n : ℕ} (R : RepData χ n) {col : Fin 3}
    (hm : 1 ≤ R.m col) (P : ℕ → Prop)
    (hP : ∀ F : Finset ℕ, F.Nonempty → (∀ b ∈ F, χ b = col) → (∀ b ∈ F, 1 ≤ R.d b) →
      P (val F)) :
    P (val R.F₁) ∨ P (val R.F₂) ∨ P (val R.F₃) := by
  have hd : ∀ F : Finset ℕ, (F = R.F₁ ∨ F = R.F₂ ∨ F = R.F₃) → ∀ b ∈ F, 1 ≤ R.d b := by
    rintro F hF b hb
    simp only [RepData.d, ind]
    rcases hF with rfl | rfl | rfl <;> simp only [hb, ite_true] <;> omega
  simp only [RepData.m] at hm
  by_cases e1 : R.k₁ = col
  · exact Or.inl (hP _ R.ne₁ (fun b hb => (R.col₁ b hb).trans e1) (hd _ (Or.inl rfl)))
  by_cases e2 : R.k₂ = col
  · exact Or.inr (Or.inl (hP _ R.ne₂ (fun b hb => (R.col₂ b hb).trans e2)
      (hd _ (Or.inr (Or.inl rfl)))))
  by_cases e3 : R.k₃ = col
  · exact Or.inr (Or.inr (hP _ R.ne₃ (fun b hb => (R.col₃ b hb).trans e3)
      (hd _ (Or.inr (Or.inr rfl)))))
  simp [e1, e2, e3] at hm

lemma sum_ind {F T : Finset ℕ} (h : F ⊆ T) : ∑ b ∈ T, ind F b = F.card := by
  simp only [ind]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr h]
  simp

section concrete

variable {χ : ℕ → Fin 3} {x y z : Fin 3} {r : ℕ}
  (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h0 : χ 0 = x) (h1 : χ 1 = z)
  (hS1 : ∀ s, 1 ≤ s → χ s = x → χ (s + 1) = y) (hr2 : 2 ≤ r) (hr : χ r = z)
include hxy hxz hyz h0 h1 hS1 hr2 hr

omit hxy hxz hyz h0 h1 hS1 hr in
lemma sparse_val : val {0, 1, r} = 3 + 2 ^ r := by
  rw [val, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
  simp only [Finset.sum_singleton, pow_zero, pow_one]; ring

omit hxy hxz hyz h0 h1 hS1 hr2 hr in
lemma sparse_carry (R : RepData χ (val {0, 1, r})) :
    Carry χ (fun b => val {0, 1, r} / 2 ^ b % 2) R.m R.d R.c ∧
    (fun b => val ({0, 1, r} : Finset ℕ) / 2 ^ b % 2) 0 = 1 ∧
    (fun b => val ({0, 1, r} : Finset ℕ) / 2 ^ b % 2) 1 = 1 ∧
    (fun b => val ({0, 1, r} : Finset ℕ) / 2 ^ b % 2) r = 1 ∧
    ∀ b, b ≠ 0 → b ≠ 1 → b ≠ r → (fun b => val ({0, 1, r} : Finset ℕ) / 2 ^ b % 2) b = 0 := by
  refine ⟨R.carry, ?_, ?_, ?_, ?_⟩ <;> simp only [bit_val, ind]
  · simp
  · simp
  · simp
  · intro b h0 h1 hr; simp [h0, h1, hr]

/-- **Proposition D2.** Every representation of `3 + 2 ^ r` contains `1`. -/
theorem forced_D2 {e₁ e₂ e₃ : ℕ} (h₁ : e₁ ∈ A χ) (h₂ : e₂ ∈ A χ) (h₃ : e₃ ∈ A χ)
    (hs : e₁ + e₂ + e₃ = 3 + 2 ^ r) : e₁ = 1 ∨ e₂ = 1 ∨ e₃ = 1 := by
  rw [← sparse_val hr2] at hs
  obtain ⟨R, v₁, v₂, v₃⟩ := repData_of h₁ h₂ h₃ hs
  obtain ⟨h, hN0, hN1, hNr, hNo⟩ :=
    sparse_carry R
  obtain ⟨-, -, mx, -, -, -, xz⟩ := h.sp_common hxy hxz hyz h0 h1 hS1 hr2 hr hN0 hN1 hNr hNo
  rw [← v₁, ← v₂, ← v₃]
  refine R.exists_summand mx (· = 1) (fun F hne hcol hd => ?_)
  have : F = {0} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun b hb => ?_⟩
    · obtain ⟨b, hb⟩ := hne
      have hb0 : b = 0 := by
        by_contra hb0
        have hb1 : b ≠ 1 := fun e => by rw [← e, hcol b hb] at h1; exact hxz h1
        have := xz b (by omega) (hcol b hb); have := hd b hb; omega
      exact hb0 ▸ hb
    · by_contra hb0
      have hb1 : b ≠ 1 := fun e => by rw [← e, hcol b hb] at h1; exact hxz h1
      have := xz b (by omega) (hcol b hb); have := hd b hb; omega
  rw [this, val_singleton]; rfl

/-- **Proposition D4.** If also `r - 1 ∉ W_z`, every representation of `3 + 2 ^ r` contains `2`. -/
theorem forced_D4 (hr1 : χ (r - 1) ≠ z) {e₁ e₂ e₃ : ℕ} (h₁ : e₁ ∈ A χ) (h₂ : e₂ ∈ A χ)
    (h₃ : e₃ ∈ A χ) (hs : e₁ + e₂ + e₃ = 3 + 2 ^ r) : e₁ = 2 ∨ e₂ = 2 ∨ e₃ = 2 := by
  rw [← sparse_val hr2] at hs
  obtain ⟨R, v₁, v₂, v₃⟩ := repData_of h₁ h₂ h₃ hs
  obtain ⟨h, hN0, hN1, hNr, hNo⟩ :=
    sparse_carry R
  have hdN := h.sp_noCarry hxy hxz hyz h0 h1 hS1 hr2 hr hN0 hN1 hNr hNo hr1
  simp only [bit_val] at hdN
  have sub : ∀ F : Finset ℕ, (F = R.F₁ ∨ F = R.F₂ ∨ F = R.F₃) → F ⊆ ({0, 1, r} : Finset ℕ) := by
    rintro F hF b hb
    have := hdN b
    simp only [RepData.d, ind] at this
    by_contra hbT
    rcases hF with rfl | rfl | rfl <;> simp [hb, hbT] at this
  have hTc : ({0, 1, r} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega)]
    simp
  have hsum : ∑ b ∈ ({0, 1, r} : Finset ℕ), R.d b = 3 := by
    rw [← hTc, ← sum_ind (subset_refl _)]; exact Finset.sum_congr rfl (fun b _ => hdN b)
  simp only [RepData.d, Finset.sum_add_distrib, sum_ind (sub _ (Or.inl rfl)),
    sum_ind (sub _ (Or.inr (Or.inl rfl))), sum_ind (sub _ (Or.inr (Or.inr rfl)))] at hsum
  have c₁ := R.ne₁.card_pos; have c₂ := R.ne₂.card_pos; have c₃ := R.ne₃.card_pos
  have one : ∀ F : Finset ℕ, F.card = 1 → 1 ∈ F → val F = 2 := fun F hF h1F => by
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hF
    rw [← Finset.mem_singleton.mp h1F, val_singleton]; rfl
  have d1 := hdN 1
  simp only [RepData.d, ind] at d1
  rw [← v₁, ← v₂, ← v₃]
  by_cases m1 : 1 ∈ R.F₁
  · exact Or.inl (one _ (by omega) m1)
  by_cases m2 : 1 ∈ R.F₂
  · exact Or.inr (Or.inl (one _ (by omega) m2))
  by_cases m3 : 1 ∈ R.F₃
  · exact Or.inr (Or.inr (one _ (by omega) m3))
  simp [m1, m2, m3] at d1

end concrete

end NathansonOrder3

#print axioms NathansonOrder3.forced_D2
#print axioms NathansonOrder3.forced_D4
