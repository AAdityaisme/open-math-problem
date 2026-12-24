-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Conj.NathansonOrder3Carry

/-!
# Nathanson order 3, minimal direction: the master lemma

Propositions C, D1, D3 and E of `RESULT.md` (sections 3.3–3.5) in one statement.

For `a = val F₀` of colour `i`, take `n = val (F₀ ∪ {b < M : χ b ≠ i})`: every position below `M`
of a colour other than `i` is a digit of `n`. The paper's sets `R` consist of such positions, so this
`n` has every digit those proofs use. Five hypotheses `H1`–`H5` (each says some position is not
preceded by a given colour) rule out the nine non-canonical types:

* `{j, j, k}`, `{j, k, k}` (missing `i`): (T3) at `min F₀`, no hypothesis needed;
* `{i, k, k}`: (T3) from any `j`-position; `{i, i, k}`: `H1`; symmetrically `H2`;
* `{i, i, i}`: `H3`; `{j, j, j}`: `H4`; `{k, k, k}`: `H5`.

The surviving type has three colours, so by (F4) its summand of colour `i` is `a`.
-/

namespace NathansonOrder3

open Finset

section abstract

variable {χ : ℕ → Fin 3} {N : ℕ → ℕ} {m : Fin 3 → ℕ} {d c : ℕ → ℕ}

namespace Carry

variable (h : Carry χ N m d c) {i j k : Fin 3} {M : ℕ}
include h

/-- Types missing the colour of `a`: (T3) at a digit of `a`. -/
lemma missing_i (two : ∀ col, m col ≤ 2) (hmi : m i = 0) {b₀ : ℕ} (hb₀ : χ b₀ = i)
    (hb₀N : N b₀ = 1) (hb₀M : b₀ < M) (hN : ∀ b < M, χ b ≠ i → N b = 1) : False := by
  have hc := h.t1 two (by rw [hb₀]; exact hmi) hb₀N
  refine h.descent2 two hc (fun q hq hm1 => Or.inl (hN q (by omega) (fun hqi => ?_)))
  rw [hqi] at hm1; omega

/-- Types `{i, k, k}` and `{i, i, k}` (missing `j`). -/
lemma missing_other (two : ∀ col, m col ≤ 2) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hmj : m j = 0) (hsum : m i + m j + m k = 3) (hN : ∀ b < M, χ b ≠ i → N b = 1)
    (hj : ∃ b < M, χ b = j)
    (H1 : ∃ b < M, χ b = j ∧ (Lead χ i b ∨ (N (b - 1) = 1 ∧ Lead χ i (b - 1)))) : False := by
  have cov := fun col => fin3_cover i j k col hij hik hjk
  have tj : ∀ b < M, χ b = j → c b = 1 := fun b hbM hbj =>
    h.t1 two (by rw [hbj]; exact hmj) (hN b hbM (by rw [hbj]; exact hij.symm))
  rcases (show (m i = 1 ∧ m k = 2) ∨ (m i = 2 ∧ m k = 1) by
      have := two i; have := two k; omega) with ⟨hi1, -⟩ | ⟨-, hk1⟩
  · obtain ⟨b, hbM, hbj⟩ := hj
    refine h.descent2 two (tj b hbM hbj) (fun q hq hm1 => ?_)
    rcases cov (χ q) with e | e | e
    · right; rw [e, hi1]
    · rw [e, hmj] at hm1; omega
    · left; exact hN q (by omega) (by rw [e]; exact hik.symm)
  · obtain ⟨b, hbM, hbj, hL⟩ := H1
    have kill : ∀ q, q ≤ b → c q = 1 → Lead χ i q → False := by
      intro q hqb hcq hL
      rcases hL with h0 | hne
      · subst h0; rw [h.c0] at hcq; omega
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by
          rcases Nat.eq_zero_or_pos q with h0 | h0
          · subst h0; rw [h.c0] at hcq; omega
          · omega⟩
        simp only [Nat.add_sub_cancel] at hne
        have hu := h.up two hcq
        rcases cov (χ q') with e | e | e
        · exact hne e
        · rw [e, hmj] at hu; omega
        · have := (h.stepM two hcq (by rw [e, hk1])).2
          have := hN q' (by omega) (by rw [e]; exact hik.symm); omega
    have hc := tj b hbM hbj
    rcases hL with hL | ⟨hN1, hL⟩
    · exact kill b le_rfl hc hL
    · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by
        rcases Nat.eq_zero_or_pos b with h0 | h0
        · subst h0; rw [h.c0] at hc; omega
        · omega⟩
      simp only [Nat.add_sub_cancel] at hN1 hL
      exact kill b' (by omega) (h.stepN two hc hN1).1 hL

/-- One-colour type `{col, col, col}`, from a digit `b ∉ W_col` not preceded by `col`, when all
`col`-positions below `M` are digits or `b - 1` is one. -/
lemma mono_kill {col : Fin 3} (h3 : m col = 3) {b : ℕ} (hb : χ b ≠ col) (hbN : N b = 1)
    (hL : Lead χ col b)
    (hbelow : N (b - 1) = 1 ∨ ∀ q < b - 1, χ q = col → N q = 1) : False := by
  have hc := h.o1 h3 hb hbN
  rcases hL with h0 | hne
  · subst h0; rw [h.c0] at hc; omega
  · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · subst h0; rw [h.c0] at hc; omega
      · omega⟩
    simp only [Nat.add_sub_cancel] at hne hbelow
    have h2 := h.o2 h3 hc hne
    rcases hbelow with hb' | hall
    · omega
    · exact h.odesc h3 h2.1 hall

theorem master (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {b₀ : ℕ} (hb₀ : χ b₀ = i)
    (hb₀N : N b₀ = 1) (hb₀M : b₀ < M) (hN : ∀ b < M, χ b ≠ i → N b = 1)
    (hj : ∃ b < M, χ b = j) (hk : ∃ b < M, χ b = k)
    (H1 : ∃ b < M, χ b = j ∧ (Lead χ i b ∨ (N (b - 1) = 1 ∧ Lead χ i (b - 1))))
    (H2 : ∃ b < M, χ b = k ∧ (Lead χ i b ∨ (N (b - 1) = 1 ∧ Lead χ i (b - 1))))
    (H3 : ∃ b < M, χ b ≠ i ∧ Lead χ i b)
    (H4 : ∃ b < M, (χ b = k ∨ (χ b = i ∧ N b = 1)) ∧ Lead χ j b)
    (H5 : ∃ b < M, (χ b = j ∨ (χ b = i ∧ N b = 1)) ∧ Lead χ k b) :
    m i = 1 ∧ m j = 1 ∧ m k = 1 := by
  have cov := fun col => fin3_cover i j k col hij hik hjk
  have hsum := (fin3_sum m i j k hij hik hjk).trans h.msum
  have hNlt : ∀ b < M, ∀ q < b, χ q ≠ i → N q = 1 := fun b hb q hq => hN q (by omega)
  by_cases mi3 : m i = 3
  · obtain ⟨b, hbM, hbi, hL⟩ := H3
    refine (h.mono_kill mi3 hbi (hN b hbM hbi) hL ?_).elim
    rcases hL with h0 | h0
    · exact Or.inr fun q hq => by omega
    · exact Or.inl (hN (b - 1) (by omega) h0)
  by_cases mj3 : m j = 3
  · obtain ⟨b, hbM, hb, hL⟩ := H4
    have hbj : χ b ≠ j := by rcases hb with e | ⟨e, -⟩ <;> rw [e] <;> [exact hjk.symm; exact hij]
    have hbN : N b = 1 := by
      rcases hb with e | ⟨-, e⟩
      · exact hN b hbM (by rw [e]; exact hik.symm)
      · exact e
    exact (h.mono_kill mj3 hbj hbN hL (Or.inr fun q hq e =>
      hN q (by omega) (by rw [e]; exact hij.symm))).elim
  by_cases mk3 : m k = 3
  · obtain ⟨b, hbM, hb, hL⟩ := H5
    have hbk : χ b ≠ k := by rcases hb with e | ⟨e, -⟩ <;> rw [e] <;> [exact hjk; exact hik]
    have hbN : N b = 1 := by
      rcases hb with e | ⟨-, e⟩
      · exact hN b hbM (by rw [e]; exact hij.symm)
      · exact e
    exact (h.mono_kill mk3 hbk hbN hL (Or.inr fun q hq e =>
      hN q (by omega) (by rw [e]; exact hik.symm))).elim
  have two : ∀ col, m col ≤ 2 := fun col => by
    rcases cov col with e | e | e <;> rw [e] <;> omega
  by_cases mi0 : m i = 0
  · exact (h.missing_i two mi0 hb₀ hb₀N hb₀M hN).elim
  by_cases mj0 : m j = 0
  · exact (h.missing_other two hij hik hjk mj0 hsum hN hj H1).elim
  by_cases mk0 : m k = 0
  · exact (h.missing_other two hik hij hjk.symm mk0 (by omega) hN hk H2).elim
  omega

end Carry

end abstract

/-! ### The concrete statement -/

/-- The summand of colour `i` in a three-colour representation of `val S` is `F₀`. -/
lemma pick {χ : ℕ → Fin 3} {i kF kG kH : Fin 3} {F G H F₀ S : Finset ℕ}
    (colF : ∀ b ∈ F, χ b = kF) (colG : ∀ b ∈ G, χ b = kG) (colH : ∀ b ∈ H, χ b = kH)
    (hkF : kF = i) (hkG : kG ≠ i) (hkH : kH ≠ i)
    (hd : ∀ b, ind F b + ind G b + ind H b = ind S b) (hS : ∀ b, χ b = i → (b ∈ S ↔ b ∈ F₀))
    (hF₀ : ∀ b ∈ F₀, χ b = i) : F = F₀ := by
  apply finset_eq_of_ind
  intro b
  by_cases hb : χ b = i
  · have hG : ind G b = 0 := by
      unfold ind; split_ifs with hm
      · exact absurd ((colG b hm).symm.trans hb) hkG
      · rfl
    have hH : ind H b = 0 := by
      unfold ind; split_ifs with hm
      · exact absurd ((colH b hm).symm.trans hb) hkH
      · rfl
    have := hd b
    have hSF : ind S b = ind F₀ b := by unfold ind; simp [hS b hb]
    omega
  · have hF : ind F b = 0 := by
      unfold ind; split_ifs with hm
      · exact absurd ((colF b hm).trans hkF) hb
      · rfl
    have hF0 : ind F₀ b = 0 := by
      unfold ind; split_ifs with hm
      · exact absurd (hF₀ b hm) hb
      · rfl
    rw [hF, hF0]

/-- The full set of digits: `F₀` and every position below `M` not of colour `i`. -/
def fullSet (χ : ℕ → Fin 3) (i : Fin 3) (F₀ : Finset ℕ) (M : ℕ) : Finset ℕ :=
  F₀ ∪ (range M).filter (fun b => χ b ≠ i)

lemma mem_fullSet {χ : ℕ → Fin 3} {i : Fin 3} {F₀ : Finset ℕ} {M b : ℕ} :
    b ∈ fullSet χ i F₀ M ↔ b ∈ F₀ ∨ (b < M ∧ χ b ≠ i) := by
  simp [fullSet]

/-- **Propositions C, D1, D3, E.** Under `H1`–`H5`, every representation of
`val (fullSet χ i F₀ M)` by three elements of `A χ` contains `val F₀`. -/
theorem contains_of_full {χ : ℕ → Fin 3} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {F₀ : Finset ℕ} (hne : F₀.Nonempty) (hF₀ : ∀ b ∈ F₀, χ b = i) {M : ℕ}
    (hM : ∀ b ∈ F₀, b < M) (hj : ∃ b < M, χ b = j) (hk : ∃ b < M, χ b = k)
    (H1 : ∃ b < M, χ b = j ∧ (Lead χ i b ∨ (b - 1 ∈ F₀ ∧ Lead χ i (b - 1))))
    (H2 : ∃ b < M, χ b = k ∧ (Lead χ i b ∨ (b - 1 ∈ F₀ ∧ Lead χ i (b - 1))))
    (H3 : ∃ b < M, χ b ≠ i ∧ Lead χ i b)
    (H4 : ∃ b < M, (χ b = k ∨ b ∈ F₀) ∧ Lead χ j b)
    (H5 : ∃ b < M, (χ b = j ∨ b ∈ F₀) ∧ Lead χ k b)
    {e₁ e₂ e₃ : ℕ} (h₁ : e₁ ∈ A χ) (h₂ : e₂ ∈ A χ) (h₃ : e₃ ∈ A χ)
    (hs : e₁ + e₂ + e₃ = val (fullSet χ i F₀ M)) :
    e₁ = val F₀ ∨ e₂ = val F₀ ∨ e₃ = val F₀ := by
  set S := fullSet χ i F₀ M with hSdef
  obtain ⟨R, v₁, v₂, v₃⟩ := repData_of h₁ h₂ h₃ hs
  have h := R.carry
  have hNS : ∀ b, val S / 2 ^ b % 2 = ind S b := fun b => bit_val S b
  have hN1 : ∀ b, b ∈ S → val S / 2 ^ b % 2 = 1 := fun b hb => by
    rw [hNS]; simp [ind, hb]
  have hN : ∀ b < M, χ b ≠ i → val S / 2 ^ b % 2 = 1 := fun b hb hbi =>
    hN1 b (mem_fullSet.mpr (Or.inr ⟨hb, hbi⟩))
  have hF₀N : ∀ b ∈ F₀, val S / 2 ^ b % 2 = 1 := fun b hb => hN1 b (mem_fullSet.mpr (Or.inl hb))
  obtain ⟨b₀, hb₀⟩ := hne
  have conv : ∀ X : Fin 3, ∀ b, (b - 1 ∈ F₀ ∧ Lead χ X (b - 1)) →
      (val S / 2 ^ (b - 1) % 2 = 1 ∧ Lead χ X (b - 1)) := fun X b ⟨hb, hL⟩ => ⟨hF₀N _ hb, hL⟩
  have conv4 : ∀ X Y : Fin 3, ∀ b, (χ b = X ∨ b ∈ F₀) →
      (χ b = X ∨ (χ b = i ∧ val S / 2 ^ b % 2 = 1)) := fun X Y b hb => by
    rcases hb with e | hb
    · exact Or.inl e
    · exact Or.inr ⟨hF₀ b hb, hF₀N b hb⟩
  obtain ⟨b1, hb1M, hb1j, hL1⟩ := H1
  obtain ⟨b2, hb2M, hb2k, hL2⟩ := H2
  obtain ⟨b4, hb4M, hb4, hL4⟩ := H4
  obtain ⟨b5, hb5M, hb5, hL5⟩ := H5
  have hm := h.master hij hik hjk (hF₀ b₀ hb₀) (hF₀N b₀ hb₀) (hM b₀ hb₀) hN hj hk
    ⟨b1, hb1M, hb1j, hL1.imp id (conv i b1)⟩ ⟨b2, hb2M, hb2k, hL2.imp id (conv i b2)⟩ H3
    ⟨b4, hb4M, conv4 k j b4 hb4, hL4⟩ ⟨b5, hb5M, conv4 j k b5 hb5, hL5⟩
  have cov := fun col => fin3_cover i j k col hij hik hjk
  have hm1 : ∀ col, R.m col ≤ 1 := fun col => by
    rcases cov col with e | e | e <;> rw [e] <;> omega
  have hd : ∀ b, ind R.F₁ b + ind R.F₂ b + ind R.F₃ b = ind S b := fun b => by
    have := (h.canon hm1 b).2
    simp only [RepData.d] at this
    rw [this, hNS]
  have hSi : ∀ b, χ b = i → (b ∈ S ↔ b ∈ F₀) := fun b hb => by
    rw [mem_fullSet]; constructor
    · rintro (h | ⟨-, h⟩)
      · exact h
      · exact absurd hb h
    · exact Or.inl
  have hmi := hm.1
  simp only [RepData.m] at hmi
  by_cases e1 : R.k₁ = i
  · have e2 : R.k₂ ≠ i := by intro e; simp [e1, e] at hmi; omega
    have e3 : R.k₃ ≠ i := by intro e; simp [e1, e] at hmi
    left; rw [← v₁, pick R.col₁ R.col₂ R.col₃ e1 e2 e3 hd hSi hF₀]
  by_cases e2 : R.k₂ = i
  · have e3 : R.k₃ ≠ i := by intro e; simp [e1, e2, e] at hmi
    right; left
    rw [← v₂, pick R.col₂ R.col₁ R.col₃ e2 e1 e3 (fun b => by have := hd b; omega) hSi hF₀]
  · have e3 : R.k₃ = i := by by_contra e; simp [e1, e2, e] at hmi
    right; right
    rw [← v₃, pick R.col₃ R.col₁ R.col₂ e3 e1 e2 (fun b => by have := hd b; omega) hSi hF₀]

end NathansonOrder3

#print axioms NathansonOrder3.contains_of_full
