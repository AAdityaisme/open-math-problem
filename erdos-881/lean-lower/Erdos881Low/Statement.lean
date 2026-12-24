-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
module

public import Erdos881Low.Assembly

/-!
# Erdős Problem 881 for orders `k ≥ 6`: target statements and ResidueTrap reduction

This module proves the target theorems for `k ≥ 6` (`erdos_881_counterexample_ge_six` and
`residueTrap_ge_six`) and proves that `ResidueTrap k` (for `k ≥ 1`) implies the counterexample
statement in both the exact-sum and at-most-sum conventions.
-/

@[expose] public section

open Filter Set Erdos881 Erdos881No

namespace Erdos881Low

/-- The general-`k` residue-trap predicate (re-exported from `Erdos881No.ResidueTrap`). -/
abbrev ResidueTrap (k : ℕ) : Prop := Erdos881No.ResidueTrap k

/-- `n` is a sum of at most `h` elements of `X`. -/
def IsSumLe (h : ℕ) (X : Set ℕ) (n : ℕ) : Prop :=
  ∃ j ≤ h, IsSum j X n

/-- Lemma `lem:padding`: for `h ≥ 1`, at-most-`h`-fold sums in `X` equal exact `h`-fold sums
in `insert 0 X`. -/
theorem isSumLe_iff_isSum_insert_zero {h : ℕ} (_hh : 1 ≤ h) (X : Set ℕ) (n : ℕ) :
    IsSumLe h X n ↔ IsSum h (insert 0 X) n := by
  classical
  constructor
  · rintro ⟨j, hj, f, hf, rfl⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    subst hd
    refine ⟨Fin.append f (fun _ : Fin d => 0), fun i => ?_, ?_⟩
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · rw [Fin.append_left]; exact Set.mem_insert_of_mem 0 (hf a)
      · rw [Fin.append_right]; exact Set.mem_insert 0 X
    · rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right]
  · rintro ⟨f, hf, rfl⟩
    let J : Finset (Fin h) := Finset.univ.filter fun i => f i ≠ 0
    have hle : J.card ≤ h := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin h)
    refine ⟨J.card, hle, fun j => f ((J.orderEmbOfFin rfl) j), fun j => ?_, ?_⟩
    · have hm : J.orderEmbOfFin rfl j ∈ J := Finset.orderEmbOfFin_mem J rfl j
      have hne : f (J.orderEmbOfFin rfl j) ≠ 0 := (Finset.mem_filter.mp hm).2
      exact (hf _).resolve_left hne
    · have hsum_filter : ∑ i ∈ J, f i = ∑ i : Fin h, f i := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => f i ≠ 0) f]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i => ¬ f i ≠ 0), f i = 0 :=
          Finset.sum_eq_zero fun i hi => by
            simpa using (Finset.mem_filter.mp hi).2
        rw [hzero, add_zero]
      rw [← hsum_filter]
      refine Finset.sum_bij (fun j _ => J.orderEmbOfFin rfl j)
        (fun j _ => Finset.orderEmbOfFin_mem J rfl j)
        (fun j₁ _ j₂ _ h => (J.orderEmbOfFin rfl).injective h) ?_ (fun j _ => rfl)
      intro i hi
      obtain ⟨j, hj⟩ := (Finset.orderIsoOfFin J rfl).surjective ⟨i, hi⟩
      exact ⟨j, Finset.mem_univ j, congrArg Subtype.val hj⟩

/-- Corollary of `lem:padding`: if `0 ∈ X`, then `IsSumLe h X n ↔ IsSum h X n`. -/
theorem isSumLe_iff_isSum_of_zero_mem {h : ℕ} (hh : 1 ≤ h) {X : Set ℕ} (h0 : 0 ∈ X) (n : ℕ) :
    IsSumLe h X n ↔ IsSum h X n := by
  rw [isSumLe_iff_isSum_insert_zero hh X n, Set.insert_eq_of_mem h0]

/-- `ResidueTrap k` (for `k ≥ 1`) yields a counterexample to Erdős Problem #881 at order `k`. -/
theorem counterexample_of_residueTrap {k : ℕ} (_hk : 1 ≤ k) (hRT : ResidueTrap k) :
    ∃ A : Set ℕ, 0 ∈ A ∧ IsMinimalAsymptoticAddBasisOfOrder k A ∧
      ∀ B ⊆ A, B.Infinite → ¬ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1) := by
  obtain ⟨A, T, h0, hcov, t, ht, hpriv⟩ := hRT
  have hno : ∀ B ⊆ A, B.Infinite → ¬ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1) :=
    fun B hBA hB => Erdos881No.not_basis_of_private ht hpriv hBA hB
  exact ⟨A, h0, ⟨Filter.eventually_atTop.mpr ⟨T, fun n hn => hcov n hn⟩,
    fun B hBA hB hC => hno B hBA hB (hC.mono (Nat.le_succ k))⟩, hno⟩

/-! ### The counterexamples at every order at least six -/

/-- Existence of a residue-trap set of order `k` for every `k ≥ 6`. -/
theorem residueTrap_ge_six : ∀ k : ℕ, 6 ≤ k → ResidueTrap k := by
  intro k hk
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact residueTrap_of_five_le (by omega)

/-- Counterexample to Erdős Problem #881 for every order `k ≥ 6`. -/
theorem erdos_881_counterexample_ge_six :
    ∀ k : ℕ, 6 ≤ k →
      ∃ A : Set ℕ, 0 ∈ A ∧ IsMinimalAsymptoticAddBasisOfOrder k A ∧
        ∀ B ⊆ A, B.Infinite → ¬ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1) := by
  intro k hk
  exact counterexample_of_residueTrap (by omega) (residueTrap_ge_six k hk)

end Erdos881Low

end
