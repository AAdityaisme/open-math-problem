-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Erdos881Five.Statement
open Filter
theorem my_check5 (k : ℕ) (hk : 5 ≤ k) : ∃ A : Set ℕ, 0 ∈ A ∧
    (∀ᶠ n in atTop, ∃ f : Fin k → ℕ, (∀ i, f i ∈ A) ∧ ∑ i, f i = n) ∧
    (∀ B : Set ℕ, B ⊆ A → B.Infinite →
      ¬ ∀ᶠ n in atTop, ∃ f : Fin k → ℕ, (∀ i, f i ∈ A \ B) ∧ ∑ i, f i = n) ∧
    (∀ B : Set ℕ, B ⊆ A → B.Infinite →
      ¬ ∀ᶠ n in atTop, ∃ f : Fin (k + 1) → ℕ, (∀ i, f i ∈ A \ B) ∧ ∑ i, f i = n) := by
  obtain ⟨A, h0, ⟨hb, hmin⟩, hB⟩ := Erdos881Low.erdos_881_counterexample_ge_five k hk
  exact ⟨A, h0, hb, fun B hBA hB' => hmin hBA hB', hB⟩
#print axioms my_check5
#print axioms Erdos881Low.erdos_881_counterexample_ge_five
