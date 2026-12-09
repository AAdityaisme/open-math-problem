/-
Copyright 2026 The crx-erdos-881 Authors.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Erdos881Five.Assembly
public import Erdos881Low.Statement

/-!
# Erdős Problem 881 for orders `k ≥ 5`

`ResidueTrap 5` comes from the `w = 4` construction of `order5-proof.tex` (`Erdos881Five`);
orders `k ≥ 6` come from `Erdos881Low.erdos_881_counterexample_ge_six`.
-/

@[expose] public section

open Erdos881

namespace Erdos881Low

/-- Counterexample to Erdős Problem #881 for every order `k ≥ 5`. -/
theorem erdos_881_counterexample_ge_five :
    ∀ k : ℕ, 5 ≤ k →
      ∃ A : Set ℕ, 0 ∈ A ∧ IsMinimalAsymptoticAddBasisOfOrder k A ∧
        ∀ B ⊆ A, B.Infinite → ¬ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1) := by
  intro k hk
  rcases Nat.eq_or_lt_of_le hk with rfl | hk6
  · exact counterexample_of_residueTrap (by omega) Five.residueTrap_five
  · exact erdos_881_counterexample_ge_six k hk6

end Erdos881Low

end
