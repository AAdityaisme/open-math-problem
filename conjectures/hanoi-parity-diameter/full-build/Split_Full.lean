-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
diam(H̃_4^n) = A_n = a_n for every n ≥ 1 (arXiv:2510.22361v2, conj:diameter_equals_a_n), with no hypothesis.
Upper bound: Conj/HanoiParityDiameter.lean. Lower bound A_n ≥ a_n: `Mehiri.conjecture2`, by F. Norris
(github.com/12fn/mehiri-parity-hanoi, Apache-2.0, commit 7dbba48d), rebuilt here with split kernel checks.
-/
import Mehiri2.Main2
import Bridge.Hanoi

theorem HanoiParityDiameter.diameter_conjecture :
    ∀ n : ℕ, 1 ≤ n → (graph n).diam = A n ∧ A n = a n :=
  conjecture_of_mehiri Mehiri.conjecture2

#print axioms Mehiri.conjecture2
#print axioms HanoiParityDiameter.diameter_conjecture
