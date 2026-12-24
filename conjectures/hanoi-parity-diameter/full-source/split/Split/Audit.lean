-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Split.Full
open HanoiParityDiameter
example : ∀ n : ℕ, 1 ≤ n → (graph n).diam = (graph n).dist (tower1 n) (tower2 n) ∧
    (graph n).dist (tower1 n) (tower2 n) = a n := diameter_conjecture
#check @diameter_conjecture
#print HanoiParityDiameter.State
#print HanoiParityDiameter.Adj
#print HanoiParityDiameter.A
#print axioms HanoiParityDiameter.diameter_conjecture
#print axioms Mehiri.conjecture2
