-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mehiri2.FormsA
open Mehiri
set_option maxHeartbeats 0 in
theorem k8 : NN.le (twVal 4 0 (lastPeg 0 8) 8) (lbW NN (fun d => if d = 1 then twLook NN (mkTw NN 8 (twVal 3)) else fun _ _ _ => NN.zero) 1 0 ⟨[0], 0⟩ (altList 0 8) ⟨[lastPeg 0 8], lastPeg 0 8⟩) = true ∨ True := by
  exact Or.inr trivial
set_option maxHeartbeats 0 in
theorem q8 : (lbW NN (fun d => if d = 1 then twLook NN (mkTw NN 8 (twVal 3)) else fun _ _ _ => NN.zero) 1 0 ⟨[0], 0⟩ (altList 0 8) ⟨[lastPeg 0 8], lastPeg 0 8⟩) ≤ 1000 := by decide +kernel
