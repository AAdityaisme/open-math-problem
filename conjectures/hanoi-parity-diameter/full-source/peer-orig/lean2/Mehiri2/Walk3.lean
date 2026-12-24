/-
  Constrained three-peg walks (extraction.md Section 2) and the soundness interface of the value types.
  Configurations are `List (Fin 3)`, largest disc first; moves are `Step al3` of the existing development.
-/
import Mehiri2.Comp

namespace Mehiri

/-- `E_p^δ` holds at `u`: no disc except possibly the `δ` largest ones is on peg `p`. -/
def Ev.Sat (e : Ev) (u : List (Fin 3)) : Prop := e.p ∉ u.drop e.δ

/-- `EW u es v L`: a walk of `L` moves from `u` to `v` passing, in order, configurations satisfying the
events `es` (several events may hold at the same configuration). -/
inductive EW : List (Fin 3) → List Ev → List (Fin 3) → ℕ → Prop
  | nil (u : List (Fin 3)) : EW u [] u 0
  | ev {u : List (Fin 3)} {e : Ev} {es : List Ev} {v : List (Fin 3)} {L : ℕ} :
      e.Sat u → EW u es v L → EW u (e :: es) v L
  | step {u u' : List (Fin 3)} {es : List Ev} {v : List (Fin 3)} {L : ℕ} :
      Step al3 u u' → EW u' es v L → EW u es v (L + 1)

/-- Soundness of the operations of a value type for a valuation `ev`. -/
structure NumOK {V : Type} (N : Num V) (ev : V → ℚ) : Prop where
  zero : ev N.zero = 0
  nat : ∀ n, ev (N.nat n) = n
  add : ∀ a b, ev (N.add a b) = ev a + ev b
  le : ∀ a b, N.le a b = true → ev a ≤ ev b
  meet_left : ∀ a b, ev (N.meet a b) ≤ ev a
  meet_right : ∀ a b, ev (N.meet a b) ≤ ev b

/-- an oracle bounds walks between towers of height `H - d` (for depths `d ≤ H`) -/
def OrcOK {V : Type} (ev : V → ℚ) (orc : Orc V) (H : ℕ) : Prop :=
  ∀ d a es b L, d ≤ H → EW (rep (H - d) a) es (rep (H - d) b) L → ev (orc d a es b) ≤ L

/-- a tower table bounds the walks of height `h` with the events `altList a r` -/
def TwOK {V : Type} (ev : V → ℚ) (N : Num V) (tab : TwTab V) (h : ℕ) : Prop :=
  ∀ a b r L, EW (rep h a) (altList a r) (rep h b) L → ev (twGet N tab a b r) ≤ L

end Mehiri
