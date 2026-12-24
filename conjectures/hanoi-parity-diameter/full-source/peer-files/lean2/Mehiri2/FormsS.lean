import Mehiri2.FormsA
namespace Mehiri
/-- the oracle of the induction step: towers one disc lower are evaluated by `twForm (-1)` -/
def stepOrc : Orc Form := fun d => if d = 1 then twLook (NF 5) (twForm (-1)) else fun _ _ _ => (NF 5).zero

def stepLb (a b : Fin 3) (r : ℕ) : Form := lbW (NF 5) stepOrc 1 0 ⟨[a], a⟩ (altList a r) ⟨[b], b⟩

end Mehiri
