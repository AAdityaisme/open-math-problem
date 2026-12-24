p="template.lean";s=open(p).read()
def rep(a,b,cnt=1):
    global s
    assert s.count(a)==cnt,(a,s.count(a)); s=s.replace(a,b)
rep("""  | N1 | E | O | N2
  deriving DecidableEq, Fintype
""","""  | N1 | E | O | N2
  deriving DecidableEq
""")
rep("""  | L | R | H
  deriving DecidableEq, Fintype

open Pos
""","""  | L | R | H
  deriving DecidableEq

open Pos

instance : Fintype Pos := ⟨{L, R, H}, by intro x; cases x <;> simp⟩
""")
rep("      have i1 := b_step (k + 1)\n","      have i1 : b (k + 1) + h3 ((k + 1) / 2) + 1 ≤ b (k + 2) := b_step (k + 1)\n")
rep("      have i2 := b_step (k + 2)\n","      have i2 : b (k + 2) + h3 ((k + 2) / 2) + 1 ≤ b (k + 3) := b_step (k + 2)\n")
rep("  have i2 := b_step (k + 1)\n","  have i2 : b (k + 1) + h3 ((k + 1) / 2) + 1 ≤ b (k + 2) := b_step (k + 1)\n")
rep("""      [⟨opp p, opp p, opp p, H, s (k + 2)⟩] (0, 0, 1) = true ∨ s (k + 1) = H := by
    generalize s (k + 1) = q at *
    generalize s (k + 2) = t at *
    revert p q t; decide
""","""      [⟨opp p, opp p, opp p, H, s (k + 2)⟩] (0, 0, 1) = true ∨ s (k + 1) = H := by
    have key : ∀ p q t : Pos, p ≠ H → (q = H ∨ q = p) → good ⟨opp p, opp p, opp p, H, t⟩
        ⟨opp p, opp p, opp p, q, t⟩ [⟨opp p, opp p, opp p, H, t⟩] (0, 0, 1) = true ∨ q = H := by
      decide
    exact key _ _ _ hp hq
""")
rep("""    intro q; revert p q; decide
  have hne : p ≠ opp p := by revert p; decide
""","""    have key : ∀ p q : Pos, p ≠ H → q = H ∨ q = p ∨ q = opp p := by decide
    exact fun q => key p q hp
  have hne : p ≠ opp p := by
    have key : ∀ p : Pos, p ≠ H → p ≠ opp p := by decide
    exact key p hp
""")
s=s.replace("if_pos","ite_eq_left").replace("if_neg","ite_eq_right").replace("if_true","ite_true").replace("if_false","ite_false")
open(p,"w").write(s)
