p="template.lean";s=open(p).read()
i=s.index("/-- The state of a position function. -/"); j=s.index("/-- The position function of a state. -/")
s=s[:i]+"""theorem dec_ok (i : ℕ) (x : Pos) :
    (Even (i + 1) → dec i x ≠ Peg.O) ∧ (Odd (i + 1) → dec i x ≠ Peg.E) := by
  cases x
  · simp [dec]
  · simp [dec]
  · by_cases h : Even (i + 1)
    · simp [dec, h]
    · simp [dec, h]

/-- The state of a position function. -/
def toState (n : ℕ) (s : ℕ → Pos) : State n := ⟨fun i => dec i (s i), fun i => dec_ok i (s i)⟩

"""+s[j:]
s=s.replace("ENat.coe_ne_top","ENat.natCast_ne_top")
open(p,"w").write(s)
