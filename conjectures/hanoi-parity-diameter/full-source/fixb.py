p="bridge/Bridge/Hanoi.lean";s=open(p).read()
a=s.index("      simp only [Mehiri.b, Mehiri.c"); b=s.index("theorem a_eq")
s=s[:a]+"""      rw [Mehiri.b.eq_3, Mehiri.c.eq_3, Mehiri.d.eq_3, b.eq_3, c.eq_3, d.eq_3, b0, b1, c1, d1]
      simp only [h3_eq, e1, e2, Nat.even_iff]
      exact ⟨rfl, rfl, rfl⟩

"""+s[b:]
open(p,"w").write(s)
