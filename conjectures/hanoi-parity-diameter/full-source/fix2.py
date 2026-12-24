p="template.lean";s=open(p).read()
def rep(a,b,cnt=1):
    global s
    assert s.count(a)==cnt,(a,s.count(a)); s=s.replace(a,b)
rep("      have h3 := good_sound h2 k s\n","      have hg := good_sound h2 k s\n")
rep("        refine (h.trans h3).mono ?_\n","        refine (h.trans hg).mono ?_\n",3)
i=s.index("  unfold Free sm\n  cases x <;> cases y"); j=s.index("/-- The state of a position function. -/")
s=s[:i]+"""  intro h hF
  apply hF
  cases x <;> cases y
  case H.H =>
    refine ⟨rfl, Or.inr ?_⟩
    simp only [dec] at h
    simp only [sm, beq_iff_eq]
    by_cases h1 : Even (i + 1) <;> by_cases h2 : Even (j + 1) <;> simp [h1, h2] at h <;>
      simp only [Nat.even_iff] at h1 h2 <;> omega
  all_goals first
    | exact ⟨rfl, Or.inl (by decide)⟩
    | (exfalso; simp only [dec] at h; first | (exact absurd h (by decide)) | (split_ifs at h))

"""+s[j:]
rep("""  ⟨fun i => dec i (s i), fun i => by
    cases s i <;> simp [dec] <;> split_ifs <;> simp_all⟩
""","""  ⟨fun i => dec i (s i), fun i => by
    generalize s i = x
    cases x
    · simp [dec]
    · simp [dec]
    · by_cases h : Even (i.val + 1)
      · simp [dec, h]
      · simp [dec, h]⟩
""")
s=s.replace("ENat.toNat_le_of_le_coe","ENat.toNat_le_of_le_natCast")
open(p,"w").write(s)
