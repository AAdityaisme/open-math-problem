p="peer-files/lean2/Mehiri2/Forms.lean";s=open(p).read()
i=s.index("theorem stepChk_spec"); j=s.index("    | exact absurd hk (by decide)\n")+len("    | exact absurd hk (by decide)\n")
keys=[(a,b,r) for a in range(3) for b in range(3) for r in range(9) if r==0 or (a in(0,2) and b==(a if r%2 else 2-a))]
new="""def stepKeys : List (Fin 3 × Fin 3 × ℕ) := ["""+", ".join(f"({a}, {b}, {r})" for a,b,r in keys)+"""]
theorem stepKeys_mem : ∀ a b : Fin 3, ∀ r < 9, twKey a b r = true → (a, b, r) ∈ stepKeys := by decide
theorem stepChk_spec (a b : Fin 3) (r : ℕ) (hk : twKey a b r = true) (hr : r ≤ 8) :
    (NF 5).le (twEnt 0 a b r) (stepLb a b r) = true := by
  have h := stepKeys_mem a b r (by omega) hk
  simp only [stepKeys, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with """+" | ".join(["⟨rfl, rfl, rfl⟩"]*len(keys))+"\n"+"".join(f"  · exact stepK_{a}_{b}_{r}\n" for a,b,r in keys)
open(p,"w").write(s[:i]+new+s[j:])
