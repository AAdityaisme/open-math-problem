import re
M="peer-files/lean2/Mehiri2/"
T={int(m[0]):m[1] for m in re.findall(r"TAB(\d) (\[.*\])",open("blog/T.log").read())}
assert len(T)==5
src=open("peer-orig/lean2/Mehiri2/Forms.lean").read()
i=src.index("/-! ## Lemma E2: kernel checks -/"); tail=src[i:]
keys=[(a,b,r) for a in range(3) for b in range(3) for r in range(9) if r==0 or (a in(0,2) and b==(a if r%2 else 2-a))]
assert len(keys)==25
b=["import Mehiri2.FormsA","namespace Mehiri"]
for h in range(5): b.append(f"def twLit{h} : TwTab ℕ := {T[h]}")
b.append("set_option maxHeartbeats 0 in\ntheorem twLit0_eq : twTabRec NN 8 0 = twLit0 := by decide +kernel")
open(M+"FormsB.lean","w").write("\n".join(b+["end Mehiri",""]))
for h in range(4):
    open(M+f"FormsT{h}.lean","w").write(f"import Mehiri2.FormsB\nnamespace Mehiri\nset_option maxHeartbeats 0 in\ntheorem twLit{h+1}_step : twNext NN 8 twLit{h} = twLit{h+1} := by decide +kernel\nend Mehiri\n")
i0=tail.index("/-- the oracle of the induction step"); i1=tail.index("def stepChk : Bool"); 
open(M+"FormsS.lean","w").write("import Mehiri2.FormsA\nnamespace Mehiri\n"+tail[i0:i1]+"end Mehiri\n")
for n in range(5):
    L=["import Mehiri2.FormsS","namespace Mehiri"]
    for a,bb,r in keys[n::5]: L+=["set_option maxHeartbeats 0 in",f"theorem stepK_{a}_{bb}_{r} : (NF 5).le (twEnt 0 {a} {bb} {r}) (stepLb {a} {bb} {r}) = true := by decide +kernel"]
    open(M+f"FormsK{n}.lean","w").write("\n".join(L+["end Mehiri",""]))
spec0=tail.index("theorem stepChk_spec"); spec1=tail.index("theorem E2 "); mid=tail[spec0:spec1]
rest=tail[spec1:]
hdr="".join(f"import Mehiri2.FormsT{h}\n" for h in range(4))+"".join(f"import Mehiri2.FormsK{n}\n" for n in range(5))+"import Mathlib.Tactic.IntervalCases\nnamespace Mehiri\n"
eqs="".join(f"theorem twLit{h+1}_eq : twTabRec NN 8 {h+1} = twLit{h+1} := by\n  rw [twTabRec, twLit{h}_eq, twLit{h+1}_step]\n" for h in range(4))
eqs+="theorem twTabRec4 : twTabRec NN 8 4 = mkTw NN 8 (twVal 4) := by\n  rw [twLit4_eq]; decide +kernel\n"
spec="""theorem stepChk_spec (a b : Fin 3) (r : ℕ) (hk : twKey a b r = true) (hr : r ≤ 8) :
    (NF 5).le (twEnt 0 a b r) (stepLb a b r) = true := by
  fin_cases a <;> fin_cases b <;> interval_cases r <;>
    first
"""+"".join(f"    | exact stepK_{a}_{bb}_{r}\n" for a,bb,r in keys)+"    | exact absurd hk (by decide)\n"
j=mid.index("simpa [hk] using this")+len("simpa [hk] using this")
doc=mid[j:]
open(M+"Forms.lean","w").write(hdr+eqs+spec+doc+rest)
