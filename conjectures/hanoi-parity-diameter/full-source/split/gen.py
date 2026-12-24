# one theorem per unit; files group units, one assembly file per run. usage: gen.py RUN... (I4..I13, S0..S5)
import sys,os
P=os.path.dirname(os.path.abspath(__file__))+"/Split/"
def units():
    yield "uR",()
    for i in range(2):
        for j in range(4):
            for u in("u3","u4","u6"): yield u,(i,j)
    for i in range(4):
        for j in range(4): yield "u8",(i,j)
    for j in range(4): yield "uA",(j,)
    for i in range(2):
        for j in range(4):
            for k in range(4): yield "u2",(i,j,k)
def args(run):
    k=int(run[1:])
    if run[0]=="I": return f"(instN {k}) {k} tblInt{k-1} tblInt{k}"
    return f"(instS ({14+k%2} % 2)) {14+k%2} (prevSym {k}) (tblSym {k})"
for run in sys.argv[1:]:
    A=args(run);U=list(units());imp="import Split.Basic\nimport Mehiri2."+("IntInst\nimport Mehiri2.DataInt" if run[0]=="I" else "SymInst")
    parts=[U[:45],U[45:61],U[61:]]
    for n,p in enumerate(parts):
        L=[imp,"namespace Mehiri"]
        for u,ix in p:
            nm=f"{run}_{u}"+"".join("_%d"%i for i in ix)
            L+=["set_option maxHeartbeats 0 in",f"theorem {nm} : {u} {A} {' '.join(map(str,ix))} = true := by decide +kernel"]
        open(P+f"{run}p{n}.lean","w").write("\n".join(L+["end Mehiri",""]))
    def h(u,lens):
        def rec(pre,ls):
            if not ls: return f"{run}_{u}"+"".join("_%d"%i for i in pre)
            v="ijk"[len(pre)]
            return "(by intro "+v+" h"+v+"; interval_cases "+v+"; exacts ["+", ".join(rec(pre+[t],ls[1:]) for t in range(ls[0]))+"])"
        return rec([],lens)
    chk=f"chkInt{run[1:]}" if run[0]=="I" else f"chkSym{run[1:]}"
    body=[f"import Split.{run}p{n}" for n in range(3)]+["import Mathlib.Tactic.IntervalCases","namespace Mehiri",f"theorem {chk} : checkStep {A} = true :=",f"  checkStep_of_split _ _ _ _ {run}_uR",
      "    "+h("u2",[2,4,4])]+["    "+h(u,[2,4]) for u in("u3","u4","u6")]+["    "+h("u8",[4,4]),"    "+h("uA",[4]),"end Mehiri",f"#print axioms Mehiri.{chk}",""]
    open(P+f"{run}.lean","w").write("\n".join(body))
