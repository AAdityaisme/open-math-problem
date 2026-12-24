import pickle
N="LRH"
tab=pickle.load(open("tab.pkl","rb"))
def nd(u): return "⟨"+", ".join("."+N[i] for i in u)+"⟩"
rows=[]
for (r,q,t,y),(ent,path,c) in sorted(tab.items()):
    rows.append(f"  | .{N[r]}, .{N[q]}, .{N[t]}, .{N[y]} => (.e{ent}, {nd(path[0])}, [{', '.join(nd(u) for u in path[1:])}])")
PLANS="\n".join(rows)
src=open("template.lean").read().replace("--PLANS--",PLANS)
open("/Users/aadi/code/conjectures-lean/Conj/HanoiParityDiameter.lean","w").write(src)
