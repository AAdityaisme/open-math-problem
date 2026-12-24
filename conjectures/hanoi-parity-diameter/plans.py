# Finite plan search for the induction step k -> k+3. Node = (x,y,r,q,t): small discs of class r / class q, then discs k,k+1,k+2.
# Edge costs as forms (nA,nB,n1): A' = 2^(k/2)-1 (move x-class, needs y=H), B' = 2^((k+1)/2)-1 (move y-class, needs x=H), 1 (single disc).
from itertools import product
from collections import deque
L,R,H=0,1,2; PG=(L,R,H); N="LRH"
def ok(same,a,b): return not(a==b and (same or a!=H))
def nbrs(u):
    x,y,r,q,t=u
    if y==H:
        for p in PG:
            if p!=x: yield (p,y,r,q,t),(1,0,0)
    if x==H:
        for p in PG:
            if p!=y: yield (x,p,r,q,t),(0,1,0)
    for p in PG:
        if p!=r and all(ok(True,x,z) and ok(False,y,z) for z in (r,p)): yield (x,y,p,q,t),(0,0,1)
        if p!=q and all(ok(False,x,z) and ok(True,y,z) and ok(False,r,z) for z in (q,p)): yield (x,y,r,p,t),(0,0,1)
        if p!=t and all(ok(True,x,z) and ok(False,y,z) and ok(True,r,z) and ok(False,q,z) for z in (t,p)): yield (x,y,r,q,p),(0,0,1)
def fits(c,cap):   # c <= cap for all A' <= B' <= 2A'+1
    (a,b,g),(ca,cb,cg)=c,cap
    if b<=cb: return a<=ca+(cb-b) and g<=cg
    e=b-cb; return a+2*e<=ca and g+e<=cg
def search(starts,goal,cap):
    # Pareto BFS; starts = [node]
    seen={};Q=deque()
    for s in starts: seen[s]=[(0,0,0)];Q.append((s,(0,0,0),(s,)))
    best=None
    while Q:
        u,c,path=Q.popleft()
        if u==goal:
            if fits(c,cap): return path,c
            continue
        for v,d in nbrs(u):
            e=tuple(i+j for i,j in zip(c,d))
            if e[0]>8 or e[1]>5 or e[2]>9: continue
            if any(all(f[i]<=e[i] for i in range(3)) for f in seen.get(v,[])): continue
            seen.setdefault(v,[]).append(e);Q.append((v,e,path+(v,)))
    return None
if __name__=="__main__":
    bad=0;tab={}
    for r,q,t,y in product(PG,repeat=4):
        goal=(y,H,y,H,y)
        for ent,starts,cap in ((2,[(H,z,H,z,t) for z in PG],(2,0,2)),(1,[(z,H,z,q,t) for z in PG],(2,1,3)),(0,[(H,z,r,q,t) for z in PG],(3,2,4))):
            f=search(starts,goal,cap)
            if f: tab[r,q,t,y]=(ent,)+f;break
        else: bad+=1;print("FAIL r,q,t,y =",N[r],N[q],N[t],N[y])
    print("cases",len(tab),"fail",bad)
    from collections import Counter
    print(Counter(v[0] for v in tab.values()),"max len",max(len(v[1]) for v in tab.values()))
    import pickle;pickle.dump(tab,open("tab.pkl","wb"))
    # side lemma: q=H to X=(p',H,p',p',t)
    for p in (L,R):
        o=1-p
        for t in (p,H):
            for r in PG:
                f=search([(H,z,r,H,t) for z in PG],(o,H,o,o,t),(1,2,3));print("U",N[p],N[t],N[r],f and (["".join(N[i] for i in w) for w in f[0]],f[1]))
