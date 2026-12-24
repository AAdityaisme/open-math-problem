"""Independent check of A359997's claim: brute-force longest cycle (n <= 6), and for n <= 16 the
upper-bound injection and a glued cycle of length L(n)."""
from itertools import product
def lucas(n):
    a,b=2,1
    for _ in range(n): a,b=b,a+b
    return a
def step(a,b): return a==0 or b==0
def verts(n): return [x for x in product((0,1),repeat=n) if all(step(x[i],x[i+1]) for i in range(n-1))]
def succ(x): return [x[1:]+(b,) for b in (0,1) if step(x[-1],b)]
def longest(n):
    V=verts(n); idx={v:i for i,v in enumerate(V)}; adj=[[idx[y] for y in succ(v)] for v in V]; best=0
    for s in range(len(V)):
        st=[(s,1<<s,1)]
        while st:
            u,m,l=st.pop()
            for w in adj[u]:
                if w==s: best=max(best,l)
                elif w>s and not m>>w&1: st.append((w,m|1<<w,l+1))
    return best
def glued(n):
    C=[x for x in verts(n) if step(x[-1],x[0])]; s={x:x[1:]+x[:1] for x in C}
    comp={}
    for x in C:
        if x not in comp:
            y=x
            while y not in comp: comp[y]=x; y=s[y]
    def find(x):
        while comp[x]!=x: x=comp[x]
        return x
    for x in C:
        if x[0]==1:
            y=(0,)+x[1:]; a,b=find(x),find(y)
            if a!=b: s[x],s[y]=s[y],s[x]; comp[a]=b
    x=(0,)*n; seen=set()
    while x not in seen:
        seen.add(x); assert s[x] in succ(x); x=s[x]
    return len(seen),len(C)
for n in range(1,7):
    L=longest(n); assert L==(2 if n==1 else lucas(n)); print(n,'longest cycle',L)
for n in range(2,17):
    g,c=glued(n); assert g==c==lucas(n); print(n,'glued cycle',g)
