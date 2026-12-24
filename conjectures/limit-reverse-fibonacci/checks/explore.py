from math import sqrt
phi=(1+sqrt(5))/2
a,b="1","2"
while len(b)<3_000_000: a,b=b,b+a
S=b
print(S[:20])
F=[1,2]
while F[-1]<10**8:F.append(F[-1]+F[-2])
def zeck(n):
    r=[]
    for f in reversed(F):
        if f<=n:r.append(f);n-=f
    return r
def run(s,e,cap):
    k=e-s;m=e;out=[m]
    while len(out)<cap:
        B=S[m-k:m+1];j=S.find(B,m-k+1)
        while j==0:j=S.find(B,j+1)
        if j<0:break
        m=j+k;k+=1;out.append(m)
    return out,S[m-k:m+1][::-1]
for (s,e) in ((0,0),(2,3),(0,1),(1,1),(1,2),(0,2),(0,4),(0,7),(3,9),(5,30)):
    o,R=run(s,e,500)
    d=[q-p for p,q in zip(o,o[1:])]
    print((s,e),len(d),'nonfib',[x for x in d if x not in F][:5],'last m',o[-1]); print('  m',o[:14]); print('  starts',[m-(e-s+i) for i,m in enumerate(o)][:30]); print('  d',d[:40]);
    # c: prefix sums p_j, floor(phi*j+c0)=p_j -> interval for c0 relative
    p=[0]
    for ch in R:p.append(p[-1]+int(ch))
    L=max(p[j]-phi*j for j in range(len(p)));H=min(p[j]+1-phi*j for j in range(len(p)))
    print('  c in',L,H, 'frac m*phi', (o[-1]*phi)%1)
