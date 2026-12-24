import sys
F=[0,1]
while len(F)<60:F.append(F[-1]+F[-2])
# enumerate by palindromic Zeckendorf words: length L digits d_i weight F[i+2]
def greedy(n):
    r=[];i=2
    while F[i+1]<=n:i+=1
    for j in range(i,1,-1):
        if F[j]<=n:r.append(1);n-=F[j]
        else:r.append(0)
    while r and r[0]==0:r.pop(0)
    return r
def lazy(g):
    r=g[:];ch=True
    while ch:
        ch=False
        for i in range(len(r)-2):
            if r[i:i+3]==[1,0,0]:r[i:i+3]=[0,1,1];ch=True
    while r and r[0]==0:r.pop(0)
    return r
claim={F[2*k-1]-1 for k in range(1,28)}|{2*F[2*k-1]-4 for k in range(2,28)}
def halves(L):
    out=[]
    h=(L+1)//2
    def go(w):
        if len(w)==h:
            f=w+(w[::-1] if L%2==0 else w[-2::-1])
            if all(not(f[i]and f[i+1]) for i in range(L-1)):out.append(f)
            return
        for b in ((0,1) if w[-1]==0 else (0,)):go(w+[b])
    go([1]);return out
found={0}
LM=int(sys.argv[1])
for L in range(1,LM+1):
    for f in halves(L):
        l=lazy(f)
        assert 0 not in [l[i]+l[i+1] for i in range(len(l)-1)]
        if l==l[::-1]:found.add(sum(d*F[L-i+1] for i,d in enumerate(f)))
lim=F[LM+2]
c={x for x in claim if x<lim}
assert all(greedy(x)==greedy(x) for x in c)
print(lim,len(found),found==c,sorted(found^c)[:10])
