# literal greedy: least positive a(n) such that no consecutive block ending at n has sum k^2+k+1
import math
def forb(s):
    if s<3: return False
    k=(math.isqrt(4*s-3)-1)//2
    return k>=1 and k*k+k+1==s
def greedy(N):
    a=[];suf=[]
    while len(a)<N:
        v=1
        while forb(v) or any(forb(s+v) for s in suf): v+=1
        a.append(v); suf=[s+v for s in suf]+[v]
    return a
if __name__=="__main__":
    a=greedy(4000)
    data=[int(x) for x in "1,1,4,4,1,1,4,4,6,2,2,4,2,2,2,6,2,2,2,4,4,2,2,2,4,2,4,2,2,2,4,2,2,4,2,2,2,4,2,2,2,4,2,2,2,4,2,2,2,2,4,2,2,2,4,2,2,2,2,2,4,2,2,2,4,2,2,2,2,2,2,4,2,2,2,4,2,2,2,2,2,2,2,4,2,2,2".split(",")]
    assert a[:len(data)]==data
    P=[0]
    for x in a:P.append(P[-1]+x)
    print(set(a[16:]))
    f=[i+1 for i,x in enumerate(a) if i>=16 and x==4]
    print("pos of 4 (1-based)",f[:40]); g=[y-x for x,y in zip(f,f[1:])]; print("gaps",g[:60])
    print("n first gap failing", next((i for i in range(len(g)) if g[i]!=(4 if i%2 else i//2+1)),None), len(g))
    print("prefix before 4s",[P[i-1] for i in f[:30]], "P16",P[:17])
    # skipped even values = P[i-1]+2 
    print("skipped",[P[i-1]+2 for i in f[:30]])
