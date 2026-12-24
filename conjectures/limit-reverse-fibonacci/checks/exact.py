# exact interval dynamics in Z[phi]; numbers (a,b)=a+b*phi; compare via integer arithmetic on scaled sqrt5
from math import isqrt
import sys
SC=10**400
R5=isqrt(5*SC*SC); PHI=(SC+R5)//2
def val(z): return z[0]*SC+z[1]*PHI
# s(n)=floor((n+2)phi)-floor((n+1)phi); x_n={(n+1)phi}; s(n)=2 iff x_n>=2-phi. shift n->n+1: +phi mod 1
def fr(t): # {t*phi} as (a,t)
    return (-((t*PHI)//SC),t)
F=[1,2]
while len(F)<600:F.append(F[-1]+F[-2])
one=(1,0);cut=(2,-1)
def run(s,e,cap):
    # I = interval of x_m (end position) such that s(m-j) matches for j=0..k
    def cell(x,j,lo,hi):
        # refine [lo,hi) by the cut points of s(m-j): points {cut + j phi}, {0+j phi}
        for t in (j,j-1):   # cut=2-phi -> -phi mod 1 ; +j phi => (j-1)phi
            p=fr(t)
            if val(lo)<val(p)<=val(x): lo=p
            elif val(x)<val(p)<val(hi): hi=p
        return lo,hi
    m=e;x=fr(m+1);lo,hi=(0,0),one
    for j in range(e-s+1): lo,hi=cell(x,j,lo,hi)
    k=e-s;ms=[m]
    for _ in range(cap):
        for f in F:
            y=fr(m+f+1)
            if val(lo)<=val(y)<val(hi):break
        m+=f;x=y;k+=1;ms.append(m)
        lo,hi=cell(x,k,lo,hi)
    return ms,lo,hi
def pr(z,d=40): v=val(z)*10**d//SC; return f"0.{v:0{d}d}"
if __name__=="__main__":
  cap=int(sys.argv[1])
  for (s,e) in ((0,0),(2,3),(0,1),(1,1),(1,2),(0,4),(5,30)):
    ms,lo,hi=run(s,e,cap)
    d=[F.index(q-p)+2 for p,q in zip(ms,ms[1:])]
    print((s,e),ms[:12],'\n  lo',pr(lo),lo,'\n  hi',pr(hi),hi)
    # run-length structure of index changes
    print('  first step with each gap index:',[(v,d.index(v)) for v in sorted(set(d))])
    x0=[i for i in range(1,cap) if max(d[:i])<d[i]]
    print('  records at',x0)
