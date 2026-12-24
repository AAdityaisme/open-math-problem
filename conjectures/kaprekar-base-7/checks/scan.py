# which (u,w) and disjunct choices survive; uses z3 on integers
from z3 import *
import time
def T(N,a): return sum(N[a:])
def B(N,a): return sum(N[:a+1])
t0=time.time()
for u in range(1,7):
  for w in range(1,u+1):
    N=IntVector('N',7); m=[0]+list(IntVector('m',7))[1:]+[0]
    s=Solver(); s.set('timeout',20000)
    for x in N: s.add(x>=0)
    for v in range(1,7):
        s.add(m[v]>=0)
        if v>u or v<w: s.add(m[v]==0)
    s.add(m[u]>0,m[w]>0)
    M=[sum(m[v:7]) for v in range(0,8)]
    for v in range(1,7):
        s.add(Or([And(M[v]<=T(N,a),M[v]<=B(N,a-v)) for a in range(v,7)]))
        for a in range(v,7): s.add(Or(M[v]>=T(N,a),M[v]>=B(N,a-v)))
    R=[0]*8
    for v in range(1,7): R[v]=R[v]+m[v]; R[6-v]=R[6-v]+m[v]
    p=M[1]; n=sum(N)
    R[6]=R[6]+n-2*p; R[7-u]+=1; R[6-u]-=1; R[w-1]+=1; R[w]-=1
    for i in range(7): s.add(N[i]==R[i])
    r=s.check()
    extra=''
    if r==sat:
        s.add(Not(And(N[1]==N[3],N[3]==N[5],N[1]%2==0,N[2]==N[4],N[1]>0,2*N[2]>=N[1],N[0]>0,2*N[6]==N[1]+2*N[0])))
        extra=s.check()
    print(u,w,r,extra,round(time.time()-t0,1),flush=True)
