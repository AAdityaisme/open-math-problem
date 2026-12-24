from z3 import *
import sys,time
def facts(u,w):
    N=IntVector('k',7); M=[None]+[Int('M%d'%v) for v in range(1,7)]+[IntVal(0)]
    m=[IntVal(0)]+[M[v]-M[v+1] for v in range(1,7)]
    T=lambda a: sum(N[a:]); B=lambda a: sum(N[:a+1]); n=sum(N)
    F={}
    for v in range(7): F['pos%d'%v]=N[v]>=0
    for v in range(1,7):
        F['anti%d'%v]=M[v]>=M[v+1]
        F['up%d'%v]=Or([And(M[v]<=T(a),M[v]<=B(a-v)) for a in range(v,7)])
        for a in range(v,7): F['lo%d_%d'%(v,a)]=Or(M[v]>=T(a),M[v]>=B(a-v))
    I=lambda b:1 if b else 0
    for v in range(7):
        F['eq%d'%v]=N[v]+I(u==6-v)+I(w==v)==(m[6-v])+m[v]+I(u==7-v)+I(w==v+1)+(n-2*M[1] if v==6 else 0)
    F['u']=M[u]>=1
    if u<6: F['u0']=M[u+1]==0
    F['w']=M[w]==M[1]
    F['w1']=M[w+1]<M[1]
    return F,N
def core(F,extra=[]):
    keys=list(F)
    def uns(ks):
        s=Solver(); s.set('timeout',5000); s.add(*[F[k] for k in ks],*extra); return s.check()==unsat
    if not uns(keys): return None
    for k in sorted(keys,key=lambda k:(not k.startswith('up'),not k.startswith('lo'))):
        r=[x for x in keys if x!=k]
        if uns(r): keys=r
    return keys

