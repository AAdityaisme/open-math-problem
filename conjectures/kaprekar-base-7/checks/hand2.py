# every step written in PROOF.md section 2 must follow from (1),(2) and the case hypotheses
from core import facts
from z3 import *
mn=lambda x,y: If(x<=y,x,y)
def setup(u,w):
    F,k=facts(u,w); M=[None]+[Int('M%d'%v) for v in range(1,7)]
    m=[IntVal(0)]+[M[v]-(M[v+1] if v<6 else 0) for v in range(1,7)]
    return list(F.values()),k,M,m,sum(k)
bad=0
def chk(tag,F,cl,hyp=()):
    global bad
    for i,c in enumerate(cl):
        s=Solver(); s.set('timeout',5000); s.add(*F,*hyp,Not(c)); r=s.check()
        if r!=unsat: bad+=1; print('FAIL',tag,i,r)
def noext(F,cl): return F[:]   
def base(u,w):
    # drop nothing: contradictions make later steps vacuous, so test steps against only the facts each cites
    return setup(u,w)
for w in range(2,7):
    F,k,M,m,n=base(6,w); eq=[k[0]==m[6]-1]; chk(f'6{w}',F,eq+[M[6]==mn(k[6],k[0])])
from core import facts as f0
def pick(u,w,names):
    F,k=f0(u,w); return [F[x] for x in F if any(x.startswith(y) for y in names)]
E1=['eq','pos','u','w','anti']
# u=5,w=1 : cite (2), then one M_v at a time
F,k,M,m,n=setup(5,1); Q=pick(5,1,['eq','pos','u0','w','anti'])
Q=[x for x in Q]; z=[k[6]==0]
chk('51a',Q,[k[0]==1,n==2*M[1],k[1]==m[1]+m[5]-2,k[2]==m[2]+m[4]+1,k[3]==2*m[3],k[4]==m[2]+m[4],k[5]==m[1]+m[5]],z)
A=Q+z; chk('51b',A+[M[5]==mn(k[5],k[0])],[m[5]==1,k[1]==m[1]-1,k[5]==m[1]+1])
A+=[m[5]==1]; m4=[M[4]==If(mn(k[4]+k[5],k[0])>=mn(k[5],k[0]+k[1]),mn(k[4]+k[5],k[0]),mn(k[5],k[0]+k[1]))]
chk('51c',A+m4,[M[4]==m[1],m[4]==m[1]-1])
def Mv(v,k):
    T=lambda a:sum(k[a:]); B=lambda a:sum(k[:a+1]); r=IntVal(0)
    for a in range(v,7): t=mn(T(a),B(a-v)); r=If(t>=r,t,r)
    return M[v]==r
A+=[m[4]==m[1]-1,k[4]==m[2]+m[4]]; chk('51d',A+[Mv(3,k)],[M[3]==m[1]+1,m[3]==1,k[3]==2])
A+=[m[3]==1]; chk('51e',A+[Mv(2,k)],[M[2]==m[1]+m[2]+m[4]+1,m[1]==1])
A+=[m[1]==1]; chk('51f',A,[k[0]==1,k[1]==0,k[2]==m[2]+1,k[3]==2,k[4]==m[2],k[5]==2,n==2*m[2]+6,M[1]==m[2]+3]); chk('51g',A+[Mv(1,k)],[M[1]<=m[2]+2])
# u=5,w=2 using (2) and k0=0 only, plus the cited M_v
Q=pick(5,2,['eq','pos','u','w','anti']); Q=[x for x in Q]
eqs=[x for x in pick(5,2,['eq','pos','anti','w'])]+[M[6]==0,m[5]>=1,k[0]==0]
s_=m[5]; p=M[1]
chk('52a',eqs,[k[1]==s_,k[2]==m[2]+m[4],k[4]==k[2],k[3]==2*m[3],k[5]==s_,k[6]==n-2*p,p==s_+k[2]+m[3],k[2]>=1,M[2]==p])
chk('52b',eqs+[mn(k[4]+k[5]+k[6],k[0]+k[1]+k[2]+k[3])<=p,m[3]>0],[k[6]<=m[3]])
chk('52c',eqs+[k[6]<=m[3],m[3]>0,Mv(2,k)],[M[2]<p])
chk('52d',eqs+[m[3]==0,mn(k[5]+k[6],k[0]+k[1]+k[2])<=M[3]],[M[3]==M[4],M[3]<s_+k[2],M[3]>=s_+k[6]])
chk('52e',eqs+[Mv(4,k),k[6]==m[5]+0,m[3]==0],[M[4]<s_+k[6]]); chk('52f',eqs+[Mv(4,k),Mv(5,k)],[M[4]<s_+k[6]])
# u=4,w=3
eqs=pick(4,3,['eq','pos','anti','w'])+[M[5]==0,m[4]>=1,k[0]==0,k[1]==0]; s_=m[4]; p=M[1]
chk('43a',eqs,[k[2]==s_,k[3]==2*m[3],k[4]==s_,k[5]==0,p==s_+m[3],m[3]>=1,M[3]==p])
chk('43b',eqs+[Mv(3,k)],[k[6]>=s_+m[3]]); chk('43c',eqs+[k[6]>=s_+m[3]],[mn(k[4]+k[5]+k[6],k[2]+k[3])>p])
# u=3,w=2
eqs=pick(3,2,['eq','pos','anti','w'])+[M[4]==0,k[0]==0]
chk('32a',eqs+[k[6]==0,Mv(3,k)],[m[3]==1,k[1]==1,k[2]==m[2]-1,k[3]==1,k[4]==m[2]+1,k[5]==0,M[1]==m[2]+1,M[2]==M[1]])
chk('32b',eqs+[k[6]==0,m[3]==1,Mv(2,k)],[M[2]<=m[2]])
chk('33',pick(3,3,['eq','pos','anti','w'])+[M[4]==0],[k[2]==1,k[5]==0,k[1]==0,k[0]==0]); chk('22',pick(2,2,['eq','pos','anti','w'])+[M[3]==0],[k[1]==1,k[5]==1])
print('failures',bad)
