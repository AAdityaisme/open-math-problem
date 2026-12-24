from core import facts
from z3 import *
F,k=facts(6,1); M=[None]+[Int('M%d'%v) for v in range(1,7)]; m=[None]+[M[v]-(M[v+1] if v<6 else 0) for v in range(1,7)]
mn=lambda x,y: If(x<=y,x,y); n=sum(k)
C=[k[0]<=k[6],m[5]==k[6]-k[0],m[5]==n-2*M[1],M[4]==k[0]+k[1],m[4]==m[1],M[3]==mn(k[1]+k[6],k[0]+k[1]+k[2]),m[3]==mn(m[5],k[2]),
 M[1]==k[0]+k[1]+k[2]+m[3],M[1]==k[0]+k[1]+k[2]+mn(m[5],k[3]),m[5]<=k[2],M[2]==k[0]+k[1]+k[2],m[1]==m[3]]
for i,c in enumerate(C):
    s=Solver(); s.set('timeout',5000); s.add(*F.values(),Not(c)); print(i,s.check())
