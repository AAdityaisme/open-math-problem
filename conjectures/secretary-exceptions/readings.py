"""Exact integer check: readings of Corbelli's formula against the b-file, and link to A277603."""
import re
from fractions import Fraction as F
from math import gcd
L=[int(l.split()[1]) for l in open('oeis/bA306480.txt') if l.strip() and l[0]!='#']
B=[int(x) for x in re.findall(r'\d+',''.join(re.findall(r'^%[STU] A277603 (.*)$',open('oeis/A277603.txt').read(),re.M)))]
a=[0,2]                                     # 1/e=[0;2,1,2,1,1,4,1,1,6,...]
for j in range(1,60): a+=[1,2*j,1]
p0,q0,p,q=1,0,0,1; C=[(0,1)]
for x in a[1:]: p0,q0,p,q=p,q,x*p+p0,x*q+q0; C.append((p,q))
print("a:",a[:12]," d(0..8):",[c[1] for c in C[:9]])
for name,f in [("(2d+1)/2",lambda d:F(2*d+1,2)),("(d+1)/2",lambda d:F(d+1,2)),("d+1/2 floor",lambda d:F(d)),("d+1",lambda d:F(d+1))]:
    for s in range(6):
        for st in (0,1):
            v=[f(C[6*(i+st)+s][1]) for i in range(len(L))]
            m=sum(x==y for x,y in zip(v,L))
            if m or (s==3 and st==1): print(name,"index 6k+%d k>=%d"%(s,st),"matches",m,"of",len(L))
k0,r0=69225339976850,25466579385587
print("r0 in A277603:",r0 in B,"| k0 in b-file:",k0 in L)
P,Q=C[6*5+2]; print("2k0-1 = 3*d(32):",2*k0-1==3*Q,"2r0-1 = 3*p(32):",2*r0-1==3*P,"d(32)=",Q,"| 2k0-1 a denominator:",2*k0-1 in [c[1] for c in C])
# bijection test r -> k=floor(e r) for all A277603 terms, e enclosed by rationals
E=F(0);t=F(1)
for i in range(1,90): E+=t; t/=i
el=lambda r:(E*r).numerator//(E*r).denominator
im=[el(r) for r in B]; print("floor(e*r) over A277603:",im)
print("b-file terms <= max image all hit:",all(x in im for x in L if x<=max(im)),"| extra (not in b-file):",[x for x in im if x not in L])
