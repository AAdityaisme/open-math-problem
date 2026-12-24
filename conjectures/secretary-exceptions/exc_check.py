"""Exact-rational check of A306480. S(r,n)=sum_{j=r}^{n-1}1/j.
psi enclosure: with g(x)=ln x+1/(24x^2), for real a>=1/2+: S(r,n) in [G-7/(960 a^4)*1.2, G+tiny] ; here we use Fractions for e and compare via q-ep.
"""
from fractions import Fraction as F
from math import isqrt
from mpmath import mp, mpf, iv, psi
N=120
E=F(0);t=F(1)
for i in range(N): E+=t; t/=i+1
Elo,Ehi=E,E+2*t                       # rigorous enclosure of e
def cf(x,y):
    out=[]
    while True:
        a=x.numerator//x.denominator
        if a!=y.numerator//y.denominator: return out
        out.append(a); x,y=1/(x-a),1/(y-a)
        x,y=min(x,y),max(x,y)
c=cf(Elo,Ehi); print("cf e",c[:40],len(c))
h,hh,k,kk=1,0,0,1
conv=[]
for a in c: h,hh=a*h+hh,h; k,kk=a*k+kk,k; conv.append((h,k))
def fl(n):
    a=F(2*n-1,2)/Ehi+F(1,2); b=F(2*n-1,2)/Elo+F(1,2)
    A=a.numerator//a.denominator; assert A==b.numerator//b.denominator; return A
def S1sign(r,n):
    """sign of S(r,n)-1 from two independent enclosures"""
    p,q=2*r-1,2*n-1
    iv.dps=230
    main=iv.log(iv.mpf(q)/iv.mpf(p))-1+(iv.mpf(1)/6)*(iv.mpf(1)/q**2-iv.mpf(1)/p**2)
    rem=iv.mpf(16)*7/960*iv.mpf(1)/iv.mpf(p)**4
    x=main+iv.mpf([0,1])*rem*2-iv.mpf([0,1])*rem*2
    assert x.a>0 or x.b<0,(r,n)
    mp.dps=230
    y=psi(0,mpf(n))-psi(0,mpf(r))-1
    s=1 if x.a>0 else -1
    assert (y>0)==(s>0); return s,y
listed=[int(l.split()[1]) for l in open('oeis/bA306480.txt') if l[0]!='#' and l.strip()]
exc=[]
for j,(q0,p0) in enumerate(conv):
    if q0%2==0 or p0%2==0 or F(q0,p0)<Ehi or p0>10**42: continue
    for m in range(1,40,2):
        n,r=(m*q0+1)//2,(m*p0+1)//2
        if n<3: continue
        if fl(n)!=r: break
        s,y=S1sign(r,n)
        if s>0: break
        assert S1sign(r-1,n)[0]>0
        exc.append((n,j,m,mp.nstr(y,6)))
exc.sort()
for n,j,m,y in exc[:40]: print(n,"conv index",j,"m",m,"S-1",y,"LISTED" if n in listed else "*** NOT IN OEIS")
S={x[0] for x in exc}; print("listed all found:",all(n in S for n in listed))
print("missing below last listed:",[x[0] for x in exc if x[0]<listed[-1] and x[0] not in listed])
# reading of the formula: d(m) for 1/e
den=[b for b,_ in conv]  # numerators of e's convergents = denominators of 1/e's
print("d list (d(1)=2):",den[:12]); print("(d+1)/2, d=den[6i+2]:",[(den[6*i+2]+1)//2 for i in range(5)])
