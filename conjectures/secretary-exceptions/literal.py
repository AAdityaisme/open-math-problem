"""Independent checks. (1) literal argmax of P with exact Fractions for n<=250 vs b054404.
(2) exact-e integer test of k0 via alternating-free bracket: S(r0,k0)<1 from psi at 80 digits, and neighbours."""
from fractions import Fraction as F
from mpmath import mp, psi, mpf, e, nstr
b={int(l.split()[0]):int(l.split()[1]) for l in open('oeis/bA054404.txt') if l.strip() and l[0]!='#'}
bad=[]
for n in range(1,251):
    t=F(0); P={0:F(1,n)}
    for r in range(n-1,0,-1): t+=F(1,r); P[r]=F(r,n)*t
    M=max(P.values()); arg=max(r for r in P if P[r]==M)
    if b.get(n)!=arg: bad.append((n,b.get(n),arg))
print("argmax mismatches with b054404, n<=250:",bad)
mp.dps=80
k,r=69225339976850,25466579385587
S=lambda r: psi(0,mpf(k))-psi(0,mpf(r))
print("S(r0)-1 =",nstr(S(r)-1,10)," S(r0-1)-1 =",nstr(S(r-1)-1,10)," formula =",mp.floor(k/e-1/(2*e)+mpf(1)/2))
