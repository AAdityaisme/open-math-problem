"""Greedy a,b with a(n)+b(n)=5n; exact check of bounds (integer arithmetic in Z[sqrt5]) and of the recursion."""
from math import isqrt
N=2_000_000
# greedy: a(n)=least unused, b(n)=5n-a(n)
used=bytearray(6*N); a=[0]*(N+1); b=[0]*(N+1); m=1
for n in range(1,N+1):
    while used[m]: m+=1
    a[n]=m; used[m]=1; b[n]=5*n-m; assert not used[b[n]] and b[n]>b[n-1]; used[b[n]]=1
def sgn(p,q): # sign of p+q*sqrt5
    if q==0: return (p>0)-(p<0)
    if p>=0 and q>0: return 1
    if p<=0 and q<0: return -1
    s=p*p-5*q*q
    return (1 if p>0 else -1)*((s>0)-(s<0))
J={};eq=[];lo=9;hi=-9
for n in range(1,N+1):
    # 2d = 5n-2a - n sqrt5 ; 2(2-r)=3-sqrt5 ; 2r=1+sqrt5
    A=5*n-2*a[n]
    s=sgn(A-3,-n+1); assert s>=0
    if s==0: eq.append(n)
    assert sgn(1-A,1+n)>0
    k=a[n]-n; j=b[k]-a[n] if k else None; J[j]=J.get(j,0)+1
    d=(A-n*5**.5)/2; lo=min(lo,d) if n>1 else lo; hi=max(hi,d)
print("eq at",eq,"offsets b(k)-a(n), k=a(n)-n:",J,lo,hi, 2-(1+5**.5)/2,(1+5**.5)/2)
