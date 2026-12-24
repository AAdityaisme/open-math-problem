"""Literal check of A140401 against Lunnon's list, exact integer floors, all N <= X."""
from math import isqrt
X=4000
cls=[None]+[((3*n+isqrt(45*n*n))//2)-3*((n+isqrt(5*n*n))//2) for n in range(1,X+1)]
S=set()
for r in range(3):
    A=[n for n in range(1,X+1) if cls[n]==r]
    two=[0]*(X+1); mask=0; got=0; pre=0; pairs=0
    for c in A:
        got|=pairs<<c
        pairs|=pre<<c
        pre|=1<<c
        got&=(1<<(X+1))-1; pairs&=(1<<(X+1))-1
    S|={n for n in range(X+1) if got>>n&1}
F=[0,1]
while len(F)<45:F.append(F[-1]+F[-2])
L=set()
for k in range(1,20):
    L.add(F[k])
    if k-3>=1:L.add(F[k]+F[k-3])
    if k-2>=1:L.add(F[k]+F[k-2])
    if 2*k-5>=1:L.add(F[2*k]+F[2*k-5])
    if 2*k-4>=1:L.add(F[2*k+1]-F[2*k-4])
    if 2*k-3>=1:L.add(F[2*k+1]+F[2*k-3])
C=[n for n in range(1,X+1) if n not in S]
print(len(C),C==sorted(n for n in L if n<=X)); print(C)
