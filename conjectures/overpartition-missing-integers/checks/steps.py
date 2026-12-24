# numeric check of each step in PROOF.md
from math import isqrt
L=4*700+4
d=[0]*L; s=[0]*L
for a in range(1,L):
    for m in range(a,L,a): d[m]+=1; s[m]+=a
sq=lambda m: m>0 and isqrt(m)**2==m
T=[1 if sq(m) else 0 for m in range(L)]
O=[1 if sq(m) and m%2 else 0 for m in range(L)]
def mul(x,y): return [sum(x[i]*y[m-i] for i in range(m+1)) for m in range(L)]
T2=mul(T,T); T3=mul(T2,T); T4=mul(T3,T); O2=mul(O,O); O4=mul(O2,O2)
B=d[:]; B[0]=0; B2=mul(B,B)
P2=[s[m]-d[m] if m else 0 for m in range(L)]
A=[(-1)**m*T[m] for m in range(L)]; AB=mul(A,B)
rep=lambda e,m: sum(1 for y in range(1,isqrt(m//e)+1) if sq(m-e*y*y))
assert all(d[m]%2==T[m] for m in range(1,L))
assert all((B2[m]-T2[m])%4==0 for m in range(L))
for N in range(1,L//4):
    if N%2 and not sq(N):
        assert (P2[4*N]-P2[N])%4==0
        assert O4[4*N]==2*T4[N]+4*T3[N]+3*T2[N]+T[N]
    if N%8==5:
        assert (AB[4*N]-AB[N]-2*rep(4,N))%4==0 and T3[N]%2==0 and T4[N]%2==0 and T2[N]==2*rep(4,N)
        assert (rep(4,N)-d[N]//2)%2==0
    if N%8==3:
        assert (AB[4*N]-AB[N]-2*rep(2,N))%4==0 and (rep(2,N)-d[N]//2)%2==0
print("steps ok to N <",L//4)
