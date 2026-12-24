# Corrected Cigler Conj 3.1/3.2, all three parts, exact mod p at random t; also the intermediate claims.
import random, sys
from math import comb
p=(1<<61)-1
def C(n,k): return comb(n,k) if n>=0 and 0<=k<=n else 0
def a(n,K,t):
    s=0
    for j in range(-n-2,n+3):
        A=(n+(K-2)*j)//2;B=(n+1-(K-2)*j)//2
        if A<0 or B<0: continue
        for l in range(abs(j),n+3): s+=(-1)**(j%2)*C(A,l-j)*C(B,l+j)*pow(t,l,p)
    return s%p
def af(n,t): return sum(C(n//2,j)*C((n+1)//2,j)*pow(t,j,p) for j in range(n+1))%p
def nar(n,t): return 1 if n==0 else sum(C(n,k)*C(n,k-1)//n*pow(t,k,p) for k in range(1,n+1))%p
def det(M):
    M=[r[:] for r in M];n=len(M);d=1
    for c in range(n):
        piv=next((r for r in range(c,n) if M[r][c]),None)
        if piv is None: return 0
        if piv!=c: M[c],M[piv]=M[piv],M[c]; d=-d
        d=d*M[c][c]%p; inv=pow(M[c][c],p-2,p)
        for r in range(c+1,n):
            f=M[r][c]*inv%p
            if f:
                for cc in range(c,n): M[r][cc]=(M[r][cc]-f*M[c][cc])%p
    return d%p
def hank(seq,m,n): return 1 if n<0 else det([[seq(i+j+m) for j in range(n+1)] for i in range(n+1)])
Kmax=int(sys.argv[1]); bad=0
for trial in range(2):
    t=random.randrange(2,p)
    for K in range(4,Kmax+1):
        k=K//2; mu=[a(n,K,t) for n in range(4*k+8)]
        d=lambda n: hank(lambda i:mu[i],0,n)
        for n in range(0,k+1):
            if d(n)!=pow(t,(n+1)**2//4,p): bad+=1; print('low fail',K,n)
        for n in range(2*k,2*k+4):
            if d(n)!=0: bad+=1; print('zero fail',K,n)
        for r in range(1,k):
            lhs=d(k+r); pre=pow(t,k+r,p)*pow(t-1,r*r,p)%p
            if K%2==0: rhs=pre*hank(lambda i:af(i,t),2*r,k-2-r)%p
            else: rhs=pre*hank(lambda i:nar(i,t),r,(k-2-r)//2)*hank(lambda i:nar(i,t),r+1,(k-3-r)//2)%p
            if lhs!=rhs: bad+=1; print('gap fail',K,r)
        print('K',K,'checked',flush=True)
print('failures:',bad)
