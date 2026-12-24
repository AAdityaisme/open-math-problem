from fractions import Fraction as Fr
from math import comb
N=40
def C(n,k): return comb(n,k) if n>=0 and 0<=k<=n else 0
def a(n,K,t):
    s=0
    for j in range(-n-2,n+3):
        A=(n+(K-2)*j)//2;B=(n+1-(K-2)*j)//2
        for l in range(abs(j),n+3): s+=(-1)**(j%2)*C(A,l-j)*C(B,l+j)*t**l
    return s
def mul(p,q): 
    r=[Fr(0)]*N
    for i,x in enumerate(p):
        if x:
            for j in range(N-i): r[i+j]+=x*q[j]
    return r
def inv(p):
    r=[Fr(0)]*N; r[0]=1/p[0]
    for n in range(1,N): r[n]=-sum(p[i]*r[n-i] for i in range(1,n+1))/p[0]
    return r
def add(p,q): return [x+y for x,y in zip(p,q)]
def sc(c,p): return [c*x for x in p]
def pw(p,k):
    r=[Fr(1)]+[Fr(0)]*(N-1)
    for _ in range(k): r=mul(r,p)
    return r
Z=[Fr(0),Fr(1)]+[Fr(0)]*(N-2)
ONE=[Fr(1)]+[Fr(0)]*(N-1)
def sigma(t):
    s=[Fr(0)]*N
    den=inv(add(ONE,sc(1-t,mul(Z,Z))))
    for _ in range(N+1): s=mul(mul(Z,add(mul(s,s),ONE)),den)
    return s
