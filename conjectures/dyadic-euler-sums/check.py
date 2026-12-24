"""Literal check of MO 448144 (b recursion, s(n)=a(n+1)) and of the weight-polynomial recursion behind the proof."""
import sys
from fractions import Fraction as F
from math import factorial
def trunc_mul(p,q,N):
    r=[F(0)]*(N+1)
    for i,x in enumerate(p):
        if x:
            for j in range(N+1-i): r[i+j]+=x*q[j]
    return r
def exp_series(g,N):
    e=[F(1)]+[F(0)]*N
    for n in range(1,N+1): e[n]=sum(i*g[i]*e[n-i] for i in range(1,n+1))/n
    return e
def power(p,k,N):
    if k<0:
        inv=[F(1)]+[F(0)]*N
        for n in range(1,N+1): inv[n]=-sum(p[i]*inv[n-i] for i in range(1,n+1))
        p,k=inv,-k
    r=[F(1)]+[F(0)]*N
    for _ in range(k): r=trunc_mul(r,p,N)
    return r
def egf(m,k,N):
    A=[F(1)]+[F(0)]*N
    for _ in range(N+1):
        Y=power(A,k,N); g=[F(0)]*(N+1); g[1]=F(1)
        for i in range(N-1): g[i+2]+=m*Y[i]/((i+1)*(i+2))
        A=exp_series(g,N)
    return [A[i]*factorial(i) for i in range(N+1)]
def bvals(m,k,N):
    b=[1]+[0]*(2**N-1)
    for n in range(1,2**N):
        L=n.bit_length()-1; f=n-2**L
        b[n]=m*(L-2*bin(n).count('1')+3)*b[f]+sum(k*(1-(n>>j&1))*b[f+2**j*(1-(n>>j&1))] for j in range(L+1))
    return b
N=12
for m in range(-3,4):
    for k in range(-3,5):
        b=bvals(m,k,N); a=egf(m,k,N+1); P=[1]
        for n in range(N+1):
            W=[0]*(n+1)
            for j in range(2**n): W[bin(j).count('1')]+=b[j]
            assert W==P[:n+1]+[0]*(n+1-len(P)),(m,k,n)
            assert sum(W)==a[n+1],(m,k,n)
            Q=[0]*(len(P)+1)
            for i,c in enumerate(P):
                Q[i]+=(1+k*i)*c; Q[i+1]+=m*(n+1-2*i)*c
            P=Q
print("ok: 56 pairs m in -3..3, k in -3..4, n <=",N)
