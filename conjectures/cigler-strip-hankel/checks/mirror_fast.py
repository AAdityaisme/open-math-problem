# Literal mirror of Conj/CiglerStripHankel.lean defs (nar over Icc 1 n), checks Statement at integer t, exact.
from math import comb
from fractions import Fraction
from functools import lru_cache
def cb(m,i): return comb(m,i) if (m>=0 and i>=0) else 0
def fdiv(a,b): return a//b  # Lean Int `/` is Euclidean = floor for b>0
@lru_cache(None)
def a(n,K,t):
    s=0
    for j in range(-n,n+1):
        for l in range(n+1):
            if abs(j)<=l:
                s+=(-1)**abs(j)*cb(fdiv(n+(K-2)*j,2),l-j)*cb(fdiv(n+1-(K-2)*j,2),l+j)*t**l
    return s
def af(n,t): return sum(comb(n//2,j)*comb((n+1)//2,j)*t**j for j in range(n+1))
def nar(n,t): return 1 if n==0 else sum((comb(n,k)*comb(n,k-1)//n)*t**k for k in range(1,n+1))
def det(M):
    M=[[Fraction(x) for x in r] for r in M]; n=len(M); d=Fraction(1)
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return 0
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for r in range(c+1,n):
            f=M[r][c]/M[c][c]
            for cc in range(c,n): M[r][cc]-=f*M[c][cc]
    return d
def hankel(c,m,n):
    if n<0: return 1
    return det([[c(i+j+m) for j in range(n+1)] for i in range(n+1)])
def d(n,K,t): return hankel(lambda i:a(i,K,t),0,n)
bad=0;cnt=0
assert [nar(i,7) for i in range(4)]==[1,7,7+49,7+3*49+343]
for t in [2,3,-5]:
  for k in range(1,9):
    for K in [2*k,2*k+1]:
        for n in range(0,k+1):
            cnt+=1
            if d(n,K,t)!=t**((n+1)**2//4): bad+=1;print('p1',t,k,K,n)
        for n in range(2*k,2*k+3):
            cnt+=1
            if d(n,K,t)!=0: bad+=1;print('p2',t,k,K,n)
    for r in range(1,k):
        e=t**(k+r)*(t-1)**(r*r); cnt+=2
        if d(k+r,2*k,t)!=e*hankel(lambda i:af(i,t),2*r,k-2-r): bad+=1;print('even',t,k,r)
        if d(k+r,2*k+1,t)!=e*hankel(lambda i:nar(i,t),r,fdiv(k-2-r,2))*hankel(lambda i:nar(i,t),r+1,fdiv(k-3-r,2)): bad+=1;print('odd',t,k,r)
print('checks',cnt,'bad',bad)
