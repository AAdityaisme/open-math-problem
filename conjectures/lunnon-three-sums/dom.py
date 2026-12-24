"""Check the norm-form reduction for A140401: finite fundamental-domain tables and the claim against brute force."""
from itertools import combinations
from math import isqrt
def cone(s,a,q):
    Q=9*a*a+3*a*q-q*q
    return (a>0 and Q>0) if s>0 else (q>0 and Q<0)
def reps(s,N,M):
    out=[]
    if s>0: pts=[(a,q) for a in range(1,N) for q in range(-2*a-1,5*a+1) if cone(s,a,q)]
    else: pts=[(a,q) for q in range(1,3*M) for a in range(-q,q+1) if cone(s,a,q)]
    S=set(pts)
    for i,(a,q) in enumerate(pts):
        for (b,r) in pts[i+1:]:
            if (r-q)%3: continue
            c=(N-a-b,3*M-q-r)
            if (c[1]-q)%3==0 and c in S and c!=(a,q) and c!=(b,r): return ((a,q),(b,r),c)
    return None
from collections import defaultdict
low=defaultdict(list);high=defaultdict(list)
for N in range(1,9):
    for M in range(-N,2*N+1):
        if -N<3*M<=4*N: low[N*N+N*M-M*M].append(((N,M),reps(1,N,M)))
for M in range(1,9):
    for N in range(-2*M,M+1):
        if -4*M<3*N<=M: high[M*M-M*N-N*N].append(((N,M),reps(-1,N,M)))
for nm,d in(('low',low),('high',high)):
    print(nm)
    for k in sorted(d):
        nr=[p for p,r in d[k] if r is None]; ok=[p for p,r in d[k] if r]
        print(' norm',k,'nonrep',nr,'rep',ok if len(ok)<5 else len(ok))
fl=lambda n:(n+isqrt(5*n*n))//2
f3=lambda n:(3*n+isqrt(45*n*n))//2
X=20000
F=[0,1]
while F[-1]<4*X:F.append(F[-1]+F[-2])
L=set(); K=len(F)
g=lambda i:F[i]
for k in range(1,K):
    L.add(g(k))
    if k>=4:L.add(g(k)+g(k-3))
    if k>=3:L.add(g(k)+g(k-2))
    if 2*k<K and k>=3:L.add(g(2*k)+g(2*k-5))
    if 2*k+1<K and k>=3:L.add(g(2*k+1)-g(2*k-4))
    if 2*k+1<K and k>=2:L.add(g(2*k+1)+g(2*k-3))
bad=[n for n in range(1,X) if ((n in L)!=((n*n+n*fl(n)-fl(n)**2 in(1,4,5,9,11)) or ((fl(n)+1)**2-n*(fl(n)+1)-n*n in(1,4,5))))]
print('norm description vs list mismatches',bad)
