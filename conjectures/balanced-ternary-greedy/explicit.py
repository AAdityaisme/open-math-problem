"""A343312 closed form vs greedy (from the definition) and vs the OEIS b-file.
Words are LSB-first lists over -1,0,1.  st/sz/ps as in PROOF.md."""
import sys, urllib.request, os
def digs(n):
    r=[]
    while n: d=(n+1)%3-1; r.append(d); n=(n-d)//3
    return r
def st(w,one):
    s,z=0,1
    for d in reversed(w):
        s,z=3*s+(0 if d==one else z), z*(1 if d==one else 2)
    return s,z
def ps(w):
    p=0
    for d in reversed(w): p= p if d==1 else 2*p if d==-1 else 2*p+1
    return p
iV=lambda v: st(v,1)[0]+ps(v)
iU=lambda u: st(u,-1)[0]+(1+ps([-d for d in u]) if 1 in u else 0)
tri=lambda m:(3**m-1)//2
def idx(n):
    if n==0: return 0
    w=digs(n);K=len(w)-1;m=K-1
    while m>=0 and w[m]==0: m-=1
    if m<0: return 3*tri(K)+1
    return 3*tri(K)-6*tri(m)+(2*iU(w[:m])-1 if w[m]==-1 else 2*iV(w[:m]))
def greedy(K):
    M=tri(K);P=[0]*(M+1);N=[0]*(M+1)
    for x in range(M+1):
        for i,d in enumerate(digs(x)):
            if d==1:P[x]|=1<<i
            if d==-1:N[x]|=1<<i
    L={}
    a=[0];used=bytearray(M+1);used[0]=1;ptr={}
    while len(a)<=M:
        A=N[a[-1]]
        if A not in L: L[A]=[x for x in range(M+1) if P[x]&A==A];ptr[A]=0
        i=ptr[A]
        while used[L[A][i]]: i+=1
        ptr[A]=i;used[L[A][i]]=1;a.append(L[A][i])
    return a
K=int(sys.argv[1]);a=greedy(K)
assert all(idx(v)==n for n,v in enumerate(a)); print('closed form = greedy for n <=',len(a)-1)
fx=[n for n in range(len(a)) if a[n]==n]; assert fx==[0]+[(3**k+1)//2 for k in range(K)]; print('fixed',fx)
assert all(len(digs(n))==len(digs(v)) for n,v in enumerate(a)); print('digit counts kept')
b=[tuple(map(int,l.split())) for l in open('b343312.txt') if l.strip() and l[0]!='#']
assert all(idx(v)==n for n,v in b); print('b-file terms matched',len(b))
