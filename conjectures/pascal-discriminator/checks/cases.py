"""Check the case split of PROOF.md: for every odd m < 2^k the named case yields a real collision set."""
from math import comb, gcd
from collections import Counter
import sys
def val(n,p):
    v=0
    while n%p==0: n//=p; v+=1
    return v
def primes(n):
    o=[];d=2
    while d*d<=n:
        if n%d==0:
            o.append(d)
            while n%d==0:n//=d
        d+=1
    if n>1:o.append(n)
    return o
def run(k):
    M=2**k;N=M-1;row=[comb(N,j) for j in range(M)];cnt=Counter()
    def pigeon(D,Z,m):
        Z=set(Z); assert all(0<=j<=N for j in Z) and m%D==0
        assert all(row[j]%D==0 for j in Z),(m,D)
        assert len(Z)>2*(m//D),(m,D,len(Z))
        c=Counter(row[j]%m for j in Z); assert max(c.values())>=3
    def cls(D): return {D*h-1 for h in range(1,M//D+1)}|{M-D*h for h in range(1,M//D+1)}
    for m in range(1,M,2):
        r=M-m
        if (M+1)%m==0: pigeon(1,range(M),m);cnt['m|M+1']+=1;continue
        p=next(p for p in primes(m) if (M+1)%p**val(m,p))
        i=val(M+1,p);e=val(m,p);L=p**i;q=L*p;G=m//p**e
        if r>=q: pigeon(q,cls(q),m);cnt['A r>=q']+=1;continue
        if (M+1)%G:
            D=m;js=next(j for j in range(p**e-1,m,p**e) if (j-M)%G==0)
            pigeon(D,cls(D)|{js},m);cnt['mixed']+=1;continue
        if e>=i+2: pigeon(p*q,cls(p*q)|{q-1},m);cnt['e>=i+2']+=1;continue
        assert m==q*G and (r+1)%L==0; al=(r+1)//L
        if al<p-1: pigeon(q,cls(q)|{L*(p-1)-1},m);cnt['alpha']+=1;continue
        assert al==p-1 and (p-1)%G==0 and 2*G<=p-1
        if i>=1:
            P=L//p
            pigeon(p,{p*h-1 for h in range(1,(M+1)//p)}|{p*(L*u+P*(p-1)+s)+c for u in range(G) for s in range(P) for c in range(p-1)},m);cnt['i>=1']+=1;continue
        if 2*G<p-1:
            assert (row[G-1]-row[p-2-G])%m==0 and G-1<p-2-G<=N//2;cnt['reflect']+=1;continue
        l=next(l for l in primes(G) if l>3);A=l**val(G,l)
        h=next(h for h in range(1,l) if (2*(G//A)*h+1)%l==0)
        pigeon(p*l,cls(p*l)|{p*h-1},m);cnt['last']+=1;print('last',k,m,p,G,l,h)
    print(k,dict(cnt),flush=True)
for k in range(3,int(sys.argv[1])+1): run(k)
