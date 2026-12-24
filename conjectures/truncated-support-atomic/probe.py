"""Independent check: canonical forms of TS_tau(n;a,b), literal far star *N with N > birthday. No shared code with ts_aw.py."""
import sys, time
from functools import lru_cache
sys.setrecursionlimit(10**6)
ids={}; L=[]; R=[]; B=[]
def raw(l,r):
    k=(frozenset(l),frozenset(r))
    if k not in ids:
        ids[k]=len(L); L.append(k[0]); R.append(k[1]); B.append(1+max([B[x] for x in k[0]|k[1]],default=-1))
    return ids[k]
@lru_cache(None)
def le(g,h):
    if g==h: return True
    return not any(le(h,x) for x in L[g]) and not any(le(y,g) for y in R[h])
@lru_cache(None)
def canon(l,r):
    l=set(l); r=set(r)
    g=raw(l,r)
    ch=True
    while ch:
        ch=False
        for x in list(l):
            y=next((y for y in R[x] if le(y,g)),None)
            if y is not None: l.discard(x); l|=L[y]; ch=True; break
        if ch: continue
        for x in list(r):
            y=next((y for y in L[x] if le(g,y)),None)
            if y is not None: r.discard(x); r|=R[y]; ch=True; break
    l={x for x in l if not any(y!=x and le(x,y) for y in l)}
    r={x for x in r if not any(y!=x and le(y,x) for y in r)}
    return raw(l,r)
def G(l,r): return canon(frozenset(l),frozenset(r))
@lru_cache(None)
def add(g,h):
    if g>h: g,h=h,g
    return G([add(x,h) for x in L[g]]+[add(g,x) for x in L[h]],[add(x,h) for x in R[g]]+[add(g,x) for x in R[h]])
@lru_cache(None)
def star(n): return G([star(i) for i in range(n)],[star(i) for i in range(n)])
zero=G([],[]); up=G([zero],[star(1)]); dn=G([star(1)],[zero])
@lru_cache(None)
def ups(k): return zero if k==0 else add(ups(k-1),up) if k>0 else add(ups(k+1),dn)
def lt(g,h): return le(g,h) and not le(h,g)
def is_aw(g,w,N):  # down+*N < g - w*up < up+*N
    d=add(g,ups(-w))
    assert B[d]<N, (B[d],N)
    s=star(N)
    return lt(add(dn,s),d) and lt(d,add(up,s))
def name(g):
    for k in range(9):
        if g==star(k): return '*%d'%k
    return '{%s|%s}'%(','.join(map(name,L[g])),','.join(map(name,R[g]))) if B[g]<7 else '#%d(b%d)'%(g,B[g])
def TS(n,a,b,t):
    v=[]
    for m in range(n+1): v.append(G([v[m-i] for i in range(1,min(a,m)+1)],[v[m-j] for j in range(t+1,min(b,m)+1)]))
    return v
if __name__=='__main__':
    for a,b,t in [(1,3,1),(1,4,2)]:
        R0=((b-a)//(b-a-t))*(a+t+1); v=TS(R0+3,a,b,t)
        for n,g in enumerate(v):
            if n<=R0+3:
                try: w=[w for w in range(-5,3) if is_aw(g,w,B[g]+16)]
                except AssertionError as e: w=str(e)
                print((a,b,t),'R',R0,'n',n,'birthday',B[g],'aw',w,'formula',-((n-R0)//a) if n>=R0 else None,name(g)[:90],flush=True)
