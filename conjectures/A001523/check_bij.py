from itertools import product
from functools import lru_cache
def parts(n, mx=None):
    if mx is None: mx=n
    if n==0: yield (); return
    for k in range(min(n,mx),0,-1):
        for r in parts(n-k,k): yield (k,)+r
def comps(n):
    if n==0: yield (); return
    for k in range(1,n+1):
        for r in comps(n-k): yield (k,)+r
def uni(c): return any(all(c[i]<=c[i+1] for i in range(k-1)) and all(c[i]>=c[i+1] for i in range(k,len(c)-1)) for k in range(len(c)+1))
def alt(c): return all(c[i]>=c[i+2] for i in range(len(c)-2))
def pairs(n):
    for s in range(n+1):
        for a in parts(s):
            for b in parts(n-s): yield a,b
U=[sum(uni(c) for c in comps(n)) for n in range(15)]
C=[sum(alt(c) for c in comps(n)) for n in range(15)]
print(U); print(C)
# bijection in max world: (a,b) head a < head b  -> (b[1:], a + [b0-1])
def h(l): return l[0] if l else 0
for n in range(1,14):
    src=[(a,b) for a,b in pairs(n) if h(a)<h(b)]
    assert len(src)==U[n]
    img=set()
    for a,b in src:
        m=b[0]; lam=b[1:]; mu=tuple(sorted(a+((m-1,) if m>=2 else ()),reverse=True))
        assert h(lam)<=h(mu)+1; img.add((lam,mu))
    tgt=[(l,m) for l,m in pairs(n-1) if h(l)<=h(m)+1]
    assert img==set(tgt) and len(img)==len(src)
    if n>=2: assert U[n]-U[n-1]==C[n-1]
    # check unimodal decomposition c = reverse b ++ a
    S=set(tuple(reversed(b))+a for a,b in src); assert S=={c for c in comps(n) if uni(c)}
print("ok")
