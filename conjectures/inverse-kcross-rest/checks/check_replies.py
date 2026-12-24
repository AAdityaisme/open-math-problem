"""Checks the written proof of conj:cover: every case of every induction, reply by reply, against exact SG values.
Boards are strings over '.X'. Build first: g++ -O2 -shared -fPIC -o lib.so lib.cpp ; then: python3 check_replies.py"""
import ctypes,itertools
from functools import lru_cache
L=ctypes.CDLL('./lib.so');L.val.argtypes=[ctypes.c_int,ctypes.c_uint64]
@lru_cache(None)
def G(s): return L.val(len(s),sum(1<<i for i,c in enumerate(s) if c=='X')) if s else 0
e=lambda n:'.'*n
E=lambda n:(n//5+(1 if n%5 in(1,4) else 0))%2
D=lambda n:(n//5+(0 if n%5==2 else 1))%2            # n>=2, n%5 in 0,2,3
W=lambda M:[''.join(t) for l in range(M+1) for t in itertools.product('.X',repeat=l) if 'XXX' not in ''.join(t) and not ''.join(t).startswith('XX')]
leg=lambda s:'XXX' not in s
def isopt(a,b): return len(a)==len(b) and sum(x!=y for x,y in zip(a,b))==1 and b.count('X')==a.count('X')+1 and leg(b)
cnt=0
def case(opt,target,rep=None):
    """opt has value != target: either known value (rep None) or a legal reply of value target"""
    global cnt; cnt+=1
    if not leg(opt): return
    assert G(opt)!=target,(opt,target)
    if rep is not None: assert isopt(opt,rep) and G(rep)==target,(opt,rep,target,G(rep))
V=W(5)
def endlaw(n,v):
    T=G('..X'+v)^D(n); assert G(e(n)+'X'+v)==T
    B=lambda *g:'X'.join([e(x) for x in g])+'X'+v
    for c in range(n):
        d=n-1-c;r=(c%5,d%5)
        if d==0: case(B(c,0),T); assert E(n-2)==D(n); continue      # paired with [2X..]->[1XX..]
        if d==1 and n%5!=3 or (d==1 and c%5==1):
            assert G(e(n-2)+'X')==D(n) ; case(B(c,1),T); continue    # paired with [2X..]->[X1X..]
        if d%5==4: case(B(c,d),T); assert G(B(c,d))==G(e(c)+'X..')^G('..X'+v)^(d//5%2); continue
        if c==0 and d%5==2: case(B(c,d),T); continue
        if r in((4,2),(0,2),(2,2)): rep=B(c-2,1,d) if c>=2+(r[0]==2 and 0) and c>=2 else None
        elif r in((4,3),(3,3),(1,3)): rep=B(c-1,0,d)
        elif r==(1,1): rep=B(c-1,0,d)
        elif r in((4,0),(1,0),(2,0)): rep=B(c,0,d-1)
        elif r in((0,1),(3,1)): rep=B(c,1,d-2)
        else: raise Exception((n,c,d))
        case(B(c,d),T,rep)
for n in range(3,24):
    if n%5 in(0,2,3):
        for v in V: endlaw(n,v)
def V2(b): return 2 if b%10 in(1,4) else 3
def V0(b): return 3 if b%10==4 else 2
S=lambda *g:'X'.join(e(x) for x in g)
def low(o,vals): 
    s={G(x) for x in o}; assert set(range(vals))<=s,(o,vals,s)
for b in range(1,27):
    if b%10 not in(1,4,6,9): continue
    g=V2(b); assert G(S(2,b))==g; case(S(0,1,b),g); case(S(1,0,b),g)
    for c in range(b):
        d=b-1-c;o=S(2,c,d);r=c%5
        if c in(0,1) or r==4: case(o,g)
        elif r==0 and d==0: case(o,g,S(1,0,c,0))
        elif r in(0,2): case(o,g,S(2,c,0,d-1) if d else S(2,c-1,0,0) if False else S(2,c,0,d-1)) if d else None
        elif r in(1,3): case(o,g,S(2,c-1,0,d))
    low([S(1,0,b),S(2,0,b-1)]+([S(2,4,b-5)] if b>5 else []),g)
    if b%10 in(4,9):
        g=V0(b); assert G(S(0,b))==g
        for c in range(b):
            d=b-1-c;o=S(0,c,d);r=c%5
            if c in(0,1) or r in(2,4): case(o,g)
            elif r==0: case(o,g,S(0,c,0,d-1))
            elif r==1: case(o,g,S(0,c-1,0,d))
            elif d>0: case(o,g,S(0,0,c-1,d))
            elif c>3: case(o,g,S(0,c-4,3,0))
            else: case(o,g)
        low([S(0,0,b-1),S(0,1,b-2)]+([S(0,2,b-3)] if g==3 else []),g)
for a in range(1,27):
    for b in range(1,a+1):
        if a%5 in(1,4) and b%5 in(1,4) and a>5 and a+b<30:
            low([S(a-1,0,b) if 0 else S(a,0,b-1),S(a-1,0,b),S(a-5,4,b)],2)
print('all',cnt,'cases ok')
