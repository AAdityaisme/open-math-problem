# Exact check, plain Python ints. Reduction mod r^2 = r + c is the ring map Z[x] -> Z[r]/(r^2-r-c);
# elements are pairs (u0,u1) = u0 + u1*r. Compare with OEIS data, full b-file, and the claimed g.f. (series by long division).
import json, sys, re
from fractions import Fraction
def M(c):
    mul=lambda a,b:(a[0]*b[0]+c*a[1]*b[1], a[0]*b[1]+a[1]*b[0]+a[1]*b[1])
    def pw(v,n):
        r=(1,0)
        while n:
            if n&1: r=mul(r,v)
            v=mul(v,v); n>>=1
        return r
    return mul,pw
add=lambda a,b:(a[0]+b[0],a[1]+b[1]); sc=lambda k,a:(k*a[0],k*a[1])
X=(0,1)
def fibpoly(c,n):
    mul,_=M(c); a,b=(0,0),(1,0)
    for _ in range(n): a,b=b,add(mul(X,b),a)
    return a
def chebU(c,n):
    mul,_=M(c); a,b=(1,0),(0,2)
    if n==0: return a
    for _ in range(n-1): a,b=b,add(mul((0,2),b),sc(-1,a))
    return b
def halfsum(c,k,n):
    _,pw=M(c); s=add(pw((k,1),n),pw((-k,1),n)); assert s[0]%2==0 and s[1]%2==0; return (s[0]//2,s[1]//2)
def tri(c,i,j):
    _,pw=M(c); return add(add((1,0),pw(X,i)),pw(X,j))
E=[('A192232',lambda n:fibpoly(1,n)[0]),('A192235',lambda n:chebU(1,n)[0]),
 ('A192352',lambda n:halfsum(1,1,n-1)[0]),('A192353',lambda n:halfsum(1,2,n-1)[0]),('A192354',lambda n:halfsum(1,2,n-1)[1]),
 ('A192355',lambda n:halfsum(2,2,n-1)[0]),('A192465',lambda n:tri(2,n,2*n)[0]),('A192468',lambda n:tri(3,n,2*n)[0]),
 ('A192469',lambda n:tri(3,n,2*n)[1]),('A192471',lambda n:tri(1,n,2*n+1)[0]),('A192472',lambda n:tri(1,n,2*n+2)[0]),
 ('A192474',lambda n:tri(1,n+1,2*n)[0]),('A192475',lambda n:tri(1,n+1,2*n)[1])]
def poly(s):
    s=s.replace('^','**'); import ast
    return s
def series(expr,N):
    # expand numerator/denominator as integer polys via evaluation of a tiny polynomial class
    class P:
        def __init__(s,c): s.c=c
        def __add__(s,o): o=o if isinstance(o,P) else P([o]); n=max(len(s.c),len(o.c)); return P([(s.c[i] if i<len(s.c) else 0)+(o.c[i] if i<len(o.c) else 0) for i in range(n)])
        __radd__=__add__
        def __neg__(s): return P([-t for t in s.c])
        def __sub__(s,o): return s+(-(o if isinstance(o,P) else P([o])))
        def __rsub__(s,o): return (-s)+o
        def __mul__(s,o):
            o=o if isinstance(o,P) else P([o]); r=[0]*(len(s.c)+len(o.c)-1)
            for i,a in enumerate(s.c):
                for j,b in enumerate(o.c): r[i+j]+=a*b
            return P(r)
        __rmul__=__mul__
        def __pow__(s,k):
            r=P([1])
            for _ in range(k): r=r*s
            return r
        def __truediv__(s,o): return ('div',s,o)
    x=P([0,1])
    # split top-level "/" : expression form is NUM/(DEN) possibly with leading '-' ; evaluate numerator and denominators separately
    e=expr.replace('^','**')
    # turn a/b/c into a*(1/b)*(1/c) tracked as a fraction
    class F:
        def __init__(s,n,d): s.n,s.d=n,d
    def mk(v): return v if isinstance(v,F) else F(v if isinstance(v,P) else P([v]),P([1]))
    def fdiv(a,b): a,b=mk(a),mk(b); return F(a.n*b.d,a.d*b.n)
    def fmul(a,b): a,b=mk(a),mk(b); return F(a.n*b.n,a.d*b.d)
    P.__truediv__=lambda s,o:fdiv(s,o); P.__rtruediv__=lambda s,o:fdiv(o,s)
    F.__truediv__=lambda s,o:fdiv(s,o); F.__mul__=lambda s,o:fmul(s,o); F.__rmul__=lambda s,o:fmul(o,s)
    F.__neg__=lambda s:F(-s.n,s.d)
    v=mk(eval(e,{'x':x}))
    n,d=v.n.c+[0]*N,v.d.c
    assert d[0] in (1,-1)
    out=[]
    n=n[:N+1]+[0]*(N+1-len(n[:N+1]))
    for k in range(N+1):
        q=n[k]*d[0]  # d0=±1
        out.append(q)
        for j in range(1,len(d)):
            if k+j<=N: n[k+j]-=q*d[j]
    return out
claims={l.split()[0]:l.split('G.f.:')[1].split('[_')[0].split(' - _')[0].strip().rstrip('.') for l in open('claims.txt')}
N=int(sys.argv[1])
for A,f in E:
    d=json.load(open(f'oeis/{A}.json')); d=d[0] if isinstance(d,list) else d['results'][0]
    data=[int(t) for t in d['data'].split(',')]
    bf=[tuple(map(int,l.split())) for l in open(f'bfiles/b{A[1:]}.txt') if l.strip() and not l.startswith('#')]
    assert [i for i,_ in bf]==list(range(1,len(bf)+1))
    M_=max(N,len(bf)); seq=[f(n) for n in range(1,M_+1)]
    g=series(claims[A],M_)
    print(A,'data',seq[:len(data)]==data,len(data),'bfile',seq[:len(bf)]==[v for _,v in bf],len(bf),'gf',g[1:]==seq and g[0]==0,M_,flush=True)
