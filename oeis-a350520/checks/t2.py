# Numerical tests for PROOF.md section 4:
#  (t2) top slope of a composite: Theta(u o w) = max(Theta(u), Theta(w))   (2-power degrees, separable)
#  (t3) Lemma B': for G = P o s o P, N = deg P = 2^e, any s: with Theta = Theta(P), a_j = deg D^jP on J_P,
#       deg D^i G <= (deg G - i)*Theta, with equality exactly at the exponents predicted by the symbol
#       product  JP(z)^2 * S(z)  (if Lambda = k*Theta)  or  z^e * S(z) * JP(z)  (if Lambda > k*Theta).
import random
from fractions import Fraction as Fr
def pmul(a,b):
    r=0
    while b:
        if b&1: r^=a
        a<<=1; b>>=1
    return r
def comp(f,g):
    acc=0
    for k in range(f.bit_length()-1,-1,-1): acc=pmul(acc,g)^((f>>k)&1)
    return acc
def hasse(f,k):
    r=0
    for j in range(k,f.bit_length()):
        if (f>>j)&1 and (j&k)==k: r|=1<<(j-k)
    return r
deg=lambda p:p.bit_length()-1
def theta(f):
    n=deg(f); c=[(k,hasse(f,k)) for k in range(1,n)]
    c=[(k,d) for k,d in c if d]
    return max(Fr(deg(d),n-k) for k,d in c) if c else None
def rnd(n,sep=True):
    while True:
        f=(1<<n)|random.getrandbits(n)
        if not sep or hasse(f,1): return f
random.seed(7)
bad=0;tot=0
for _ in range(400):
    u=rnd(random.choice([2,4,8])); w=rnd(random.choice([2,4,8]))
    tu,tw=theta(u),theta(w)
    if tu is None or tw is None: continue
    tot+=1
    if theta(comp(u,w))!=max(tu,tw): bad+=1; print('t2 FAIL',bin(u),bin(w))
print('t2 tested',tot,'bad',bad)
bad=0;tot=0
for _ in range(300):
    N=random.choice([2,4,8]); k=random.choice([1,2,3,4,5,6])
    P=rnd(N); s=rnd(k,sep=False)
    if hasse(s,1)==0: continue
    th=theta(P)
    if th is None or th>=1: continue
    JP={j for j in range(1,N) if hasse(P,j) and Fr(deg(hasse(P,j)),N-j)==th}|{N}
    lam=max(Fr(deg(hasse(s,i)))+i*th for i in range(1,k+1) if hasse(s,i))
    Is={i for i in range(1,k+1) if hasse(s,i) and Fr(deg(hasse(s,i)))+i*th==lam}
    assert all(i&(i-1)==0 for i in Is)
    cnt={}
    if lam==k*th:
        for j in JP:
            for i in Is:
                for l in JP: cnt[j*i*l]=cnt.get(j*i*l,0)^1
    else:
        for i in Is:
            for l in JP: cnt[N*i*l]=cnt.get(N*i*l,0)^1
    want={e for e,v in cnt.items() if v}
    G=comp(P,comp(s,P)); dG=deg(G)
    # top weight: term j=N: N*(k-part) ; total weight W = max over i of deg(D^iG)+i*th
    W=max(Fr(deg(hasse(G,i)))+i*th for i in range(1,dG+1) if hasse(G,i))
    got={i for i in range(1,dG+1) if hasse(G,i) and Fr(deg(hasse(G,i)))+i*th==W}
    tot+=1
    if got!=want: bad+=1; print('t3 FAIL',N,k,bin(P),bin(s),sorted(got),sorted(want))
print('t3 tested',tot,'bad',bad)
