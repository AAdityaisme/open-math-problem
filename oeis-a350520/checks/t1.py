# Test of the "symbol" lemma (PROOF.md, Lemma B4) on random monic f of degree n=2^e over F_2.
# polys as int bitmasks. Checks: J_f inside powers of two; deg D^j(f o f) <= (n^2-j)*Theta with
# equality exactly for j = k^2, k in J_f or k = n.
import random, sys
from fractions import Fraction
def pmul(a,b):
    r=0
    while b:
        if b&1: r^=a
        a<<=1; b>>=1
    return r
def comp(f,g):
    acc=0
    for k in range(f.bit_length()-1,-1,-1):
        acc=pmul(acc,g)^((f>>k)&1)
    return acc
def hasse(f,k):
    r=0
    for j in range(k,f.bit_length()):
        if (f>>j)&1 and (j&k)==k: r|=1<<(j-k)   # C(j,k) odd iff k subset of j (Lucas)
    return r
deg=lambda p:p.bit_length()-1
random.seed(1); bad=0; tot=0
for n in (4,8,16):
    for trial in range(400 if n<16 else 60):
        f=(1<<n)|random.getrandbits(n)
        if trial%3==0: f&=~random.getrandbits(n)|(1<<n)   # sparser samples too
        if hasse(f,1)==0: continue
        c={k:hasse(f,k) for k in range(1,n)}
        th=max(Fraction(deg(c[k]),n-k) for k in c if c[k])
        J={k for k in c if c[k] and Fraction(deg(c[k]),n-k)==th}
        assert all(k&(k-1)==0 for k in J), (n,f,J)
        F=comp(f,f); tot+=1
        want={k*k for k in J}|{n*n}
        for j in range(1,n*n+1):
            D=hasse(F,j)
            if D==0: 
                if j in want: bad+=1
                continue
            lhs=Fraction(deg(D)); rhs=(n*n-j)*th
            if lhs>rhs or ((lhs==rhs)!=(j in want)): bad+=1; print('FAIL',n,bin(f),j,lhs,rhs)
print('tested',tot,'bad',bad)
