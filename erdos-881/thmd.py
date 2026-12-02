import numpy as np, sys, itertools
sys.path.insert(0, __import__('os').path.dirname(__file__))
from experiments import sums, digit_basis, random_basis
def rep3(n, A, Aset, avoid):
    """a representation of n as a sum of at most 3 elements of A avoiding `avoid` (0 allowed), or None"""
    for x in A:
        if x>n: break
        if x in avoid: continue
        for y in A:
            if y>n-x: break
            if y in avoid: continue
            z=n-x-y
            if z>=0 and z in Aset and z not in avoid: return (x,y,z)
    return None
X=int(sys.argv[1])
for name,A in {"base4":digit_basis(X,4,[0,1],[0,2]),"base9":digit_basis(X,9,[0,1,2],[0,3,6]),"random":random_basis(X,3.0,100)}.items():
    Aset=set(A); P=[a for a in A if a]
    S=[b for b in P if any(b-p in Aset and b-p>0 for p in P if p<b)]
    B=[]; forb=set()
    for b in S:
        if b<20 or b>X//2 or b in forb or (B and b<=2*B[-1]): continue
        split=next((p,b-p) for p in P if p<b and b-p in Aset and b-p>0 and p not in B and b-p not in B)
        trial=set(B)|{b}
        reps=[rep3(2*b,A,Aset,trial)]+[rep3(b+c,A,Aset,trial) for c in B]
        if any(r is None for r in reps): continue
        new=set(split)|{e for r in reps for e in r}
        if new & trial: continue
        B.append(b); forb|=new
    red=sums([a for a in A if a not in B],X,3); full=sums(A,X,3)
    s2=sums(A,X,2); N0=max([n for n in range(X+1) if not s2[n]],default=-1)+1
    lost=[n for n in range(N0,X+1) if not red[n]]
    print(f"{name}: |S|={len(S)} B={B} lost from 3(A\\B) in [N0={N0},X]: {lost[:10]}")
