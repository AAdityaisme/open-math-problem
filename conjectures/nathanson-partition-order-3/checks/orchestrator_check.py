# Independent check of the order-3 rule (written by the orchestrator, not from the agent's scripts).
import itertools, sys
LOG=16; N=1<<LOG; MASK=(1<<(N+1))-1
def elems(chi):
    cls=[[b for b in range(LOG) if chi(b)==c] for c in range(3)]
    A=set()
    for W in cls:
        for r in range(1,len(W)+1):
            for F in itertools.combinations(W,r): A.add(sum(1<<i for i in F))
    return sorted(a for a in A if a<=N)
def sum3(B):
    m=0
    for b in B: m|=1<<b
    s2=0
    for b in B: s2|=m<<b
    s2&=MASK; s3=0
    for b in B: s3|=s2<<b
    return s3&MASK
def last_gap(B):          # largest n<=N not a sum of three elements of B
    miss=(~sum3(B))&MASK
    return miss.bit_length()-1
def rule(chi,L=40):       # returns a witness p or None
    for X in range(3):
        for Y in range(3):
            if X==Y: continue
            if any(chi(b)==Y and (b==0 or chi(b-1)!=X) for b in range(L)): continue
            Z=3-X-Y
            for p in range(L):
                if chi(p)==X and (chi(p+1)==X or (p>=1 and chi(p+1)==Z)): return p
    return None
tested=nonmin=minimal=0; bad=[]
for per in range(3,7):
    for body in itertools.product(range(3),repeat=per):
        if len(set(body))<3: continue
        for pl in ([0,1,2] if per<=4 else [0]):
            for pre in itertools.product(range(3),repeat=pl):
                chi=lambda b,pre=pre,body=body: pre[b] if b<len(pre) else body[(b-len(pre))%len(body)]
                A=elems(chi); p=rule(chi); tested+=1
                if p is not None:
                    nonmin+=1; a=1<<(p+1)
                    g=last_gap([x for x in A if x!=a])
                    if a not in A or g>(1<<(p+3)): bad.append(('nonmin',pre,body,p,g))
                else:
                    minimal+=1
                    for a in A:
                        if a>=512: break
                        g=last_gap([x for x in A if x!=a])
                        if g<=N//4: bad.append(('min',pre,body,a,g)); break
print('tested',tested,'rule says non-minimal',nonmin,'minimal',minimal,'mismatches',len(bad))
for b in bad[:20]: print(b)
