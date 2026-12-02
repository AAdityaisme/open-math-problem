# Exhaustive check of the twisted statement: P s P = Q s Q  =>  P - Q constant  (small degrees, F_2)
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
bad=0
for N,ks in ((2,range(1,7)),(3,range(1,5)),(4,range(1,5)),(5,(1,2)),(6,(1,2)),(8,(1,2))):
    for k in ks:
        cnt=0
        for slow in range(1<<k):
            s=(1<<k)|slow
            seen={}
            for low in range(1<<N):
                P=(1<<N)|low
                G=comp(P,comp(s,P))
                if G in seen:
                    for Q in seen[G]:
                        cnt+=1
                        if (P^Q)>1: bad+=1; print('NONTRIVIAL',N,k,bin(P),bin(Q),bin(s))
                    seen[G].append(P)
                else: seen[G]=[P]
        print('N',N,'k',k,'twisted collisions',cnt,flush=True)
print('bad',bad)
