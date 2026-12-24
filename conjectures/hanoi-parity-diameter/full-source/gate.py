# m small discs (m = n-2, own class = parity of m). Case q: home -> N2, n: N1 -> P (either order).
# gates: Gq = {others N1, own in {N1,home}} for q home->N2 ; Gn = {own N2, others in {N2,home}} for n N1->P
import sys
from ecc import bfs,show
from collections import deque
from itertools import product
def mbfs(n,src):   # multi-source with offsets
    w=[3**i for i in range(n)];N=3**n;INF=10**9;e=[INF]*N;B={}
    for s,c in src.items(): B.setdefault(c,[]).append(s);e[s]=min(e[s],c)
    c=min(B)
    while B:
        L=B.pop(c,[])
        for s in L:
            if e[s]!=c: continue
            top=[99]*4;d=[]
            for i in range(n):
                x=s//w[i]%3;d.append(x);r=x if x<2 else 2+(i+1)%2
                if top[r]==99: top[r]=i
            for i in range(n):
                r=d[i] if d[i]<2 else 2+(i+1)%2
                if top[r]!=i: continue
                for p in range(3):
                    r2=p if p<2 else 2+(i+1)%2
                    if p!=d[i] and top[r2]>i:
                        u=s+(p-d[i])*w[i]
                        if e[u]>c+1: e[u]=c+1;B.setdefault(c+1,[]).append(u)
        c+=1
        if B and c<min(B): c=min(B)
    return e
def states(m,own,oth):
    return [sum(d*3**i for i,d in enumerate(t)) for t in product(*[(own if (m-1-i)%2==0 else oth) for i in range(m)])]
from seqs import b
for m in range(1,int(sys.argv[1])+1):
    n=m+2;Gq=states(m,(0,2),(0,));Gn=states(m,(1,),(1,2))
    eq=mbfs(m,{g:0 for g in Gq});en=mbfs(m,{g:0 for g in Gn})
    # order A: s ->Gq, q, ->Gn, n, ->t
    f=mbfs(m,{g:eq[g] for g in Gq}); g2=mbfs(m,{g:0 for g in Gn})
    print("n",n,"a_n",2*b[n-1]+1,"a_{n-2}",2*b[m-1]+1,"b_m",b[m],"max d(.,Gq)",max(eq),show(m,eq.index(max(eq))),"max d(.,Gn)",max(en),show(m,en.index(max(en))),"min d(Gq,Gn)",min(en[g] for g in Gq),"max over Gq of d(g,Gn)",max(en[g] for g in Gq))
