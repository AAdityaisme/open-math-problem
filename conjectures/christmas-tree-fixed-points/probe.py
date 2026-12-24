# order-by-order; row = (first,len) insufficient, keep words
R=[[1]]; n=0; K=20
fix=[]
for k in range(K):
    N=[]
    if k<4: print(k,R)
    for r in R:
        for x in r:
            n+=1
            if x==n: fix.append(n)
        if len(r)>1: N.append([2*x for x in r[1:]])
        N.append([2*r[0]]+[2*x+1 for x in r])
    R=N
rr=lambda n:(n>>1)+((n&1)<<(n.bit_length()-1))
rl=lambda n:((n<<1)&((1<<n.bit_length())-1))|1
print(n,fix); print(fix==[m for m in range(1,n+1) if rr(m)==rl(m)])
