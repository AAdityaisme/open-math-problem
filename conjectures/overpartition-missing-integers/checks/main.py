# main claim by direct series: k<=60, N<=250 (4N<=1000), mod 256
import numpy as np
L=1001;MOD=1<<10
def mul(a,b):
    return np.convolve(a,b)[:L]%MOD
F=np.zeros(L,dtype=np.int64);F[0]=1
for j in range(1,L):
    G=F.copy();G[j:]+=3*F[:-j];F=G%MOD
    for i in range(j,L):F[i]=(F[i]-F[i-j])%MOD
P=F.copy();bad=[];sharp=set()
for k in range(1,61):
    if k>1:P=mul(P,F)
    for N in range(1,251):
        x=int(P[4*N]-P[N])
        if k%4==1 and N%8 in(3,5):
            if x%32:bad.append((k,N))
            if x%64:sharp.add(k)
        if k%8==4 and N%8==5:
            if x%128:bad.append((k,N))
            if x%256:sharp.add(k)
print("bad",bad,"next power fails for",len(sharp),"k")
