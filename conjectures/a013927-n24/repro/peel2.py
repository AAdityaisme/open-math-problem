import sys
from core import *
from peel import apply, peel
def rpeel(s,n,K,half,waves):
    for k in range(n,n-K,-1):
        for rep in range(2):
            if half and k==n-K+1 and rep==1: break
            as_=[i+1 for i in range(0,k-1) if s[i][1]==k]
            if not as_: return None
            a=max(as_); t=apply(s,n,'R',a,k)
            if t is None: return None
            s=t; waves.append(('R',a,k))
    return s
if __name__=='__main__':
    n=int(sys.argv[1])
    for K in range(1,n):
        for h in (False,True):
            s,w=peel(n,K,h)
            if s is None: continue
            for K2 in range(0,n):
                for h2 in (False,True):
                    if K2==0 and h2: continue
                    ww=list(w); t=rpeel(s,n,K2,h2,ww) if K2 else s
                    if t is None: continue
                    print(K,h,K2,h2,','.join(f"{k}{a}-{b}" for k,a,b in ww))
