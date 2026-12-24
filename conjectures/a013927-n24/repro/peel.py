import sys
from core import *
def apply(s,n,k,a,b):
    for i in wave_bounds(k,a,b):
        s=move(s,i,n)
        if s is None: return None
    return s
def peel(n,K,half=False):
    s=start(n); waves=[]
    for k in range(1,K+1):
        for rep in range(2):
            if half and k==K and rep==1: break
            bs=[i+1 for i in range(k,n) if s[i][0]==k]
            if not bs: return None,None
            b=min(bs); t=apply(s,n,'W',k,b)
            if t is None: return None,None
            s=t; waves.append(('W',k,b))
    return s,waves
if __name__=='__main__':
    n=int(sys.argv[1])
    for K in range(1,n):
        for half in (False,True):
            s,w=peel(n,K,half)
            if s is None: print(K,half,'illegal'); continue
            print(K,half,','.join(f"{k}{a}-{b}" for k,a,b in w))
