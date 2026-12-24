# Independent check, stdlib only: true sequence from the definition, every length L from 1 up, k-search on pentagonal numbers directly.
import sys
from math import isqrt
sys.set_int_max_str_digits(0)
pent=lambda k:k*(3*k-1)//2
def least(P):
    L=1
    while True:
        base=P*10**L; lo=base+10**(L-1); hi=base+10**L-1
        k=(1+isqrt(1+24*lo))//6-1; k=max(k,1)
        while pent(k)<lo: k+=1
        assert k==1 or pent(k-1)<lo
        if pent(k)<=hi: return L,k,pent(k)-base
        L+=1
P=0;prev=None
for n in range(1,16):
    L,k,a=least(P)
    f=None
    if n>=7: f=((12*prev+5)*10**(7*2**(n-6))+11)//12
    newP=int(str(P)+str(a)) if P else a
    assert newP==pent(k)
    print(n,"len",L,"formula", None if f is None else (f==a,len(str(f))), a if L<30 else str(a)[:20]+".."+str(a)[-20:],flush=True)
    P14,P=P,newP; prev=a
