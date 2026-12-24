# closed form vs the literal greedy
from greedy import greedy
N=4000; a=greedy(N); pos=set(); j=0
while 20+j*(j+9)//2<=N or j<5:
    pos|={20+j*(j+9)//2,21+j*(j+11)//2}; j+=1
assert a[:16]==[1,1,4,4,1,1,4,4,6,2,2,4,2,2,2,6]
assert all(a[n-1]==(4 if n in pos else 2) for n in range(17,N+1)); print("ok",N,"terms")
