"""Literal greedy A309252; checks a(n+1)=a(n)+3 iff n not in {1} u {7*2^k-3}, and the block closed form."""
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 200000
a=[0,1,2]; S={1,2}
low=1
while len(a)<=N:
    while low in S: low+=1
    t=a[-1]; k=low
    while k in S or abs(k-t) in S: k+=1
    a.append(k); S.add(k)
exc={1}|{7*2**k-3 for k in range(60)}
assert all((a[n+1]==a[n]+3)==(n not in exc) for n in range(1,N)), "conjecture"
for k in range(60):
    s=7*2**k-3
    for i in range(7*2**k):
        if s+1+i>N: break
        assert a[s+1+i]==s+3*i,(k,i)
print("ok",N,a[1:30])
