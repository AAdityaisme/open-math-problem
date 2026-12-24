# Exact checks of the six claims. Definitions are the literal OEIS ones; b-files compared where fetched.
import math
def data(a):
    t=open(f"/Users/aadi/code/conjectures-scratch/light-bundle-b/oeis/{a}.txt").read()
    s="".join(l.split(None,2)[2].strip() for l in t.splitlines() if l[:2] in("%S","%T","%U"))
    return [int(x) for x in s.strip(",").split(",")]
sq=lambda m: math.isqrt(m)**2==m
def divs(n):
    d=[i for i in range(1,math.isqrt(n)+1) if n%i==0]; return d+[n//i for i in d]
prime=lambda n:n>1 and all(n%i for i in range(2,math.isqrt(n)+1))
A=[k for k in range(5000) if all(sq(d-1) for d in divs(k*k+1))]
D=data("A391137"); assert A[:len(D)]==D
assert A==[k for k in range(5000) if k in(0,3) or prime(k*k+1)]; print("A391137 ok k<5000")
def a(n):
    b=0
    for k in range(n,0,-1): b=b-k if b>=k else b+k
    return b
v=[a(n) for n in range(6000)]; D=data("A374318"); assert v[:len(D)]==D
assert set(v)<={0,1,2} and all((v[n]==1)==(n%4 in(1,2)) for n in range(6000)); print("A374318 ok n<6000")
def step(n):
    c=0;d=0
    while c<2:
        d+=1
        if n%d: c+=1
    return n+d
def orb(s,N):
    r=[s]
    while len(r)<N:r.append(step(r[-1]))
    return [None]+r
o=orb(5,20000);p=orb(1,20001)
assert o[1:len(data("A140488"))+1]==data("A140488") and p[1:len(data("A140485"))+1]==data("A140485")
assert all(o[n]==p[n+1] for n in range(3,20001)); assert all(o[n+98]==o[n]+420 for n in range(9,19900))
print("A140488 ok; n=8:",o[106]==o[8]+420,"; joins A140485: a488(n)=a485(n+1), n>=3")
N=40
def mul(f,g):
    r=[0]*N
    for i,x in enumerate(f):
        if x:
            for j in range(N-i): r[i+j]+=x*g[j]
    return r
def inv(f):
    r=[0]*N;r[0]=1
    for n in range(1,N): r[n]=-sum(f[i]*r[n-i] for i in range(1,n+1))
    return r
A=[1]+[0]*(N-1)
for _ in range(N):
    B=[0]*N;P=[1]+[0]*(N-1)
    for n in range(N):
        if n: P=mul(P,inv([1]+[-n*A[i-1] for i in range(1,N)]))
        for i in range(N-n): B[i+n]+=P[i]
    if B==A: break
    A=B
D=data("A225294"); m=min(N,len(D)); assert A[:m]==D[:m]
assert all(x%2==0 for x in A[2:]); print("A225294 ok n<",N)
m=[m for m in range(1,200000) if (pow(2,m+1,m*(m+1))-2)%(m*(m+1))==0]
D=data("A272934"); assert m[:min(len(m),len(D))]==D[:len(m)]; assert all(x%4==2 for x in m[1:]); print("A272934 ok",len(m))
