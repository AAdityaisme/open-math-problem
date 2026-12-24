from itertools import count
def sig(k): return list(range(1,k+2))+list(range(k,1,-1))
# direct: build the word, compare record positions with partial sums
w=[1]
for _ in range(10): w=[x for k in w for x in sig(k)]
best=0; rec=[]
for i,x in enumerate(w,1):
    if x>best: best=x; rec.append((i,x))
N=300
S=[1]
for n in range(N): S.append(S[n]+sum(S[i]*S[n-i] for i in range(n+1)))
s=[1]+[S[n]//2 for n in range(1,N+1)]
T=[];t=0
for x in s: t+=x; T.append(t)
print(len(w),[p for p,_ in rec],[p for p,_ in rec]==T[:len(rec)],all(x==i+1 for i,(p,x) in enumerate(rec)))
# length lemma: |sigma^n(k)| = [x^n] S^k
pw=S[:12]
for k in range(1,8):
    v=[k]; L=[]
    for n in range(7): L.append(len(v)); v=[x for a in v for x in sig(a)]
    assert L==pw[:7],(k,L,pw)
    pw=[sum(pw[i]*S[n-i] for i in range(n+1)) for n in range(12)]
print('length lemma ok k<=7,n<=6')
# exact to m = N via A_n(i)=|sigma^n(1..i)|
A=list(range(N+3)); P=[0]*(N+1)
for n in range(N):
    for i in range(1,N-n+1): P[n+i]+=A[i]
    B=[0]*len(A)
    for i in range(1,len(A)-1): B[i]=B[i-1]+A[i+1]+A[i]-A[1]
    A=B[:-1]
print('position of letter m+1 = partial sum, all m <=',N,all(1+P[m]==T[m] for m in range(N+1)))
b=[int(l.split()[1]) for l in open('oeis/b104858.txt') if l.strip() and l[0]!='#']
print('b-file terms matched',len(b),b==T[:len(b)])
