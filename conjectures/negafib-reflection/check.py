"""Check A356326's b-file, the reflection conjecture and the top-index swap lemma. Usage: python3 check.py b356326.txt [K]"""
import sys
F=[0,1]
while len(F)<60: F.append(F[-1]+F[-2])
w=lambda i:F[i] if i%2 else -F[i]
def rep(v):
    """negaFibonacci index set, from the interval lemma: indices <=k cover [1-F(k+1),F(k)] (k even), [1-F(k),F(k+1)] (k odd)."""
    s=set()
    while v:
        k=1
        while not ((1-F[k]<=v<=F[k+1]) if k%2 else (1-F[k+1]<=v<=F[k])): k+=1
        s.add(k); v-=w(k)
    return s
def a(n): return sum(map(w,rep(n)&rep(-n)))
K=int(sys.argv[2]) if len(sys.argv)>2 else 24
A=[a(n) for n in range(F[K+1]+1)]
for n in range(-3000,3001):
    s=rep(n); assert sum(map(w,s))==n and not any(i+1 in s for i in s) and all(i>=1 for i in s)
b=[tuple(map(int,l.split())) for l in open(sys.argv[1]) if l.strip() and l[0]!='#']
assert all(A[n]==v for n,v in b if n<len(A)); print("b-file terms matched:",sum(n<len(A) for n,_ in b),"of",len(b))
for k in range(K+1):
    for m in range(F[k+1]-F[k]+1): assert A[F[k]+m]==A[F[k+1]-m],(k,m)
print("reflection true for k = 0 ..",K)
for k in range(1,19):
    for n in range(F[k],F[k+1]+(k%2)):
        N=F[k+2]-n
        S,T=(rep(n),rep(-N)) if k%2 else (rep(-n),rep(N))
        assert max(S)==k and T==S-{k}|{k+1},(k,n)
print("swap lemma true for k = 1 .. 18")
