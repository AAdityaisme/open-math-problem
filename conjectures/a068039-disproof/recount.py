# Independent recount of A068039 vs Barker's empirical g.f.
from fractions import Fraction
from math import gcd
from itertools import combinations
M=18; N=80
def dp(N):
    v=[1]+[0]*(M-1); out=[1]
    for n in range(1,N+1):
        v=[v[r]+v[(r-n)%M] for r in range(M)]; out.append(v[0])
    return out
a=dp(N)
num=[1,-1,-1,-3,1,1,1,6,4,0,-6,-1,3,-8,-4,8,-1,-6,-12,12,2,6,16,6,-18,-32,-8,16,12,2,-6,16,8,-16,2,12]
num=[-c for c in num]
den=[1]
for k in (1,3,6,9,18):
    f=[0]*(k+1); f[0]=-1; f[k]=2
    den=[sum(den[i]*f[j-i] for i in range(len(den)) if 0<=j-i<len(f)) for j in range(len(den)+k)]
s=[]
for n in range(N+1):
    c=(num[n] if n<len(num) else 0)-sum(den[j]*s[n-j] for j in range(1,min(n,len(den)-1)+1))
    assert c%den[0]==0; s.append(c//den[0])
phi=lambda d: sum(1 for k in range(1,d+1) if gcd(k,d)==1)
kp=lambda n: sum(phi(d)*2**(n//d) for d in range(1,M+1) if M%d==0 and d%2)//M
# meet-in-the-middle brute count at 36 (2^18 x 2^18 by residues)
def brute(n):
    A=list(range(1,n//2+1)); B=list(range(n//2+1,n+1))
    def hist(xs):
        h=[0]*M
        for mask in range(1<<len(xs)):
            t=0
            for i,x in enumerate(xs):
                if mask>>i&1: t+=x
            h[t%M]+=1
        return h
    ha,hb=hist(A),hist(B)
    return sum(ha[r]*hb[(-r)%M] for r in range(M))
first=[n for n in range(N+1) if a[n]!=s[n]]
print("first diffs",first[:6])
print("n=36 dp",a[36],"gf",s[36],"KP",kp(36),"brute",brute(36))
data=[1,1,1,1,1,1,3,8,16,30,58,115,229,456,912,1824,3643,7286,14572,29132,58262,116522,233024,466048,932096,1864150,3728300,7456600,14913112,29826220,59652436,119304704,238609408,477218816,954437292,1908874584]
print("data matches dp 0..35:",a[:36]==data,"gf:",s[:36]==data)
print("den",den)
