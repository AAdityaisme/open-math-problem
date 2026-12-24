"""Recompute the four sequences from their definitions, compare with the OEIS b-files, test the claims."""
from fractions import Fraction as Q
from math import comb
import mpmath as mp
mp.mp.dps=60
def b(a): return {int(l.split()[0]):int(l.split()[1]) for l in open(f'b{a}.txt') if l.strip() and l[0]!='#'}
def cmp(name,a):
    d=b(name); bad=[n for n in d if n in a and a[n]!=d[n]]
    print(name,'compared',sum(n in a for n in d),'mismatches',len(bad),bad[:5])
N=40000; a={}; k=1
for n in range(1,N+1):                      # least k, monotone start is justified since P(n+1,k) => P(n,k)
    while not mp.cos(mp.pi/k)+mp.mpf(1)/(k*n)>1: k+=1
    a[n]=k
cmp(248359,a); print('steps',{a[n+1]-a[n] for n in range(1,N)})
def least(T,th,N,k0):
    a={};k=k0
    for n in range(1,N+1):
        while not T(k)<th(n): k+=1
        a[n]=k
    return a
# A247983, exact: S to 6000 terms with tail < 2^-6000
M=2300; tail=[0]*(M+1); mp.mp.dps=900; tail[M]=mp.mpf(1)/((M+1)*mp.mpf(2)**M)
for h in range(M,0,-1): tail[h-1]=tail[h]+mp.mpf(1)/(h*mp.mpf(2)**h)
print('log2 err',mp.nstr(tail[0]-mp.log(2),3))
w=lambda k:tail[k]
a=least(w,lambda n:mp.mpf(2)**-n,2100,1); cmp(247983,a)
rep=[n for n in range(1,2100) if a[n]==a[n+1]]; print(rep, rep==[2**(j+1)+j-1 for j in range(0,11) if 2**(j+1)+j-1<2100])
F=[0,1]
while len(F)<3000:F.append(F[-1]+F[-2])
t=[mp.mpf(0)]*3000
for h in range(2999,0,-1): t[h-1]=t[h]+mp.mpf(1)/F[h]
a=least(lambda k:t[k],lambda n:mp.mpf(2)**-(n+1),1500,1); cmp(248178,a); print({a[n+1]-a[n] for n in range(1,1500)})
t=[mp.mpf(0)]*2600
for h in range(2599,0,-1): t[h-1]=t[h]+mp.mpf(1)/comb(2*h,h)
print('r err',mp.nstr(t[0]-(mp.mpf(1)/3+2*mp.pi/mp.sqrt(243)),3))
a=least(lambda k:t[k],lambda n:mp.mpf(3)**-n,1800,1); cmp(248148,a); print({a[n+1]-a[n] for n in range(1,1800)})
