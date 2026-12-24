import re,sys
from mpmath import mp,mpf,pi
mp.dps=50
K=3000
v={1:mpf(0),2:mpf(1)}
for n in range(3,2*K+4): v[n]=v[n-1]/(n-2)+v[n-2]
e={971:[4*k/v[2*k]**2-pi for k in range(1,K+1)],973:[pi-(4*k+2)/v[2*k+2]**2 for k in range(1,K+1)]}
for s in e:
    a=[];k=0
    for n in range(1,3001):
        while not e[s][k]<mpf(1)/n: k+=1
        a.append(k+1)
    b=[tuple(map(int,l.split())) for l in open(f'/Users/aadi/code/conjectures-scratch/wallis-least-k/b247{s}.txt') if re.match(r'^\d+ \d+',l)]
    gap=min(1/e[s][i+1]-1/e[s][i] for i in range(K-1))
    print(s,'b-file terms',len(b),'mismatches',sum(a[n-1]!=x for n,x in b),'diffs',sorted({a[i+1]-a[i] for i in range(len(a)-1)}),'min reciprocal gap',mp.nstr(gap,10))
