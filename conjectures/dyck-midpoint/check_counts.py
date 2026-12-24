"""Brute-force check of both statements from the definitions, against the OEIS terms. Usage: check_counts.py"""
from collections import Counter
from itertools import permutations, combinations
A112412=[1,1,2,5,12,30,82,237,708,2188,6980]
A132889=[0,1,3,11,39,144,530,1987]

def dyck(n):
    st=[('',0)]
    for i in range(2*n):
        st=[(p+c,h+d) for p,h in st for c,d in(('U',1),('D',-1)) if 0<=h+d<=2*n-i-1]
    return [p for p,_ in st]

def short(p,s):
    """Start abscissas of maximal runs of s of length one."""
    return [i for i in range(len(p)) if p[i]==s and p[i-1:i]!=s and p[i+1:i+2]!=s]

for n,want in enumerate(A112412):
    a=Counter();b=Counter()
    for p in dyck(n):
        a[len(short(p,'U'))-len(short(p,'D'))]+=1
        pk=[x for x in range(1,2*n) if p[x-1]=='U' and p[x]=='D']
        b[sum(x<n for x in pk)-sum(x>n for x in pk)]+=1
    assert a==b and a[0]==want,n
    print('A112412',n,a[0],dict(sorted(a.items())))

def lis(q):
    t=[]
    for x in q:
        t.append(1+max((t[j] for j in range(len(t)) if q[j]<x),default=0))
    return max(t,default=0)

for n,want in enumerate(A132889):
    L=sum(lis(q) for q in permutations(range(n)) if not any(q[i]>q[j]>q[k] for i,j,k in combinations(range(n),3)))
    R=sum(sum(i>=n+1 for i in short(p,'U')) for p in dyck(n+1))
    assert L==R==want,(n,L,R,want)
    print('A132889',n,L)
