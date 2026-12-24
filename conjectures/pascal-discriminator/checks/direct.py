"""Literal OEIS definition: least k>=1 with all C(n,j), j<=n//2, pairwise incongruent mod k. Compare with OEIS b-file, then a(2^k-1)."""
import sys, urllib.request
from math import comb
def disc(n):
    row=[comb(n,j) for j in range(n//2+1)]; m=1
    while len({x%m for x in row})<len(row): m+=1
    return m
b=dict(tuple(map(int,l.split()[:2])) for l in open(sys.argv[1]) if l.strip() and l[0]!='#')
bad=[n for n in range(301) if disc(n)!=b[n]]; print('b-file mismatches n<=300:',bad)
for k in range(1,12): print(k,disc(2**k-1),2**k,disc(2**k-1)==2**k,flush=True)
