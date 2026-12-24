# compares three things: OEIS A008722 terms, Myers's b-file for A165075, and the family (a,b,c)
import re,sys
from collections import Counter
a=[int(t) for l in open('A008722.txt') if re.match(r'%[STU]',l) for t in l.split()[2].strip(',').split(',')]
T=lambda n: sum(1 for c in range(n//9+1) if (n-9*c)%2==0 for _ in range((n-9*c)//2+1))
assert a==[T(n) for n in range(len(a))]
def kap(x):
    d=[]
    while x: d.append(x%7); x//=7
    s=sorted(d); v=w=0
    for q in reversed(s): v=v*7+q
    for q in s: w=w*7+q
    return v-w,len(d)
bf=[int(l.split()[1]) for l in open('b165075.txt') if l.strip() and l[0]!='#']
L=Counter()
for x in bf:
    y,n=kap(x); assert y==x; L[n]+=1
assert all(L[n]==(T(n-11) if n>=11 else 0) for n in range(1,101)),L
print('A008722 terms',len(a),'ok; b-file',len(bf),'terms, every digit length 1..100 ok; kap(11)=',kap(11)[0])
