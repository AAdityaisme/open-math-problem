"""Law-free check: plain mex recursion that only splits at dead cells. Run: python3 verify.py (~15 s)"""
# independent check: plain mex recursion on strings, no reductions
import sys
from functools import lru_cache
sys.setrecursionlimit(10000)
def split(s):  # drop unplayable cells: components between them
    out=[];cur=''
    for i,c in enumerate(s):
        if c=='.' and 'XXX' in s[max(0,i-2):i]+'X'+s[i+1:i+3]: out.append(cur);cur=''
        else: cur+=c
    out.append(cur);return [x for x in out if '.' in x]
@lru_cache(None)
def comp(s):
    r=s[::-1]
    if r<s: return comp(r)
    S=set()
    for i,c in enumerate(s):
        if c=='.':
            S.add(sg(s[:i]+'X'+s[i+1:]))
    g=0
    while g in S:g+=1
    return g
def sg(s):
    g=0
    for x in split(s): g^=comp(x)
    return g
u='.X...X........X'
print('u =',u,' G([5u]) =',sg('.'*5+u),' G([10u]) =',sg('.'*10+u),' (rule predicts they differ by 1)')
chi2=[1,0,-1,1,0,-1,0,1,-1,0]
def inR(a,b): return chi2[a%10]*chi2[b%10]!=0 or (a==0 and b%10 in(1,6)) or (b==0 and a%10 in(1,6))
N=28;n=0;ex=[]
for t in range(1,N+1):
    for a in range(t):
        b=t-1-a;n+=1
        if (sg('.'*a+'X'+'.'*b)<=1)!=inR(a,b): ex.append((a,b))
print('boards [aXb] with at most',N,'cells:',n,' value<=1 disagrees with R at:',ex)
