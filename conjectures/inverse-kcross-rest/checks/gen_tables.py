# prints the two value tables (smallT, ceT) used in InverseKcrossRest.lean
# small certificate for the counterexample, using only dead-cell splitting + reversal
import sys,heapq
from functools import lru_cache
sys.setrecursionlimit(100000)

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
can=lambda s:min(s,s[::-1])
comps=lambda s:[can(x) for x in split(s)]
def opts(s): return [s[:i]+'X'+s[i+1:] for i in range(len(s)) if s[i]=='.' and 'XXX' not in s[:i]+'X'+s[i+1:]]
def cert(goals):
    # goals: list of canonical comps that need exact values. process biggest first, greedily reuse
    need=set();done=set();H=[]
    def add(c):
        if c not in need: need.add(c);heapq.heappush(H,(-c.count('.'),c))
    def cost(s): return sum(1.45**(c.count('.')) for c in comps(s) if c not in need)
    for g in goals: add(g)
    while H:
        _,s=heapq.heappop(H); v=comp(s)
        O=opts(s); must=[]
        for m in range(v):
            must.append([o for o in O if sg(o)==m])
        for o in O:
            must.append([o]+[r for r in opts(o) if sg(r)==v])
        must.sort(key=len)
        for alt in must:
            b=min(alt,key=cost)
            for c in comps(b): add(c)
    return need
def trie(S):
    root=[None,None,None]
    for s in S:
        n=root
        for c in s:
            i=2 if c=='X' else 1
            if n[i] is None:n[i]=[None,None,None]
            n=n[i]
        n[0]=comp(s)
    return root
def term(n):
    if n is None:return 'Z'
    return '(N %s %s %s)'%('n' if n[0] is None else '(s %d)'%n[0],term(n[1]),term(n[2]))
def size(n): return 0 if n is None else 1+size(n[1])+size(n[2])
def emit(name,goals,doc,maxsz=250):
    S=cert([c for g in goals for c in comps(g)]); t=trie(S); out=[]; k=[0]
    # split into defs so that no term is huge
    def go(n):
        if n is None:return 'Z',0
        a,x=go(n[1]);b,y=go(n[2]); sz=x+y+1
        tm='(N %s %s %s)'%('n' if n[0] is None else '(s %d)'%n[0],a,b)
        if sz>=maxsz:
            nm='%s%d'%(name,k[0]);k[0]+=1; out.append('def %s : Tr := %s'%(nm,tm[1:-1])); return nm,1
        return tm,sz
    tm,_=go(t)
    out.append('/-- %s -/\ndef %s : Tr := %s'%(doc,name,tm.strip('()') if not tm.startswith('(') else tm[1:-1]))
    return '\n'.join(out),len(S),size(t)
def wrap(s,w=98):
    res=[]
    for l in s.split('\n'):
        if l.startswith('/--') or len(l)<=w: res.append(l);continue
        cur=''
        for tok in l.split(' '):
            if len(cur)+1+len(tok)>w: res.append(cur);cur='  '+tok
            else: cur=(cur+' '+tok) if cur else tok
        res.append(cur)
    return '\n'.join(res)
t,n,z=emit('smallT',['X...X','..X...X','.X.','.X....','....X....'],'Values of a few small boards.')
print(n,z,file=sys.stderr)
print('''/-! ### Small boards -/

namespace Tr
abbrev n : Option ℕ := none
abbrev s (v : ℕ) : Option ℕ := some v

'''+wrap(t)+'''

theorem smallT_ok : smallT.chk smallT [] = true := by decide +kernel

end Tr
''')
A,B='.'*11+'X...X........X','.'*6+'X...X........X'
t,n,z=emit('ceT',[A,B],'Values certifying the counterexample `u = .X...X........X`.')
print(n,z,can(A)==A,can(B)==B,file=sys.stderr)
print('/-! ### The rule `[10u] = [5u] ⊕ 1` fails -/\n\nnamespace Tr\n\n'+wrap(t)+'\n\ntheorem ceT_ok : ceT.chk ceT [] = true := by decide +kernel\n\nend Tr\n')
print('''/-- The segment `u = .X...X........X`. -/
def ceU : Board := false :: true :: (e 3 ++ true :: (e 8 ++ [true]))

theorem ce5 : g (e 5 ++ ceU) = 0 := Tr.sound Tr.ceT_ok _ _ rfl
theorem ce10 : g (e 10 ++ ceU) = 0 := Tr.sound Tr.ceT_ok _ _ rfl''')
