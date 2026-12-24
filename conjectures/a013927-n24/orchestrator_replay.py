# Orchestrator's independent replay for A013927 witnesses (not derived from the agent's check.py).
import sys
from collections import Counter, deque
def replay(n, path):
    piles=[Counter({k:2}) for k in range(1,n+1)]
    moves=0
    for line in open(path):
        parts=line.split('#')[0].split()
        if not parts: continue
        assert len(parts)==3, line
        i,a,b=map(int,parts)
        assert 1<=i<=n-1, line
        L,R=piles[i-1],piles[i]
        assert L[a]>=1 and R[b]>=1, ('card missing',line)
        L[a]-=1; R[b]-=1; L[b]+=1; R[a]+=1
        moves+=1
        assert all(sum(p.values())==2 and min(p.values())>=0 for p in piles)
    ok=all(piles[j]==Counter({n-j:2}) or +piles[j]==Counter({n-j:2}) for j in range(n))
    return moves, ok
def bfs(n):   # exact optimum for tiny n, to confirm the move rule matches OEIS data
    start=tuple((k,k) for k in range(1,n+1)); goal=tuple((k,k) for k in range(n,0,-1))
    seen={start:0}; q=deque([start])
    while q:
        s=q.popleft()
        if s==goal: return seen[s]
        for i in range(n-1):
            for x in set(s[i]):
                for y in set(s[i+1]):
                    if x==y: continue
                    l=list(s[i]); r=list(s[i+1]); l.remove(x); r.remove(y)
                    t=list(s); t[i]=tuple(sorted(l+[y])); t[i+1]=tuple(sorted(r+[x])); t=tuple(t)
                    if t not in seen: seen[t]=seen[s]+1; q.append(t)
print('BFS optimum n=2..6:',[bfs(n) for n in range(2,7)],'(OEIS: 2,5,10,15,23)')
for n,f in ((24,'a013927-n24-moves.txt'),(26,'a013927-n26-moves.txt')):
    m,ok=replay(n,sys.argv[1]+'/'+f); print('n',n,'moves',m,'reversed',ok,'bound',-(-n*(2*n-1)//3))
