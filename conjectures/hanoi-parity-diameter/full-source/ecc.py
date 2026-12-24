# eccentricities of the target states of the parity Hanoi graph; pegs 0=N1 1=N2 2=parity peg of the disc
import sys
from collections import deque
def bfs(n,t):
    w=[3**i for i in range(n)]; N=3**n; e=[-1]*N; e[t]=0; q=deque([t])
    while q:
        s=q.popleft(); top=[99]*4; d=[]
        for i in range(n):
            x=s//w[i]%3; d.append(x); r=x if x<2 else 2+(i+1)%2
            if top[r]==99: top[r]=i
        for i in range(n):
            r=d[i] if d[i]<2 else 2+(i+1)%2
            if top[r]!=i: continue
            for p in range(3):
                r2=p if p<2 else 2+(i+1)%2
                if p!=d[i] and top[r2]>i:
                    u=s+(p-d[i])*w[i]
                    if e[u]<0: e[u]=e[s]+1; q.append(u)
    return e
def st(n,own,oth): # own: peg of discs with parity of n
    return sum((own if (n-1-i)%2==0 else oth)*3**i for i in range(n))
def show(n,s): return ''.join('12P'[s//3**i%3] for i in range(n))
if __name__=="__main__":
  for n in range(1,int(sys.argv[1])+1):
    out=[]
    for nm,a,b in (('Pi',2,2),('X',1,2),('Y',2,1),('T',1,1)):
        e=bfs(n,st(n,a,b)); T1=0
        # max by position of largest disc
        m=[max(e[p*3**(n-1):(p+1)*3**(n-1)]) for p in range(3)]
        M=max(e); arg=[show(n,i) for i in range(3**n) if e[i]==M]
        out.append(f"{nm}: tower1={e[0]} tower2={e[(3**n-1)//2]} ecc={M} byTop(N1,N2,P)={m} args={arg[:4]}#{len(arg)}")
    print(n,*out,sep='\n   ',flush=True)
