# c-interval of S* for each start block, and first failure of Mathar's A245977 = A082389(n+2) = A059426(n+1)
import re,sys
from exact import *
def fl(j,num): # floor(j*phi + num/SC)
    return (j*PHI+num)//SC
cap=int(sys.argv[1])
def star(m,cap): # S*(j)=s(m-j)
    A=lambda n:(n*PHI)//SC
    return [A(m-j+2)-A(m-j+1) for j in range(cap)]
def terms(a): return [int(t) for l in open(f'oeis/{a}.txt') if re.match('%[STU]',l) for t in l.split(' ',2)[2].strip().strip(',').split(',')]
for (s,e),ref in (((0,0),'A245920'),((2,3),'A245977')):
    ms,lo,hi=run(s,e,cap); S=star(ms[-1],cap)
    T=terms(ref); print(ref,'data match',S[:len(T)]==T,len(T))
    if ref=='A245920': D=terms('A245921');print(' index match',ms[:len(D)]==D,'diffs',[b-a for a,b in zip(ms,ms[1:])][:len(terms('A245922'))]==terms('A245922'))
    else: D=terms('A245978');print(' index match',ms[:len(D)]==D,'diffs',[b-a for a,b in zip(ms,ms[1:])][:len(terms('A245979'))]==terms('A245979'))
    P=0;L=0;H=SC
    for j,x in enumerate(S):
        L=max(L,P*SC-j*PHI) if j else 0; H=min(H,(P+1)*SC-j*PHI); P+=x
    print(' c in',L*10**15//SC/1e15,H*10**15//SC/1e15)
    if ref=='A245977':
        for nm,sh in (('A082389',2),('A059426',1)):
            R=terms(nm);off=int([l for l in open(f'oeis/{nm}.txt') if l.startswith('%O')][0].split()[2].split(',')[0])
            Q=[R[n+sh-off] for n in range(len(T)) if 0<=n+sh-off<len(R)]
            print(nm,off,'first mismatch in data',next((i for i,(p,q) in enumerate(zip(S,Q)) if p!=q),None),len(Q))
