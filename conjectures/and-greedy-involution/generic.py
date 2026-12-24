"""Greedy a(n)=least unused m with R(n,m), for random symmetric R on 1..N. Checks a(j)=n => a(n)=j whenever both are defined
and no earlier index was stuck; reports stuck runs separately. Control: random asymmetric R must fail."""
import random
def run(N,p,sym,rng):
    R=[[rng.random()<p for _ in range(N+1)] for _ in range(N+1)]
    if sym:
        for i in range(N+1):
            for j in range(i): R[i][j]=R[j][i]
    a={};used=set()
    for n in range(1,N+1):
        m=next((m for m in range(1,N+1) if m not in used and R[n][m]),None)
        if m is None: break
        a[n]=m;used.add(m)
    return all(a[a[n]]==n for n in a if a[n] in a), len(a)==N
rng=random.Random(1)
for sym in (True,False):
    bad=tot=full=0
    for t in range(6000):
        ok,f=run(rng.randint(3,40),rng.choice([.1,.3,.5,.8]),sym,rng); tot+=1; bad+=not ok; full+=f
    print("symmetric" if sym else "asymmetric control","runs",tot,"violations",bad,"never stuck",full)
