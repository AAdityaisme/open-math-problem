"""Probe of A366419's conjecture. Counts {(x^n+y^n) mod n^m} by definition (all x,y mod n^m) with numpy.
Usage: probe.py OUT  ; resumable: finished (n,m) lines in OUT are skipped."""
import sys, os, numpy as np
out=sys.argv[1]; LIMIT=int(sys.argv[2])
done={}
if os.path.exists(out):
    for l in open(out):
        n,m,c,_=l.split(); done[int(n),int(m)]=int(c)
def count(n,m):
    N=n**m
    p=np.unique(np.fromiter((pow(x,n,N) for x in range(N)),dtype=np.int64,count=N))
    seen=np.zeros(N,dtype=bool)
    for a in p: seen[(p+a)%N]=True
    return int(seen.sum())
bad=0
for m in range(2,8):
    for n in range(1,47,2):
        if n**m>LIMIT: continue
        if (n,m) not in done:
            done[n,m]=count(n,m)
        ok=done[n,m]==done[n,2]*n**(m-2)
        bad+=not ok
        with open(out,'a') as f: f.write(f"{n} {m} {done[n,m]} {'ok' if ok else 'FAIL'}\n")
print("fails",bad,"cases",len(done)); print("m=2",[done[n,2] for n in range(1,47,2)]); print("m=3",[done.get((n,3)) for n in range(1,47,2)])
print("max n per m",{m:max(n for n,k in done if k==m) for m in range(2,8) if any(k==m for _,k in done)})
