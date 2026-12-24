"""Tests the OTHER A366419 comment: count for n=p^k at level m equals A121278(p)*p^(k-1)*p^(k(m-2)).
At m=2 that is A121278(p^k) = A121278(p)*p^(k-1). Literal definition; x in 0..n-1 suffices at m=2 (n-th power mod n^2 depends on x mod n)."""
def c(n,m):
    N=n**m; r=N//n
    P={pow(x,n,N) for x in range(r)}
    return len({(a+b)%N for a in P for b in P})
for p,k in [(3,1),(3,2),(3,3),(3,4),(5,2),(5,3),(7,2),(7,3),(11,2),(13,2),(17,2),(19,2)]:
    got=c(p**k,2); want=c(p,2)*p**(k-1)
    print(p,k,"count",got,"claimed",want,"ok" if got==want else "FAIL",flush=True)
