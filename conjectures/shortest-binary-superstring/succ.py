def bord(c): return c-(1<<(c.bit_length()-1)) if c else 0
def pre(v,x): return any(x>>i==v for i in range(x.bit_length()+2))
def fam(K,off):
    Q=1<<(K-1); n=2*Q+off
    r=lambda y:(2*y+1)<<(K-1-y.bit_length())
    U=2*Q
    ov={0:{U:U},-2:{},
     2:{U+2:U,U+1:3*Q//2,U:U+1,3*Q//2:U+2},
     4:{3*Q//2:U+2,5*Q//4:U+4,U+3:3*Q//2,U+2:5*Q//4,U+4:U,U+1:U+3,U:U+1},
     6:{3*Q//2+1:U+6,U+5:5*Q//4,U+6:3*Q//2,U+3:7*Q//4,U+2:U+5,3*Q//2:U+2,5*Q//4:U+4,U+4:U,U+1:U+3,U:U+1},
     -4:{Q-1:2*Q-4,3*Q//2-1:Q-1,5*Q//4-1:2*Q-5},
     -6:{Q-1:Q-2,3*Q//2-1:Q-1,Q-2:2*Q-7,5*Q//4-1:2*Q-8,9*Q//8-1:2*Q-9}}[off]
    S=range(n//2+1,n+1); f={c:ov.get(c,r(bord(c))) for c in S}
    ok=set(f.values())==set(S) and all(pre(bord(c),f[c]) for c in S)
    z=[c for c in S if bord(c)==0]
    B={bord(c) for c in S}-{0}
    strict={v:any(pre(v,f[c]) and not pre(v,bord(c)) for c in S) for v in B}
    bad=[v for v in B if not strict[v]]
    H=all(any(all(strict[v] for v in B if pre(v,e)) for e in S if bord(e)==w) for w in bad)
    return ok,len(z),bad,H
for off in (0,-2,2,4,6,-4,-6): print(off,[fam(K,off) for K in (4,5,6,7,8)])
