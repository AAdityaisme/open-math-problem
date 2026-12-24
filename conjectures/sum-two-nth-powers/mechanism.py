"""T_j(p) = number of distinct sums mod p^j of two elements of {0} + Teichmuller units.
PROOF.md section 3: A121278(p^k) = p^(k-1) * T_{k+1}(p), so claim (A) at (p,k) says T_{k+1}(p) = T_2(p)."""
def T(p,j):
    N=p**j; W=[0]+[pow(a,p**(j-1),N) for a in range(1,p)]
    return len({(a+b)%N for a in W for b in W})
P=[p for p in range(3,200) if all(p%q for q in range(2,p))]
bad=[(p,T(p,2),T(p,3)) for p in P if T(p,2)!=T(p,3)]
assert T(11,3)*11==671 and T(17,3)*17==2465 and T(7,3)*7==133
print("primes < 200 where (A) fails at k=2, m=2 [p, T2, T3]:",bad); print(len(bad),"of",len(P))
print("T4==T3 for all p<100:",all(T(p,3)==T(p,4) for p in P if p<100))
N=11**2; W=[pow(a,11,N) for a in range(1,11)]; seen={}
for i,a in enumerate(W,1):
    for j,b in enumerate(W[:i],1):
        s=(a+b)%N
        if s in seen and s: k=seen[s]; M=11**3; f=lambda t:pow(t,121,M); print("11: pairs",(i,j),k,"agree mod 11^2, mod 11^3:",(f(i)+f(j))%M,(f(k[0])+f(k[1]))%M); break
        seen[s]=(i,j)
    else: continue
    break
