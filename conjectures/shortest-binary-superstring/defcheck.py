"""b-file against the definition's cover condition and the three proved statements + C4 (n <= 64)."""
b=dict(map(int,l.split()[:2]) for l in open('/Users/aadi/.t3/projects/open-math-problem/conjectures/scout-round4g-probes/b056744.txt') if l[:1].isdigit())
cov=lambda n,N: all(bin(m)[2:] in bin(N)[2:] for m in range(1,n+1))
print('n range',min(b),max(b),'cover ok',all(cov(n,b[n]) for n in b))
sm=[n for n in b if b[n]<200000]; print('least ok for n in',sm[0],sm[-1],all(next(N for N in range(1,b[n]+1) if cov(n,N))==b[n] for n in sm))
print('C1',[b[2**k-1]==2*b[2**k-2]+2**(k-1) for k in range(2,7)],'C2',[b[2**k+1]==2**(k+b[2**k].bit_length()-1)+b[2**k] for k in range(0,6)])
print('C3',all((bin(b[n]).count('1')==(n+1)//2)==any(2**m-7<=n<=2**m+6 for m in range(3,9)) for n in b))
print('C4',all(bin(b[n])[2:].startswith(bin(2**((n-1).bit_length()-1)+1)[2:]) for n in b if n>1))
