# a(n) = number of distinct f(f) for monic degree-n f over F_2; polynomials as int bitmasks.
import sys
def comp(f, n):
    bits=[k for k in range(n+1) if f>>k&1]
    acc=0
    for k in range(n,-1,-1):          # Horner: acc = acc*f + c_k
        new=0
        for b in bits: new^=acc<<b
        acc=new^((f>>k)&1)
    return acc
for n in range(2,int(sys.argv[1])+1):
    seen={}; other=0; pairs=0
    for low in range(1<<n):
        f=(1<<n)|low; F=comp(f,n)
        if F in seen:
            pairs+=1
            if seen[F]^f!=1: other+=1
        else: seen[F]=f
    conj=(1<<n) if n%2 else (1<<n)-(1<<(n//2-1))
    print(n,len(seen),conj,'OK' if len(seen)==conj else 'MISMATCH','collisions',pairs,'not of form g=f+1:',other,flush=True)
