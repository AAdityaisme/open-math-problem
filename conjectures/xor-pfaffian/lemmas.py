from fractions import Fraction as F
s=lambda i,j:(i<j)-(i>j)
ent=lambda u,i,j:s(i,j)*(u*(i^j)+(u-1)*((i^j)&1))
def det(A):
    A=[[F(x) for x in r] for r in A]; n=len(A); d=F(1)
    for c in range(n):
        p=next((r for r in range(c,n) if A[r][c]!=0),None)
        if p is None: return F(0)
        if p!=c: A[c],A[p]=A[p],A[c]; d=-d
        d*=A[c][c]
        for r in range(c+1,n):
            f=A[r][c]/A[c][c]
            if f: A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    return d
K=lambda u,N:det([[ent(u,i,j) for j in range(N)] for i in range(N)])
J=lambda n:det([[ent(1,i,j) for j in range(1,2*n+1)] for i in range(1,2*n+1)])
e=lambda n:n&-n
def g(u,j): return F(2*u-1) if j==0 else F(2*(2*u-1)*(4*u*e(j)-1),2*u*e(j)-1)
def P(u,j):
    r=F(1)
    for i in range(j): r*=g(u,i)
    return r
for u in (1,2,3,4,8):
    for m in range(0,13,2): assert K(u,2*m)==F(2*(2*u-1))**m*K(2*u,m)          # halving
    for m in range(2,13,2): assert K(u,2*m-2)==K(u,2*m)/(4*(4*u-1)**2)         # odd step
    for j in range(13): assert K(u,2*j)==P(u,j)**2                            # closed form
Js=[J(n) for n in range(0,20)]
for n in range(1,20):
    assert Js[n]==(P(1,n+1)/2)**2
    if n%2: assert Js[n]==K(1,2*n+2)/4
    if n%2 and n>=3: assert Js[n-1]==Js[n]/36
print("all ok", [str(P(1,n+1)/2) for n in range(1,12)])
