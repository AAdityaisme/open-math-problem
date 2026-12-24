from fractions import Fraction as F
def pfs(N,ent):
    # skew elimination, pivots (2k,2k+1); returns pivots
    A=[[F(ent(i,j)) for j in range(N)] for i in range(N)]; piv=[]
    for k in range(0,N,2):
        p=A[k][k+1]; piv.append(p)
        if p==0: return piv
        a=A[k];b=A[k+1]
        for i in range(k+2,N):
            for j in range(i+1,N):
                x=A[i][j]-(a[i]*b[j]-a[j]*b[i])/p   # Schur
                A[i][j]=x
    return piv
s=lambda i,j:(i^j)*((i<j)-(i>j))
e=lambda n:n&-n
p1=pfs(140,lambda i,j:s(i+1,j+1)); 
print([str(x) for x in p1[:20]])
print(all(p1[n-1]==F(2*(4*e(n)-1),2*e(n)-1) for n in range(2,71)))
p0=pfs(64,s); print([str(x) for x in p0[:32]])
