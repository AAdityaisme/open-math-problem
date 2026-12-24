from math import isqrt
c={};v=1;Z=[];S=[99]+[k*k+k//2+21*k+120 for k in range(3000)];SS=set(S);bad=0
for n in range(1,5*10**6):
    f=isqrt(n);cl=f+(f*f<n)
    if v>cl or (v<=f)==(n in SS) or (n in SS and v!=cl): bad+=1
    if v==0:Z.append(n)
    c[v]=c.get(v,0)+1;v=c[v]//2
print('bad',bad,Z[:10], all(z-1 in SS for z in Z[10:]),len(Z)); print(S[:9])
c={};v=0;Z=[]
for n in range(1,5*10**6):
    if v==0:Z.append(n)
    c[v]=c.get(v,0)+1;v=c[v]//3
D=[Z[i+2]-2*Z[i+1]+Z[i] for i in range(len(Z)-2)]
print(D[:9],all(D[i]==[0,4,-4,6,-2,2][(i-2)%6] for i in range(2,len(D))),len(Z))
