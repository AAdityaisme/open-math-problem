"""Exact subset DP against the proved recurrence, windows 1..4."""

def cnt(m,k):
    f=[0]*(1<<m)
    for s in range(m): f[1<<s]=1
    for S in range(1,1<<m):
        if f[S]:
            near=0
            for d in range(1,k+1): near|=S<<d|S>>d
            near&=~S&((1<<m)-1)
            while near:
                b=near&-near; f[S|b]+=f[S]; near^=b
    return f[-1]
def rec(k,N):
    a=[1]
    for n in range(N):
        t,ff=0,1
        for j in range(min(k,n+1)): t+=ff*a[n-j]; ff*=n-j
        a.append(2*t)
    return a
for k in range(1,5):
    dp=[cnt(m,k) for m in range(1,17)]; assert dp==rec(k,15),k; print(k,"n=0..15 ok",dp[:9])
data=[1,2,6,20,76,312,1384,6512,32400,168992,921184]
assert data==rec(2,len(data)-1); print("first",len(data),"OEIS terms match the recurrence")
