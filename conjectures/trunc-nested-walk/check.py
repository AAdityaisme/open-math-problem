from fractions import Fraction
def trunc(p,q):  # p/q
    if q<0:p,q=-p,-q
    return p//q if p>=0 else -((-p)//q)
b=1;k=1;B=[None,1];vals=[1];K=3*10**6
while k<K:
    b=b-k*trunc(k+b,b);k+=1;B.append(b)
    if abs(b) not in vals: vals.append(abs(b))
print(vals)
f=lambda n:1 if n==1 else (47*5**(n-2)-3)//4
bad=0
for n in range(2,12):
    for k in range(2*f(n-1)+2,min(2*f(n)+2,K)):
        if B[k]!=(f(n) if k==2*f(n)+1 else -f(n)): bad+=1
print('bad',bad,B[1:5],[f(n) for n in range(1,8)])
