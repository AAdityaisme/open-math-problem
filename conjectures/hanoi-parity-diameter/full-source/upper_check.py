# numeric check of the inequalities used, to n = 400, and b,c,d system vs the 3-step recurrence
h=lambda k:2**k-1
N=400;b=[0,1];c=[0,1];d=[0,1]
for n in range(2,N):
    k=(n-1)//2;j=(n-2)//2
    if n%2==0: B=c[n-1]+h(k)+1;C=b[n-1]+h(k)+1;D=b[n-2]+3*h(j)+2
    else: B=d[n-1]+h(k)+1;C=b[n-2]+2*h(k)+h(j)+2;D=b[n-1]+h(k)+1
    b.append(B);c.append(C);d.append(D)
for k in range(N-3):
    A=2**(k//2);Bk=2**((k+1)//2)
    assert b[k+3]==b[k]+2*Bk+3*A-1
    assert b[k]+A<=b[k+1] and 2*b[k]+2<=b[k+2]
    assert 2*(2*b[k]+2)+1<=2*b[k+2]+1
    assert 2*b[k+1]+2*A+1<=2*b[k+2]+1
    assert b[k]+2*Bk+A+1+b[k+1]<=2*b[k+2]+1
print("ok",[2*b[n-1]+1 for n in range(1,21)])
