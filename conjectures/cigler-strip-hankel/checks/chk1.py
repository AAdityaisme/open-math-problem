from ps import *
for t in [Fr(3,7),Fr(-5,2)]:
    s=sigma(t)
    for K in [3,4,5,6,7,8,9,12,13]:
        w=mul(sc(t,mul(mul(Z,Z),pw(s,K))),inv(pw(add(ONE,sc(-1,mul(Z,s))),2)))
        A=mul(add(s,sc(-1,w)),inv(mul(mul(Z,add(ONE,sc(-1,s)))[1:]+[Fr(0)],add(ONE,w))))
        # A = (s-w)/(z(1-s)(1+w)); divide by z: numerator s-w has zero const term
        num=add(s,sc(-1,w)); num=num[1:]+[Fr(0)]
        A=mul(num,inv(mul(add(ONE,sc(-1,s)),add(ONE,w))))
        bad=[n for n in range(N-4) if A[n]!=a(n,K,t)]
        print(t,K,'mismatch at',bad[:5])
