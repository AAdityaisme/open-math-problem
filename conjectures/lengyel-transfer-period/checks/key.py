# checks the proof's key claims: (1) 2s survive iff not excluded (b>=1, all cases); (2) column nN is D shifted by nc if x1!=x2; (3) x1=x2=1 closed form
import sys; from math import gcd
sys.path.insert(0,'.')
def exc(b,x1,x2,c):
    if x2%x1==0 and (x2//x1)%2==0 and c==b: return True
    if x1%x2==0:
        k=x1//x2
        if k%2 and k*c%(2*b)==0: return True
        if k%2==0 and k*c%(2*b)==b: return True
    if x1==x2==1 and (c==b or (b%2 and c in(b-1,b+1))): return True
    if b==1 and x1%2 and abs(x1-x2)==1: return True
    return (b,x1,x2,c) in {(2,2,3,1),(2,2,3,3),(3,3,2,1),(3,3,2,5)}
def st(a,d,e): return e if a==d==2 else 1-d if a==2 else 1-a if d==2 or a==d else 2
n=0
for b in range(1,int(sys.argv[1])+1):
 for x1 in range(1,int(sys.argv[2])+1):
  for x2 in range(1,int(sys.argv[2])+1):
   for c in range(1,2*b):
    if gcd(x1,x2)>1 or gcd(b,c)>1: continue
    N=x1+x2;W=2*b;R=2*b+2*max(x1,x2)+6;f=[];D=[0]*b+[1]*b;n+=1
    for x in range(N*R):
        f.append([st(f[x-x1][z] if x>=x1 else 2,f[x-x2][(z+c)%W] if x>=x2 else 2,D[z]) for z in range(W)])
    alive=any(2 in r for r in f[-N:]); assert (x1==x2 and c==b) or alive!=exc(b,x1,x2,c),(b,x1,x2,c)
    if x1!=x2: assert all(f[k*N][z]==D[(z+k*c)%W] for k in range(R) for z in range(W))
    elif c<b:
        e=b-c
        for k in range(R):
            for z in range(W):
                Y=(z+k*c)%W; y=Y%b; v=min(k,min(y,b-1-y)//e)%2
                assert f[2*k][z]==(v if Y<b else 1-v),(b,c,k,z)
print('ok',n)
