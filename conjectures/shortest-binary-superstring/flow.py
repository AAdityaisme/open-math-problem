"""Greedy flow on the prefix tree of the codewords (n/2,n]; border = delete leading 1 0*.
Lower bound on superstring length, plus connectivity (then bound is attained) and the exact lexicographic minimum."""
import sys
def bord(v):
    i=v.find('1',1); return '' if i<0 else v[i:]
def flow(n):
    cw={bin(j)[2:] for j in range(n//2+1,n+1)}
    nodes=set()
    for c in cw:
        for i in range(len(c)+1): nodes.add(c[:i])
    d={};u={};I=dict.fromkeys(nodes,0)
    for v in sorted(nodes,key=lambda s:-len(s)):
        if v=='': break
        O=sum(d.get(v+b,0) for b in '01')
        need=1 if v in cw else 0
        d[v]=max(need,O-I[v]); u[v]=d[v]+I[v]-O
        I[bord(v)]+=u[v]
    p={v:v for v in nodes}
    def f(x):
        while p[x]!=x: p[x]=p[p[x]]; x=p[x]
        return x
    for v in d:
        if d[v]: p[f(v)]=f(v[:-1])
        if u[v]: p[f(v)]=f(bord(v))
    conn=len({f(c) for c in cw}|{f('')})==1
    return cw,d,u,conn
def run(lo,hi,step):
    for n in range(lo,hi,step):
        cw,d,u,conn=flow(n); k=n.bit_length()-1
        ones=sum(x for v,x in d.items() if v[-1]=='1'); L=sum(d.values())
        j=(n-1).bit_length()-1
        c4=all(d.get('1'+'0'*i,0)>=1 for i in range(j)) and d['1'+'0'*(j-1)+'1']>=1
        near=any(2**m-7<=n<=2**m+6 for m in range(3,20))
        print(n,L,ones,int(conn),int(c4),int((ones==(n+1)//2)==near),max(d.values()))
if __name__=='__main__': run(*map(int,sys.argv[1:4]))
