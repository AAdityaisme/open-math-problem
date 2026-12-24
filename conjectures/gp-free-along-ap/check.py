# Literal greedy definitions vs the OEIS b-files. Run from a folder with oeis/{b268811,b000452,A265316}.txt
# (A265316.txt = https://oeis.org/search?q=id:A265316&fmt=text).
import re
rd=lambda f:[int(l.split()[1]) for l in open(f) if l.strip() and l[0]!='#']
b=rd('oeis/b268811.txt'); g=rd('oeis/b000452.txt')
N=3000
a=[None]
for n in range(1,N+1):
    bad=set()
    for k in range(1,(n-1)//2+1):
        x,y=a[n-2*k],a[n-k]
        if y*y%x==0: bad.add(y*y//x)
    v=1
    while v in bad: v+=1
    a.append(v)
c=[]
for n in range(N):
    bad={c[n-k] for k in range(1,n//2+1) if c[n-k]==c[n-2*k]}
    m=0
    while m in bad: m+=1
    c.append(m)
G=[0]
for n in range(1,300):
    bad={G[j]**2//G[i] for j in range(1,n) for i in range(1,j) if G[j]**2%G[i]==0}
    v=G[-1]+1
    while v in bad: v+=1
    G.append(v)
print('A268811 literal=bfile',a[1:]==b[:N]); print('A000452 literal=bfile',G[1:]==g[:299])
print('main formula',all(a[n+1]==G[c[n]+1] for n in range(N)))
f=[c.index(k) for k in range(max(c)+1)]
S=[int(x) for x in re.sub(r'%[STU] A265316','',''.join(l.strip()+' ' for l in open('oeis/A265316.txt') if re.match('%[STU] ',l))).replace(' ','').strip(',').split(',')]
print('A265316 = first members',f==S[:len(f)],len(f))
print('corrected index',all(a.index(G[k])==f[k-1]+1 for k in range(1,len(f)+1)),'| printed index true for k in',[k for k in range(1,len(f)) if a.index(G[k])==f[k]])
