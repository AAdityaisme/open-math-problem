import urllib.request
def g(N,rel):
    used=set();a={};lo=1
    for n in range(1,N+1):
        while lo in used: lo+=1
        m=lo
        while m in used or not rel(n&m): m+=1
        used.add(m);a[n]=m
    return a
for A,rel in (("A238757",lambda x:x==0),("A238758",lambda x:x>0 and x&(x-1)==0)):
    r=urllib.request.Request(f"https://oeis.org/{A}/b{A[1:]}.txt",headers={"User-Agent":"Mozilla/5.0"})
    b={int(l.split()[0]):int(l.split()[1]) for l in urllib.request.urlopen(r,timeout=20).read().decode().splitlines() if l.strip() and l[0]!='#'}
    a=g(20000,rel)
    print(A,"b-file terms",len(b),"mismatches",sum(a[n]!=v for n,v in b.items()),"| involution failures n<=20000:",sum(a[a[n]]!=n for n in a if a[n] in a),"of",sum(a[n] in a for n in a))
