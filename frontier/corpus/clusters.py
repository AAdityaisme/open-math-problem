"""Template families: whole-problem proofs grouped by the set of helper declaration names.
Usage: python3 clusters.py [TABLE_DIR]   (default: this folder)
Step 1: exact same name set. Step 2: union-find over Jaccard >= 0.7 on name sets (via inverted index on rare names)."""
import json,sys,collections,os,re
D=sys.argv[1] if len(sys.argv)>1 else os.path.dirname(os.path.abspath(__file__))
rows=[]
for l in open(os.path.join(D,'proofs.jsonl')):
    r=json.loads(l)
    if r['depth']!=0: continue
    names=frozenset(n for n in r['decl_names'] if n not in('OMA.solution','OMA.disproof','main'))
    rows.append((r['id'],r['src'],names,r['bytes'],'OMA.disproof' in r['decl_names']))
print('whole proofs',len(rows))
nohelp=sum(1 for r in rows if len(r[2])==0); print('no helper declarations:',nohelp)
big=[r for r in rows if len(r[2])>=4]
print('with >=4 helper declarations:',len(big))
df=collections.Counter()
for r in big:
    for n in r[2]: df[n]+=1
par=list(range(len(big)))
def find(x):
    while par[x]!=x:
        par[x]=par[par[x]]; x=par[x]
    return x
inv=collections.defaultdict(list)
for i,r in enumerate(big):
    # index by the 6 rarest names (that occur in >=2 files)
    ns=sorted((n for n in r[2] if df[n]>=2),key=lambda n:df[n])[:6]
    for n in ns: inv[n].append(i)
pairs=0
for n,lst in inv.items():
    if len(lst)>3000: continue
    base=lst[0]
    for j in lst:
        for k in (lst[0],lst[len(lst)//2]):
            if j==k: continue
            a,b=big[j][2],big[k][2]
            inter=len(a&b)
            if inter/ (len(a)+len(b)-inter)>=0.7:
                ra,rb=find(j),find(k)
                if ra!=rb: par[ra]=rb; pairs+=1
comp=collections.defaultdict(list)
for i in range(len(big)): comp[find(i)].append(i)
fams=sorted(comp.values(),key=len,reverse=True)
tot=sum(len(f) for f in fams if len(f)>=5)
print('template families (>=5 proofs sharing >=70%% of helper names): %d families, %d proofs'%(sum(1 for f in fams if len(f)>=5),tot))
print('  >=20: %d families, %d proofs'%(sum(1 for f in fams if len(f)>=20),sum(len(f) for f in fams if len(f)>=20)))
out=[]
for f in fams[:60]:
    ids=[big[i][0] for i in f]; srcs=collections.Counter(big[i][1] for i in f)
    common=collections.Counter()
    for i in f:
        for n in big[i][2]: common[n]+=1
    core=[n for n,c in common.most_common(14) if c>=0.8*len(f)]
    by=sum(big[i][3] for i in f); dis=sum(1 for i in f if big[i][4])
    out.append(dict(size=len(f),src=dict(srcs),bytes=by,disproofs=dis,core=core,ids=ids))
    if len(f)>=15: print('%5d  %6.1fMB dis=%d %s | %s | %s'%(len(f),by/1e6,dis,dict(srcs),' '.join(core[:12]),' '.join(ids[:4])))
json.dump(out,open(os.path.join(D,'template_families.json'),'w'))
