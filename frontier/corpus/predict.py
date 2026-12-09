"""Out-of-time prediction test. Train on 2026-12-02 (clone): which OEIS conjectures had a Lean verdict.
Test: among those with no verdict on 12-02, predict which got one by 12-09. Features: only the statement
(shape flags of the Lean main statement + subject kind from the entry name). Model: naive Bayes with
add-one smoothing (no libraries). Reports AUC and the solve rate by predicted decile."""
import json,math,collections
old={json.loads(l)['id']:json.loads(l) for l in open('oeis_class.jsonl')}
new={json.loads(l)['id']:json.loads(l) for l in open('t9/oeis_class.jsonl')}
dec=lambda r: r['status'] in ('proved','disproved')
FE=sorted({f for r in old.values() for f in r['lean']}|{'kind='+r['kind'] for r in old.values()})
def feats(r): return set(r['lean'])|{'kind='+r['kind']}
train=[r for r in old.values() if r['lean']!=['(no Lean statement)']]  # only conjectures that had a Lean statement on 12-02
n1=sum(dec(r) for r in train); n0=len(train)-n1
c1=collections.Counter(); c0=collections.Counter()
for r in train:
    for f in feats(r): (c1 if dec(r) else c0)[f]+=1
def score(r):
    fs=feats(r); s=math.log(n1/n0)
    for f in FE:
        p1=(c1[f]+1)/(n1+2); p0=(c0[f]+1)/(n0+2)
        s+=math.log(p1/p0) if f in fs else math.log((1-p1)/(1-p0))
    return s
def auc(pairs):
    pairs=sorted(pairs); pos=sum(y for _,y in pairs); neg=len(pairs)-pos
    rank=0; i=0; tot=0.0
    while i<len(pairs):
        j=i
        while j<len(pairs) and pairs[j][0]==pairs[i][0]: j+=1
        avg=(i+j+1)/2
        tot+=avg*sum(y for _,y in pairs[i:j]); i=j
    return (tot-pos*(pos+1)/2)/(pos*neg)
# in-sample sanity
print('train (12-02): %d conjectures, %d with verdict; in-sample AUC %.3f'%(len(train),n1,auc([(score(r),int(dec(r))) for r in train])))
test=[r for r in train if not dec(r)]
pairs=[(score(r),int(dec(new[r['id']]))) for r in test]
pos=sum(y for _,y in pairs)
print('test: %d open on 12-02, %d got a verdict by 12-09 (%.1f%%); out-of-time AUC %.3f'%(len(test),pos,100*pos/len(test),auc(pairs)))
pairs.sort(reverse=True); k=len(pairs)//5
for q in range(5):
    seg=pairs[q*k:(q+1)*k] if q<4 else pairs[4*k:]
    print('  predicted quintile %d: %4d problems, %4d decided in the week (%.1f%%)'%(q+1,len(seg),sum(y for _,y in seg),100*sum(y for _,y in seg)/len(seg)))
# single strongest rules
print('\nverdict rate on 12-02 by feature (n >= 150):')
for f in sorted(FE,key=lambda f:-(c1[f]/(c1[f]+c0[f]+1e-9))):
    n=c1[f]+c0[f]
    if n>=150: print('  %-40s %5d  %.1f%%'%(f,n,100*c1[f]/n))
