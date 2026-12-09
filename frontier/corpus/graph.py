"""AND-OR dependency graph from reductions/. Usage: python3 graph.py [TABLE_DIR]
With TABLE_DIR (output of build_table.py) file lists and hypothesis text both come from that table;
without it: file lists of 2026-12-08, hypothesis text from the 12-02 clone.
node P is solved if proofs/P exists, or some reduction P.R<n> has every hypothesis P.R<n>.H<k> solved.
Reports: status per base problem, open leaves, hubs (open hypotheses shared across problems)."""
import json, re, collections, hashlib, sys
sys.setrecursionlimit(100000)
L='~/code/conjectures-scratch/lts/'; C='~/code/conjectures-scratch/corpus/'
R={}
if len(sys.argv)>1:
    C=sys.argv[1].rstrip('/')+'/'
    for l in open(C+'reductions.jsonl'):
        r=json.loads(l); R[r['id']]=r
    reds=set(R)
    proofs=set(json.loads(l)['id'] for l in open(C+'proofs.jsonl'))
else:
    proofs=set(l.strip()[:-5] for l in open(L+'tree/proofs.txt') if l.strip().endswith('.lean'))
    reds=set(l.strip()[:-5] for l in open(L+'tree/reductions.txt') if l.strip().endswith('.lean'))
    for l in open(C+'reductions.jsonl'):
        r=json.loads(l); R[r['id']]=r
# children: reductions of each node; hyps of each reduction
red_of=collections.defaultdict(list)
for r in reds:
    parent=re.sub(r'\.R\d+$','',r); red_of[parent].append(r)
nh={}
seenH=collections.defaultdict(int)
for x in proofs|reds:
    for m in re.finditer(r'(.*?\.R\d+)\.H(\d+)',x):
        pass
for x in proofs|reds:
    parts=x.split('.')
    for i,p in enumerate(parts):
        if re.fullmatch(r'H\d+',p) and i>0 and re.fullmatch(r'R\d+',parts[i-1]):
            rid='.'.join(parts[:i]); seenH[rid]=max(seenH[rid],int(p[1:]))
unknown_h=0
for r in reds:
    if r in R: nh[r]=R[r]['hyps']
    else:
        nh[r]=max(2,seenH.get(r,0)); unknown_h+=1
print('reductions',len(reds),'of which newer than clone (hyp count inferred, >=2):',unknown_h)
memo={}
def solved(p):
    if p in memo: return memo[p]
    memo[p]=False
    if p in proofs: memo[p]=True; return True
    for r in red_of.get(p,[]):
        if all(solved('%s.H%d'%(r,k)) for k in range(1,nh[r]+1)):
            memo[p]=True; return True
    return False
def norm(h):
    h=re.sub(r'\s+',' ',h).strip()
    return h
def open_leaves(p,acc,seen):
    """all unsolved nodes with no reduction, reachable from p through unsolved branches"""
    if p in seen: return
    seen.add(p)
    if solved(p): return
    rs=red_of.get(p,[])
    if not rs: acc.append(p); return
    for r in rs:
        for k in range(1,nh[r]+1): open_leaves('%s.H%d'%(r,k),acc,seen)
bases=sorted(set(re.split(r'\.R\d+',r)[0] for r in reds))
st=collections.Counter(); rows=[]
leaf_text={}
def htext(node):
    m=re.fullmatch(r'(.*\.R\d+)\.H(\d+)',node)
    if not m: return None
    r=R.get(m.group(1))
    if not r: return None
    k=int(m.group(2))
    return norm(r['hyp_defs'][k-1]) if k<=len(r['hyp_defs']) else None
allopen=collections.Counter()
for b in bases:
    whole=b in proofs; s=solved(b)
    acc=[]; open_leaves(b,acc,set())
    nred=sum(1 for r in reds if r.startswith(b+'.R'))
    kind='whole_proof' if whole else ('closed_by_reduction' if s else 'open')
    st[kind]+=1
    rows.append(dict(base=b,status=kind,nred=nred,open_leaves=len(acc),leaves=acc[:50]))
    if not s:
        for a in acc: allopen[a]+=1
json.dump(rows,open(C+'graph_bases.json','w'))
print('bases with a reduction tree:',len(bases),dict(st))
op=[r for r in rows if r['status']=='open']
hist=collections.Counter(min(r['open_leaves'],10) for r in op)
print('open bases by number of open leaves (10=10+):',sorted(hist.items()))
print('\nclosest to done (1 open leaf), sample of 40:')
one=[r for r in op if r['open_leaves']==1]
print(len(one))
# hubs across problems: identical hypothesis text among open leaves of different bases
bytext=collections.defaultdict(set)
for r in op:
    for a in r['leaves']:
        t=htext(a)
        if t: bytext[t].add(r['base'])
shared=sorted(((len(v),t,sorted(v)[:6]) for t,v in bytext.items() if len(v)>1),reverse=True)
print('\nopen hypothesis texts shared by >1 base problem:',len(shared))
for n,t,v in shared[:40]: print(n,'|',t[:300],'|',v)
# all hypotheses (solved or not) shared across bases
allh=collections.defaultdict(set); allh_solved=collections.defaultdict(set)
for rid,r in R.items():
    for k,h in enumerate(r['hyp_defs'],1):
        t=norm(h); allh[t].add(r['base'])
        if solved('%s.H%d'%(rid,k)): allh_solved[t].add(r['base'])
sh=sorted(((len(v),t,sorted(v)[:5]) for t,v in allh.items() if len(v)>1),reverse=True)
print('\nhypothesis texts (any status) shared by >1 base:',len(sh),'of',len(allh),'distinct texts')
for n,t,v in sh[:40]: print(n,len(allh_solved.get(t,())),'|',t[:260],'|',v)
# largest trees
print('\nlargest reduction trees and their state:')
for r in sorted(rows,key=lambda r:-r['nred'])[:25]: print(r['nred'],r['status'],r['open_leaves'],r['base'])
json.dump(dict(shared_open=[(n,t,v) for n,t,v in shared[:300]],shared_all=[(n,t,v) for n,t,v in sh[:500]]),open(C+'graph_hubs.json','w'))
