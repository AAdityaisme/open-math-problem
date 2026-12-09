"""Skolem-type census. A statement file is 'LRS-defined' if it defines a sequence by a recursion whose
recursive arm is a constant-coefficient linear combination of earlier values (plus optional constant).
Main statement classified: identity (∀ n, ... = ...), zero (a n = 0 / ≠ 0), sign (0 < a n, a n < 0, ≤),
divisibility/primality, other.  Usage: python3 skolem_scan.py SNAPSHOT_DIR TABLE_DIR"""
import os,re,sys,json,collections
SNAP=sys.argv[1] if len(sys.argv)>1 else 'snap/open-math-agents-main'
T=sys.argv[2] if len(sys.argv)>2 else 't9'
proved={}; 
for l in open(os.path.join(T,'proofs.jsonl')):
    r=json.loads(l)
    if r['depth']==0: proved[r['id']]='disproved' if 'OMA.disproof' in r['decl_names'] else 'proved'
ARM=re.compile(r'\|\s*\(?\s*(\w+)\s*\+\s*(\d+)\s*\)?\s*=>\s*([^\n|]+(?:\n\s+[^\n|]+)*)')
DEF=re.compile(r'(?:noncomputable\s+)?def\s+(\w+)\s*:\s*ℕ\s*→\s*(ℤ|ℕ|ℚ|ℝ)\s*\n((?:\s*\|[^\n]*\n(?:\s{4,}[^\n|]*\n)*)+)')
def linear_arm(fname,var,body):
    b=re.sub(r'\s+',' ',body.strip())
    # replace recursive calls by token R
    b2,nrec=re.subn(r'\(?%s \(?%s(?: \+ \d+)?\)?\)?'%(re.escape(fname),re.escape(var)),'R',b)
    if nrec==0: return False
    # remaining must be integer literals and + - * ( ) and R, with no R*R and no var
    if re.search(r'[A-Za-zα-ωℕℤ_]',b2.replace('R','')): return False
    if re.search(r'R\s*\*\s*R|R\s*\^|/|%',b2): return False
    return True
def main_class(m):
    if re.search(r'\bPrime\b|\.Prime|∣| % ',m): return 'divisibility/primality'
    if re.search(r'= 0|≠ 0',m): return 'zero (Skolem)'
    if re.search(r'0 < |< 0|0 ≤|≤ 0|<|≤|>',m): return 'sign/inequality (Positivity)'
    if '=' in m: return 'identity'
    return 'other'
stm={}
for l in open(os.path.join(T,'statements.jsonl')):
    r=json.loads(l)
    if r['depth']==0: stm[r['id']]=r
rows=[]; n=0
d=os.path.join(SNAP,'statements')
for fn in os.listdir(d):
    if not fn.endswith('.lean'): continue
    id_=fn[:-5]
    if id_ not in stm: continue
    n+=1
    txt=open(os.path.join(d,fn),encoding='utf-8',errors='replace').read()
    txt=re.sub(r'/-.*?-/','',txt,flags=re.S)
    lrs=[]
    for m in DEF.finditer(txt):
        fname=m.group(1)
        arms=ARM.findall(m.group(3))
        if arms and all(linear_arm(fname,v,b) for v,k,b in arms):
            lrs.append((fname,max(int(k) for v,k,b in arms)))
    if lrs:
        ms=stm[id_]['main_stmt']
        uses=[f for f,_ in lrs if re.search(r'\b%s\b'%re.escape(f),ms)]
        rows.append(dict(id=id_,src=stm[id_]['src'],lrs=lrs,cls=main_class(ms),status=proved.get(id_,'open'),stmt=ms[:300],uses=bool(uses)))
print('whole-problem statements scanned',n,'LRS-defined',len(rows))
tab=collections.defaultdict(collections.Counter)
for r in rows: tab[r['cls']][r['status']]+=1
print('%-30s %7s %9s %6s'%('main statement','proved','disproved','open'))
for k,c in sorted(tab.items(),key=lambda kv:-sum(kv[1].values())): print('%-30s %7d %9d %6d'%(k,c['proved'],c['disproved'],c['open']))
json.dump(rows,open(os.path.join(T,'skolem_rows.json'),'w'))
import random; random.seed(1)
for cls in ('zero (Skolem)','sign/inequality (Positivity)'):
    sel=[r for r in rows if r['cls']==cls]
    print('\n##',cls,len(sel))
    for r in random.sample(sel,min(9,len(sel))): print(' ',r['id'],r['status'],r['lrs'],'|',r['stmt'][:170])
