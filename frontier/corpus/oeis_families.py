"""Join the 18,452 OEIS conjectures (text) with proof status and classify by shape.
Writes oeis_table.jsonl and prints the family x status table."""
import json, re, collections, os
L='~/code/conjectures-scratch/lts/'
C='~/code/conjectures-scratch/corpus/'
rows=[r for r in json.load(open(L+'tree/extra2.json'))['rows'] if r[0].startswith('oeis-')]
allproofs=set(l.strip()[:-5] for l in open(L+'tree/proofs.txt') if l.strip().endswith('.lean'))
allreds=set(l.strip()[:-5] for l in open(L+'tree/reductions.txt') if l.strip().endswith('.lean'))
unclaimed=set(json.load(open(L+'unclaimed_ids.json')))
clone={}
for l in open(C+'proofs.jsonl'):
    r=json.loads(l)
    if r['id'].startswith('oeis-') and r['depth']==0:
        clone[r['id']]=r
redbases=collections.Counter(re.split(r'\.R\d',x)[0] for x in allreds)

def shape(name,t):
    tl=t.lower(); s=[]
    cf = re.search(r'a\(n\)\s*=\s*[-+]?\s*\d*\s*\*?\s*a\(n\s*-\s*\d+\)',t) is not None
    gf_rat = re.search(r'g\.f\.:?\s*[^.]{0,400}?/\s*\(',tl) is not None and 'satisf' not in tl
    if cf or gf_rat or 'linear recurrence' in tl or 'signature' in tl: s.append('cfinite')
    if re.search(r'd-finite|p-recursive|holonomic',tl) or re.search(r'\(?-?\d*\*?n[^=;]{0,60}\)?\s*\*\s*a\(n\)\s*[-+=]',t): s.append('dfinite')
    if re.search(r'g\.f\.[^.]{0,80}satisf|a\(x\)\s*=|algebraic',tl): s.append('gf_eq')
    if re.search(r'~|asymptotic|limit|lim_|lim ',tl): s.append('asymptotic')
    if re.search(r'a\(n\)\s*>\s*0|a\(n\)\s*>=\s*1|always exists|always positive|is positive',tl): s.append('positivity')
    if re.search(r'infinite|infinitely',tl): s.append('infinitude')
    if re.search(r'permutation of',tl): s.append('permutation')
    if re.search(r'\bmod\b|congruen|divisible|divides',tl): s.append('congruence')
    if re.search(r'\bprime',tl): s.append('primes')
    if re.search(r'periodic|period ',tl): s.append('periodic')
    if re.search(r'no (other|more|further) terms|complete|finite|only terms|full list|are the only',tl): s.append('finite_list')
    if re.search(r'a\(n\)\s*=\s*a\d{6}|same as a\d{6}|equals a\d{6}|transform of|= a\d{6}\(',tl): s.append('cross_seq')
    if re.search(r'a\(n\)\s*=',t) and not s: s.append('closed_form')
    if re.search(r'<=|>=|<|>|at most|at least|bound',tl) and not s: s.append('bound')
    return s or ['other']

def kind(name):
    n=name.lower()
    if re.search(r'number of .{0,40}\d+\s*x\s*n|number of n\s*x\s*\d+|number of \(?n\+?\d*\)?\s*x\s*\(?\d|arrays',n): return 'array_count'
    if 'cellular automaton' in n or 'rule ' in n: return 'cellular'
    if re.search(r'coordination sequence|tiling|net',n): return 'coordination'
    if re.search(r'expansion of|g\.f\.',n): return 'expansion'
    if re.search(r'permutations|avoiding|words|walks|paths|trees|partitions|graphs|polyomino|compositions|matchings|tilings|colorings',n): return 'combinatorial_count'
    if re.search(r'prime|divisor|sigma|phi|totient|squarefree|semiprime',n): return 'arithmetic'
    return 'other'

out=open(C+'oeis_table.jsonl','w')
tab=collections.defaultdict(collections.Counter); ktab=collections.defaultdict(collections.Counter)
st_count=collections.Counter()
for r in rows:
    id_,name,text=r[0],r[1],r[4]
    if id_ in clone:
        st='disproved' if 'OMA.disproof' in clone[id_]['decl_names'] else 'proved'
    elif id_ in allproofs: st='solved_after_clone'
    elif id_ in unclaimed: st='unclaimed'
    elif redbases.get(id_): st='in_reduction'
    else: st='open_attempt'
    sh=shape(name,text); k=kind(name)
    st_count[st]+=1
    for x in sh: tab[x][st]+=1
    ktab[k][st]+=1
    out.write(json.dumps(dict(id=id_,name=name,text=text,status=st,shape=sh,kind=k,rank=r[7] if len(r)>7 else None))+'\n')
out.close()
cols=['proved','disproved','solved_after_clone','in_reduction','open_attempt','unclaimed']
print('status',dict(st_count))
def show(t):
    print('%-20s'%''+''.join('%10s'%c[:9] for c in cols)+'     total  unsolved%')
    for k,c in sorted(t.items(),key=lambda kv:-sum(kv[1].values())):
        tot=sum(c.values()); uns=c['in_reduction']+c['open_attempt']+c['unclaimed']
        print('%-20s'%k+''.join('%10d'%c[x] for x in cols)+'%10d %8.1f%%'%(tot,100*uns/tot)+'  disproved/decided %.1f%%'%(100*c['disproved']/max(1,c['proved']+c['disproved'])))
print('\n== by conjecture shape (a conjecture can have several)'); show(tab)
print('\n== by sequence kind'); show(ktab)
