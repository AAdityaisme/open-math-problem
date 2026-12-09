"""Formal classification of the OEIS conjectures by their Lean main statement, conjecturer and status.
Usage: python3 classify.py [TABLE_DIR] [PROOFS_DIR_LISTING_TXT]
Writes oeis_class.jsonl; prints class x status and conjecturer x status tables."""
import json,re,collections,os,sys
C=os.path.dirname(os.path.abspath(__file__))
T=sys.argv[1] if len(sys.argv)>1 else C
L='~/code/conjectures-scratch/lts/'
rows={r[0]:r for r in json.load(open(L+'tree/extra2.json'))['rows'] if r[0].startswith('oeis-')}
unclaimed=set(json.load(open(L+'unclaimed_ids.json')))
P={}
for l in open(os.path.join(T,'proofs.jsonl')):
    r=json.loads(l)
    if r['src']=='oeis' and r['depth']==0: P[r['id']]=r
S={}
for l in open(os.path.join(T,'statements.jsonl')):
    r=json.loads(l)
    if r['src']=='oeis' and r['depth']==0: S[r['id']]=r
redb=collections.Counter()
for l in open(os.path.join(T,'reductions.jsonl')):
    r=json.loads(l)
    if r['src']=='oeis': redb[r['base']]+=1
AUTH=['Colin Barker','R. J. Mathar','Clark Kimberling','Zhi-Wei Sun','Vaclav Kotesovec','R. H. Hardin','Chai Wah Wu','Benoit Cloitre','Vladimir Shevelev','Paul D. Hanna','Ralf Stephan','Thomas Ordowski','Michael Somos','N. J. A. Sloane','Lars Blomberg','Peter Bala','Amiram Eldar','Antti Karttunen','Alois P. Heinz','Seiichi Manyama','Reinhard Zumkeller','Simon Plouffe','Mikhail Kurkov','Ilya Gutkovskiy','Gary W. Adamson','Wolfdieter Lang','Michel Marcus','Jon E. Schoenfield','Robert Israel','John W. Layman','Philippe Deléham','Paul Barry','Emeric Deutsch','David A. Corneth','Alex Ratushnyak','Juri-Stepan Gerasimov','Pierre CAMI','Farideh Firoozbakht','Max Alekseyev','Sean A. Irvine','Andrew Howroyd','Altug Alkan','Jaroslav Krizek','Eric W. Weisstein','Charlie Neder','Bill McEachen','Lechoslaw Ratajczak','Giovanni Teofilatto','Amarnath Murthy','Leroy Quet','Jonathan Vos Post','Robert G. Wilson v','Joerg Arndt','Kevin Ryde','Richard J. Mathar','Christian Krause','Thomas Scheuerle','Hugo Pfoertner','Jianing Song','Davide Rotondo']
def author(text):
    hits=[(text.find(a),a) for a in AUTH if a in text]
    return min(hits)[1] if hits else 'other/unattributed'
REC_TERM=r'a \(n\s*[-+]\s*\d+\)'
def lean_class(m):
    c=[]
    lin=len(re.findall(REC_TERM,m))
    polyc=re.search(r'\(n : [ℤℚℝ]\)[^,]{0,40}\*\s*\(?a \(n|\bn\s*\*\s*\(?a \(n|\(n\s*[-+]\s*\d+\)\s*\*\s*\(?a \(n|\* \(n : ℤ\)\s*[-+)]|\(n : ℚ\) \* a',m)
    if 'PowerSeries' in m or 'mk a *' in m or re.search(r'\bX \^',m): c.append('gf')
    if lin>=1 and re.search(r'∀ n',m):
        c.append('prec' if polyc else 'crec')
    if re.search(r'Tendsto|IsEquivalent|=O\[|=o\[|IsBigO|IsLittleO|atTop',m): c.append('asymptotic')
    if re.search(r'Real\.sqrt|goldenRatio|φ',m) and re.search(r'<',m) and 'Tendsto' not in m: c.append('irrational_bound')
    if re.search(r'Set\.Infinite|\.Infinite\b|∀ N : ℕ, ∃ \w+ : ℕ, N <|∀ N, ∃ \w+ > N',m): c.append('infinite')
    if re.search(r'= \{[\d, ]*\}|Set\.Finite|IsGreatest|\.Finite\b|= ∅|ncard = \d',m): c.append('finite_set')
    if re.search(r'Prime|primeCounting|Nat\.nth Nat\.Prime|\bprime',m): c.append('prime')
    if re.search(r'∀ n : ℕ,(?: \d+ (?:≤|<) n →)? (?:0 < \w+ n|\w+ n ≠ 0|1 ≤ \w+ n|0 ≤ \w+ n)\s*$',m) or re.search(r'∀ n : ℕ,(?: \d+ (?:≤|<) n →)? ∃',m): c.append('positivity_exists')
    if re.search(r' % |∣|ZMod|≡|Even|Odd',m): c.append('congruence')
    if re.search(r'A\d{6}|a\d{6}',m): c.append('cross_seq')
    if re.search(r'Function\.Periodic|a \(n \+ \d+\) = a n\b',m): c.append('periodic')
    if re.search(r'Equiv\.Perm|Function\.Bijective|BijOn|Function\.Injective|Surjective',m): c.append('bijection')
    if not c:
        if re.search(r'∀ n : ℕ.*a n\s*=|∀ \(?n : ℕ\)?.*=',m): c.append('closed_form')
        elif re.search(r'<|≤',m): c.append('inequality')
        else: c.append('other')
    return c
def kind(name):
    n=name.lower()
    if re.search(r'number of .{0,60}arrays|\d+\s*x\s*n .*arrays|n\s*x\s*\d+ .*arrays|nxk|binary arrays',n): return 'array_count (Hardin-type)'
    if 'cellular automaton' in n or re.search(r'"rule \d+"|rule \d+',n): return 'cellular automaton'
    if re.search(r'coordination sequence',n): return 'coordination sequence'
    if re.search(r'expansion of|g\.f\.|e\.g\.f',n): return 'series expansion'
    if re.search(r'fixed point of the morphism|morphism|substitution|positions of|complement of a\d|beatty|floor\(n\*',n): return 'morphic / Beatty / positions'
    if re.search(r'permutations|avoiding|words|walks|paths|trees|partitions|graphs|polyomino|compositions|matchings|tilings|colorings|necklaces|lattice',n): return 'combinatorial count'
    if re.search(r'prime|divisor|sigma|phi\(|totient|squarefree|semiprime|composite',n): return 'primes / arithmetic functions'
    if re.search(r'number of solutions|x\^2|y\^2|diophant|sum of (two|three|four|\d+) (squares|cubes)',n): return 'Diophantine'
    return 'other'
out=open(os.path.join(T,'oeis_class.jsonl'),'w')
tabs={k:collections.defaultdict(collections.Counter) for k in ('lean','kind','author')}
stc=collections.Counter()
for id_,r in rows.items():
    name,text=r[1],r[4]
    if id_ in P: st='disproved' if 'OMA.disproof' in P[id_]['decl_names'] else 'proved'
    elif redb.get(id_): st='partial (reduction open)'
    elif id_ in unclaimed: st='untouched'
    else: st='no proof'
    m=S[id_]['main_stmt'] if id_ in S else ''
    lc=lean_class(m) if m else ['(no Lean statement)']
    k=kind(name); a=author(text)
    stc[st]+=1
    for x in lc: tabs['lean'][x][st]+=1
    tabs['kind'][k][st]+=1; tabs['author'][a][st]+=1
    out.write(json.dumps(dict(id=id_,name=name,status=st,lean=lc,kind=k,author=a,stmt=m[:600],pbytes=P[id_]['bytes'] if id_ in P else None))+'\n')
print('OEIS conjectures',len(rows),'with Lean statement',sum(1 for i in rows if i in S)); print(dict(stc))
cols=['proved','disproved','partial (reduction open)','no proof','untouched']
for tn in ('lean','kind','author'):
    print('\n== by',tn); print('%-34s'%''+''.join('%10s'%c[:9] for c in cols)+'%8s %9s %7s'%('total','unsolved','false'))
    for k,c in sorted(tabs[tn].items(),key=lambda kv:-sum(kv[1].values()))[:40]:
        tot=sum(c.values()); dec=c['proved']+c['disproved']
        print('%-34s'%k[:34]+''.join('%10d'%c[x] for x in cols)+'%8d %8.1f%% %6.1f%%'%(tot,100*(tot-dec)/tot,100*c['disproved']/max(1,dec)))
