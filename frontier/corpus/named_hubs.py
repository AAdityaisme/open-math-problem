"""Named hubs: how many open problems (no whole proof on 2026-12-08) mention a named conjecture
in (a) their catalogue text, (b) the doc or hypotheses of one of their reductions."""
import json,re,collections,gzip,sys
L='~/code/conjectures-scratch/lts/'; C='~/code/conjectures-scratch/corpus/'
if len(sys.argv)>1:
    C=sys.argv[1].rstrip('/')+'/'
    proofs=set(json.loads(l)['id'] for l in open(C+'proofs.jsonl'))
else:
    proofs=set(l.strip()[:-5] for l in open(L+'tree/proofs.txt') if l.strip().endswith('.lean'))
G={r['base']:r for r in json.load(open(C+'graph_bases.json'))}
def is_open(b): return b not in proofs and not (b in G and G[b]['status']!='open')
NAMES={
 'Riemann hypothesis (RH/GRH/ERH)': r'riemann hypothesis|riemannhypothesis|\bGRH\b|\bERH\b|generalized riemann|extended riemann|LFunction χ s ≠ 0',
 'Schanuel': r'schanuel|Algebra\.trdeg ℚ \(adjoin ℚ \(Set\.range z',
 'Goldbach (binary/ternary/variants)': r'goldbach',
 'Twin primes / bounded gaps / Polignac': r'twin prime|polignac|de polignac|bounded gaps',
 'Dickson / Schinzel H / Bunyakovsky / Bateman-Horn / Hardy-Littlewood k-tuples': r'dickson|schinzel|bunyakovsk|bateman|hardy.littlewood|k-tuple|prime tuples|prime k-tuples',
 'Legendre / Cramer / Oppermann / Andrica / Firoozbakht (primes in short intervals)': r"legendre's conj|cram[ée]r|oppermann|andrica|firoozbakht|brocard's conj|n \^ 2 < p ∧ p < \(n \+ 1\) \^ 2",
 'abc / Szpiro / Vojta': r'\babc\b conj|abc-conj|abc conjecture|szpiro|vojta|ABC\.radical',
 'Collatz / 3x+1': r'collatz|3x\+1|3n\+1',
 'Artin primitive root': r"artin's (primitive|conj)|artin conj|primitive root conj",
 'Mersenne / Fermat / Wieferich / Wall-Sun-Sun primes': r'mersenne|fermat prime|wieferich|wall.sun.sun|sophie germain',
 'Landau n^2+1 / primes of polynomial form': r'landau|n\^2\s*\+\s*1 (is )?prime|n \^ 2 \+ 1\)\.Prime',
 'Elliott-Halberstam / Lindelof / density hypothesis / pair correlation': r'elliott|halberstam|lindel[öo]f|density hypothesis|pair correlation|montgomery',
 'Baker / linear forms in logarithms / S-unit / Roth / Siegel / Mordell / Thue': r"baker'?s? (theorem|method|bound)|linear forms in log|s-unit|\broth\b|siegel|mordell|\bthue\b|pillai|catalan|tijdeman",
 'Skolem / linear recurrence zeros / positivity problem': r'skolem|positivity problem|mahler.lech',
 'BSD / Birch-Swinnerton-Dyer': r'birch|swinnerton|\bBSD\b',
 'Lehmer / Carmichael totient / perfect numbers / odd perfect': r"lehmer|carmichael's (totient|conj)|odd perfect|perfect number",
 'Erdős-Straus / unit fractions': r'erd[őo]s.straus|egyptian|unit fraction',
 'Normality / digits of constants': r'\bnormal number|normality|normal in base',
 'Irrationality / transcendence of a constant': r'irrational|transcenden',
 'Ramsey numbers': r'ramsey',
 'Hadamard / design existence': r'hadamard|projective plane|block design',
 'P vs NP / complexity lower bounds': r'\bP ≠ NP|P vs|NP-hard|lower bound.*circuit|3SUM|exponential time hypothesis',
}
NAMES={k:re.compile(v,re.I) for k,v in NAMES.items()}
# texts
texts={}
for r in json.load(open(L+'tree/extra2.json'))['rows']: texts[r[0]]=(r[1]+' '+r[4])
cat=json.load(open(L+'tree/catalog.json'))
items=cat.get('problems') or cat.get('rows') or []
print('catalog keys',list(cat.keys()))
redtxt=collections.defaultdict(str)
for l in open(C+'reductions.jsonl'):
    r=json.loads(l); redtxt[r['base']]+=' '+r.get('doc','')+' '+' '.join(r['hyp_defs'])
stm={}
for l in open(C+'statements.jsonl'):
    r=json.loads(l); stm[r['id']]=(r.get('doc','')+' '+r.get('main_stmt',''))
allids=set(texts)|set(stm)|set(G)
cnt=collections.defaultdict(lambda: collections.Counter()); ex=collections.defaultdict(list)
for b in allids:
    if '.R' in b and re.search(r'\.R\d',b): continue
    op=is_open(b)
    t1=texts.get(b,'')+' '+stm.get(b,''); t2=redtxt.get(b,'')
    for name,rx in NAMES.items():
        a=bool(rx.search(t1)); c=bool(rx.search(t2))
        if a or c:
            cnt[name]['open' if op else 'solved']+=1
            if op:
                cnt[name]['open_text' if a else 'open_red_only']+=1
                if len(ex[name])<6: ex[name].append(b)
print('total ids',len(allids),'open',sum(1 for b in allids if is_open(b)))
print('%-80s %6s %6s %8s %8s'%('named hub','open','solved','in text','via red.'))
for name,c in sorted(cnt.items(),key=lambda kv:-kv[1]['open']):
    print('%-80s %6d %6d %8d %8d  %s'%(name,c['open'],c['solved'],c['open_text'],c['open_red_only'],ex[name][:4]))
json.dump({k:dict(v) for k,v in cnt.items()},open(C+'named_hubs.json','w'),indent=1)
