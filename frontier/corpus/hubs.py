"""Hub ranking from the reduction graph. Usage: python3 hubs.py [TABLE_DIR]   (needs graph.py run first)
For every base problem still open, take its open leaves (unproved hypotheses that would close it).
 1. shape of each open leaf (what kind of statement is left over)
 2. self-contained leaves (no problem-local names) shared by >= 2 base problems  -> true hubs
 3. named conjectures: base problems with an open leaf (or reduction doc) that is a named conjecture
 4. leaves whose quantifiers are all bounded -> waiting on computation only"""
import json,re,sys,collections,os
T=(sys.argv[1] if len(sys.argv)>1 else '.').rstrip('/')+'/'
R={}
for l in open(T+'reductions.jsonl'):
    r=json.loads(l); R[r['id']]=r
G=json.load(open(T+'graph_bases.json'))
def leaf_text(leaf):
    m=re.match(r'(.*)\.H(\d+)$',leaf)
    if not m or m.group(1) not in R: return None
    h=R[m.group(1)]['hyp_defs']; k=int(m.group(2))-1
    return h[k] if k<len(h) else None
WL=set('''Prime Nat Int Real Complex Finset Set True False Even Odd Irrational Transcendental RiemannHypothesis Summable Tendsto atTop
 Squarefree IsSquare Function Filter Polynomial Matrix ZMod Fin List Multiset Fintype Infinite Finite Bool Type Prop fun let in if then else
 by with at from have show Icc Ico Ioc Ioo range filter card sum prod univ log exp sqrt pi cos sin abs min max gcd lcm choose factorial succ pred
 toFinset ncard encard image map id not and or Coprime Monotone StrictMono Injective Surjective Bijective IsLeast IsGreatest sSup sInf deriv
 IsBigO IsLittleO IsEquivalent Asymptotics nhds mod div dvd'''.split())
IDENT=re.compile(r"[A-Za-zα-ω_][\w₀-₉']*")
BSYM=re.compile(r"∀|∃|fun|λ|∑|∏|\(|:|,|=>|∈|let")
def self_contained(t):
    """no problem-local names: every identifier is bound in the text, qualified (Nat.Prime), or a known global."""
    if len(t)>700: return False
    b=set(); binding=False; start=0
    for m in BSYM.finditer(t):
        sym=m.group(0)
        if sym in ('∀','∃','fun','λ','∑','∏','(','let'):
            binding=True; start=m.end()
        elif binding and sym in (':',',','=>','∈'):
            for x in IDENT.findall(t[start:m.start()]): b.add(x)
            binding=False
    for m in IDENT.finditer(t):
        name,st=m.group(0),m.start()
        if name in b or name in WL: continue
        if st>0 and t[st-1]=='.': continue
        end=st+len(name)
        if end<len(t) and t[end]=='.' and name[0].isupper(): continue
        if name[0].isupper() and len(name)>3: continue
        return False
    return True
def shape(t):
    t=t[:500]
    bounded=bool(re.search(r'(≤|<) \d+ →',t)) and not re.search(r'∃ \w+ : ℕ, ∀|Tendsto|atTop|Infinite',t) and bool(re.match(r'\(?∀',t))
    if re.search(r'RiemannHypothesis|riemannZeta|LFunction',t): return 'zeta / L-function zeros'
    if re.search(r'Tendsto|atTop|IsBigO|IsLittleO|IsEquivalent|∀ᶠ',t): return 'asymptotic / limit'
    if re.search(r'Irrational|Transcendental|trdeg|LinearIndependent ℚ',t): return 'irrationality / transcendence'
    if re.search(r'\.Prime|Nat\.Prime|Prime ',t): return 'bounded range, primes (computation)' if bounded and len(t)<400 else 'existence / distribution of primes'
    if bounded: return 'bounded range (computation)'
    if ('<' in t or '≤' in t or '>' in t) and '=' not in t.replace('≤','').replace('≥','').replace('≠','').replace('=>',''): return 'inequality / positivity for all large n'
    if re.search(r'∃',t) and re.search(r'∀',t): return 'existence for every n (∀∃)'
    if re.search(r'∃',t): return 'existence of an object'
    if re.search(r'=',t): return 'identity / equation'
    return 'other'
NAMED={
 'Riemann hypothesis / GRH':r'RiemannHypothesis|GRH|riemann hypothesis|LFunction χ s ≠ 0|generalized riemann',
 'Goldbach (binary or ternary)':r'goldbach|a\.Prime ∧ b\.Prime ∧ c\.Prime ∧ a \+ b \+ c|p\.Prime ∧ q\.Prime ∧ p \+ q = ',
 'twin primes / Polignac / bounded gaps':r'twin prime|polignac|\(p \+ 2\)\.Prime',
 'prime k-tuples (Dickson, Schinzel H, Bateman-Horn, Hardy-Littlewood)':r'dickson|schinzel|bunyakovsk|bateman|hardy.littlewood|k-tuple',
 'primes in short intervals (Legendre, Cramér, Oppermann)':r"legendre.s conj|cram[ée]r|oppermann|n \^ 2 < p ∧ p < \(n \+ 1\) \^ 2|andrica|firoozbakht",
 'abc / Szpiro / Vojta':r'ABC\.radical|\babc\b|szpiro|vojta',
 'Schanuel':r'schanuel|Algebra\.trdeg ℚ \(adjoin ℚ \(Set\.range z',
 'Collatz':r'collatz',
 'effective Diophantine (Baker, Roth, S-units, Mordell, Thue, Siegel)':r"baker|linear forms in log|s-unit|\broth'?s?\b|siegel|mordell|\bthue\b|pillai",
 'Artin primitive roots':r'\bartin\b',
 'Skolem / zeros or sign of a linear recurrence':r'skolem|positivity problem',
 'Elliott-Halberstam / zero density':r'elliott|halberstam|density hypothesis|bombieri',
}
NAMED={k:re.compile(v,re.I) for k,v in NAMED.items()}
openb=[g for g in G if g['status']=='open']
leaves=collections.defaultdict(set)     # text -> bases
shp=collections.Counter(); shp_b=collections.defaultdict(set); nleaf=0
named=collections.defaultdict(set); named_leaf=collections.defaultdict(set)
docs=collections.defaultdict(str)
for r in R.values(): docs[r['base']]+=' '+r.get('doc','')
for g in openb:
    for lf in g['leaves']:
        t=leaf_text(lf)
        if not t: continue
        nleaf+=1; s=shape(t); shp[s]+=1; shp_b[s].add(g['base'])
        if self_contained(t): leaves[re.sub(r'\s+',' ',t)].add(g['base'])
        for k,rx in NAMED.items():
            if rx.search(t[:1500]): named_leaf[k].add(g['base'])
    for k,rx in NAMED.items():
        if rx.search(docs[g['base']][:20000]): named[k].add(g['base'])
print('open base problems with a reduction tree:',len(openb),' open leaves (first 50 per problem):',nleaf)
print('\n== 1. what is left over: shape of open leaves')
print('%-46s %7s %9s'%('shape','leaves','problems'))
for s,c in shp.most_common(): print('%-46s %7d %9d'%(s,c,len(shp_b[s])))
print('\n== 2. self-contained open statements that >=2 problems wait on')
sh=sorted(((len(v),t,sorted(v)) for t,v in leaves.items() if len(v)>=2),reverse=True)
print('count',len(sh))
for n,t,v in sh[:40]: print(n,'|',t[:210],'|',', '.join(v[:4]))
print('\n== 3. named conjectures: open problems whose reduction names it (doc) / has it as an open leaf')
for k in sorted(NAMED,key=lambda k:-len(named[k]|named_leaf[k])):
    print('%-70s %5d %5d   %s'%(k,len(named[k]|named_leaf[k]),len(named_leaf[k]),', '.join(sorted(named_leaf[k]|named[k])[:3])))
json.dump(dict(shape={s:[c,len(shp_b[s])] for s,c in shp.items()},shared=[(n,t,v[:12]) for n,t,v in sh[:200]],
               named={k:sorted(named[k]|named_leaf[k]) for k in NAMED}),open(T+'hubs.json','w'))
