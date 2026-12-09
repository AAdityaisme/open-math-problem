"""What closes if a hub is proved?  Usage: python3 whatif.py [TABLE_DIR]
AND-OR evaluation of the reduction graph with every open leaf whose text matches a hub pattern set to true.
A base problem 'closes' if it has no whole proof now and becomes solved. Also counts problems that get nearer
(fewer open leaves on their cheapest route are not computed; 'touches' = has at least one matching open leaf)."""
import json,re,sys,collections
sys.setrecursionlimit(100000)
T=(sys.argv[1] if len(sys.argv)>1 else 't9').rstrip('/')+'/'
R={}
for l in open(T+'reductions.jsonl'):
    r=json.loads(l); R[r['id']]=r
proofs=set(json.loads(l)['id'] for l in open(T+'proofs.jsonl'))
kids=collections.defaultdict(list)
for rid in R:
    m=re.match(r'(.*)\.R\d+$',rid)
    if m: kids[m.group(1)].append(rid)
def text(leaf):
    m=re.match(r'(.*)\.H(\d+)$',leaf)
    if not m or m.group(1) not in R: return ''
    h=R[m.group(1)]['hyp_defs']; k=int(m.group(2))-1
    return h[k][:1500] if k<len(h) else ''
def solved(p,rx,memo,hit):
    if p in memo: return memo[p]
    memo[p]=False
    if p in proofs: memo[p]=True; return True
    if rx is not None and not kids.get(p):
        t=text(p)
        if t and rx.search(t): hit.add(p); memo[p]=True; return True
    for rid in kids.get(p,[]):
        if all(solved('%s.H%d'%(rid,k),rx,memo,hit) for k in range(1,R[rid]['hyps']+1)):
            memo[p]=True; return True
    return False
bases=sorted(set(r['base'] for r in R.values()))
base0={}; m0={}
for b in bases: base0[b]=solved(b,None,m0,set())
openb=[b for b in bases if not base0[b]]
print('open base problems with a reduction tree:',len(openb))
HUBS={
 'RH + GRH (Dirichlet L) + ERH (number fields)':r'^RiemannHypothesis$|ExtendedRiemannHypothesis|GeneralizedRiemannHypothesis|DirichletCharacter\.LFunction χ s ≠ 0|riemannZeta s = 0 → .*s\.re = 1 / 2',
 'RH only (the statement RiemannHypothesis)':r'^RiemannHypothesis$',
 'abc (any explicit abc-type bound on radical)':r'ABC\.radical|Pairwise Nat\.Coprime → a \+ b = c → \(c : ℝ\) < K \*',
 'Schanuel (trdeg form)':r'Algebra\.trdeg ℚ \(adjoin ℚ \(Set\.range z',
 'binary Goldbach-type leaf (n = p + q, both prime)':r'p\.Prime ∧ q\.Prime ∧ (?:\w+ = p \+ q|p \+ q = )',
 'twin-prime-type leaf ((p+2) prime infinitely often / for every n)':r'\(p \+ 2\)\.Prime',
 'primes in short intervals leaf (Legendre/Cramér-type)':r'n \^ 2 < p ∧ p < \(n \+ 1\) \^ 2|x < \(p : ℝ\) ∧ \(p : ℝ\) ≤ x \+ \(Real\.log x\) \^ 2',
 'every leaf that is a bounded computation':None,
}
for name,pat in HUBS.items():
    if pat is None: continue
    rx=re.compile(pat); memo={}; hit=set()
    closes=[b for b in openb if solved(b,rx,memo,hit)]
    # touches: open bases with a matching open leaf anywhere in the tree
    touch=set()
    for p in list(R):
        for k in range(1,R[p]['hyps']+1):
            lf='%s.H%d'%(p,k)
            if lf not in proofs and not kids.get(lf):
                t=text(lf)
                if t and rx.search(t): touch.add(R[p]['base'])
    touch=[b for b in touch if not base0[b]]
    print('\n%-64s closes %3d   touches %3d'%(name,len(closes),len(touch)))
    print('   closes:',', '.join(closes[:14]))
