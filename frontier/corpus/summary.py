"""Headline tables not printed by the other scripts. Usage: python3 summary.py [TABLE_DIR]
 1. OEIS conjectures: union of identity shapes vs prime/existence shapes vs rest (from oeis_class.jsonl)
 2. Lean bytes spent by Left to Solve on the families whose statement supplies its own finite-state model
 3. Hardin experiment totals (hardin_results*.jsonl, hardin_big_*.jsonl) and cross-check with Left to Solve"""
import json,collections,sys,statistics as st,os
T=(sys.argv[1] if len(sys.argv)>1 else 't9').rstrip('/')+'/'
rows=[json.loads(l) for l in open(T+'oeis_class.jsonl')]
ID={'gf','crec','prec','periodic'}; HARD={'prime','positivity_exists','infinite','finite_set'}
def line(sel,name):
    c=collections.Counter(r['status'] for r in sel); tot=len(sel); dec=c['proved']+c['disproved']
    print('%-44s total %5d proved %5d disproved %4d unsolved %5d (%.1f%%) false-of-decided %.1f%%'%(name,tot,c['proved'],c['disproved'],tot-dec,100*(tot-dec)/tot,100*c['disproved']/max(1,dec)))
line(rows,'all OEIS conjectures')
line([r for r in rows if set(r['lean'])&ID],'identity shapes gf/crec/prec/periodic')
line([r for r in rows if set(r['lean'])&HARD],'prime/exists/infinite/finite-set shapes')
line([r for r in rows if not set(r['lean'])&(ID|HARD)],'everything else')
allp=sum(1 for r in rows if r['status']=='proved'); idp=sum(1 for r in rows if r['status']=='proved' and set(r['lean'])&ID)
print('identity-shape share of OEIS proofs: %d of %d = %.1f%%'%(idp,allp,100*idp/allp))
pb=lambda sel:[r['pbytes'] for r in sel if r['pbytes']]
for name,sel in [('identity shapes',[r for r in rows if set(r['lean'])&ID]),('all OEIS',rows)]+[(k,[r for r in rows if r['kind']==k]) for k in ('array_count (Hardin-type)','cellular automaton','coordination sequence')]:
    x=pb(sel); print('%-28s Lean files %5d total MB %6.1f median KB %6.1f'%(name,len(x),sum(x)/1e6,st.median(x)/1e3))
H=os.path.dirname(os.path.abspath(__file__))+'/'
if os.path.exists(H+'hardin_results.jsonl'):
    stt={r['id']:r['status'] for r in rows}; allv={}
    for f in ('hardin_results.jsonl','hardin_results_b.jsonl'):
        for l in open(H+f):
            r=json.loads(l); allv[r['A']]=r
    for f in ('hardin_big_big.jsonl','hardin_results_b_large2.jsonl'):
        for l in open(H+f):
            r=json.loads(l)
            if r['verdict']=='TRUE': allv[r['A']]=r
    print('Hardin families A+B:',len(allv),dict(collections.Counter(r['verdict'] for r in allv.values())))
    print('verdict x Left to Solve status:',dict(collections.Counter((r['verdict'],stt.get('oeis-'+A.lower(),'not listed')) for A,r in allv.items())))
    Tt=[r for r in allv.values() if r['verdict']=='TRUE']
    print('states: median %s max %s | order: median %s max %s | OEIS data terms reproduced %d'%(st.median(r['m'] for r in Tt),max(r['m'] for r in Tt),st.median(r['order'] for r in Tt),max(r['order'] for r in Tt),sum(r.get('data_terms',0) for r in Tt)))
