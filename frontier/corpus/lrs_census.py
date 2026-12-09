"""Census of linear-recurrence (Skolem-neighbourhood) statements. Usage: python3 lrs_census.py [TABLE_DIR]
Needs skolem_scan.py run first (writes skolem_rows.json: statements that DEFINE a sequence by a
constant-coefficient linear recursion). Adds statements that name Fibonacci / Lucas / Pell / ... and
classifies the main statement. Keyword-and-pattern scan: a lower bound, with some misfiles (see CORPUS.md)."""
import json,re,collections,sys
T=(sys.argv[1] if len(sys.argv)>1 else 't9').rstrip('/')
proved={}
for l in open(T+'/proofs.jsonl'):
    r=json.loads(l)
    if r['depth']==0: proved[r['id']]='disproved' if 'OMA.disproof' in r['decl_names'] else 'proved'
lrsdef={r['id']:r for r in json.load(open(T+'/skolem_rows.json'))}
NAMED=re.compile(r'Nat\.fib|\bfib\b|[Ll]ucas|[Pp]ell\b|tribonacci|[Jj]acobsthal|[Pp]adovan|[Pp]errin|LinearRecurrence|IsRecurrence|linear recurrence',re.I)
rows=[]
for l in open(T+'/statements.jsonl'):
    r=json.loads(l)
    if r['depth']!=0: continue
    ms=r['main_stmt']
    if r['id'] in lrsdef or NAMED.search(ms):
        rows.append(dict(id=r['id'],src=r['src'],stmt=ms,status=proved.get(r['id'],'open')))
def cls(m):
    if re.search(r'Prime|prime|Squarefree|∣| % |ZMod|≡|gcd|factor',m): return 'arithmetic of terms (primes, divisibility)'
    if re.search(r'Tendsto|atTop|IsEquivalent|IsBigO',m): return 'asymptotic'
    if re.search(r'\^ 2|IsSquare|factorial|!|\^ k|IsPerfectPower|∃ \w+ : ℕ, .* = ',m) and re.search(r'Finite|= \{|↔|→ \w+ = \d|≤ \d+\b',m): return 'intersection / exponential Diophantine (LRS = other family)'
    if re.search(r'≠ 0|= 0 ↔|= 0 →|¬ .* = 0|∃ \w+[^,]*, .* = 0',m) and len(m)<260: return 'zero set (Skolem)'
    if re.search(r'<|≤',m) and not re.search(r'=(?!>)',m.replace('≤','').replace('≥','')): return 'sign / inequality for all n (Positivity)'
    return 'identity / closed form / recurrence'
tab=collections.defaultdict(collections.Counter)
for r in rows:
    r['c']=cls(r['stmt']); tab[r['c']][r['status']]+=1
print('LRS-defined or LRS-named whole statements:',len(rows),dict(collections.Counter(r['status'] for r in rows)))
print('%-62s %7s %9s %6s'%('class','proved','disproved','open'))
for k,c in sorted(tab.items(),key=lambda kv:-sum(kv[1].values())): print('%-62s %7d %9d %6d'%(k,c['proved'],c['disproved'],c['open']))
json.dump(rows,open(T+'/lrs_rows.json','w'))
