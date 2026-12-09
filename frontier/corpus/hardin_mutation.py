"""Sanity test of the checker: it must reject wrong recurrences.
For 300 decided entries (seeded sample), (a) add 1 to one coefficient, (b) claim the recurrence one step
earlier than the entry does (only where the entry gives 'for n > N'). Expect (a) FALSE always;
(b) FALSE whenever the entry's bound is tight."""
import sys, json, random, collections
sys.argv = ['x', '100000']
import hardin_check as ha, hardin_check_b as hb
random.seed(20261209)
ids = [json.loads(l) for f in ('hardin_results.jsonl', 'hardin_results_b.jsonl') for l in open(f)]
ids = [(r['A'], 'A' if i < 1123 else 'B') for i, r in enumerate(ids) if r['verdict'] == 'TRUE' and r['m'] <= 300]
sample = random.sample(ids, 300)
res = collections.Counter()
for A, fam in sample:
    mod = ha if fam == 'A' else hb
    orig = ha.parse_rec
    co0, N0, _ = orig(ha.read_entry(A)[3])
    if co0 is None: res['polynomial form (skipped)'] += 1; continue
    lag = random.choice(sorted(co0))
    def mut_coeff(F, co0=co0, N0=N0, lag=lag):
        c = dict(co0); c[lag] += 1; return c, N0, ''
    for m in (ha, hb): m.parse_rec = mut_coeff
    res['coefficient+1 -> ' + mod.decide(A)['verdict']] += 1
    if N0 is not None:
        def mut_N(F, co0=co0, N0=N0): return dict(co0), N0 - 1, ''
        for m in (ha, hb): m.parse_rec = mut_N
        res['start one step earlier -> ' + mod.decide(A)['verdict']] += 1
    for m in (ha, hb): m.parse_rec = orig
for k, v in sorted(res.items()): print(v, k)
