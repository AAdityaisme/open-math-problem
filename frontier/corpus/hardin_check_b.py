#!/usr/bin/env python3
"""Decision procedure, family B of Hardin's empirical recurrences: arrays avoiding consecutive patterns.
  B1: "Number of nXk 0..q arrays avoiding P [and P'] horizontally and Q [and Q'] vertically."
  B2: "Number of (n+s)Xk binary arrays avoiding patterns P and P' in rows[,] [and] columns [and nw-to-se diagonals]."
Same method and soundness theorem as hardin_check.py (which see). 67 of these are listed on Left to Solve,
so this family doubles as a cross-check against the Lean verdicts.
Usage: python3 hardin_check_b.py [max_states=1100] [procs=4] -> hardin_results_b.jsonl"""
import re, json, sys, os, time, itertools
from multiprocessing import Pool
from fractions import Fraction
from hardin_check import read_entry, parse_rec, SEQ, HERE

B1 = re.compile(r'^Number of (\w+) ?X ?(\w+) 0\.\.(\d) arrays avoiding ((?:\d )+\d)(?: and ((?:\d )+\d))? horizontally and '
                r'((?:\d )+\d)(?: and ((?:\d )+\d))? vertically\.?$')
B2 = re.compile(r'^Number of \(n\+(\d)\) ?X ?(\d+) binary arrays avoiding patterns (\d+)(?: and (\d+))? in rows(,| and) columns'
                r'( and nw-to-se diagonals)?\.?$')
MAXS = int(sys.argv[1]) if len(sys.argv) > 1 else 1100


def parse_name(name):
    m = B1.match(name)
    if m:
        R, C, q, h1, h2, v1, v2 = m.groups()
        if (R == 'n') == (C == 'n'): return None
        Hp = [tuple(int(x) for x in p.split()) for p in (h1, h2) if p]
        Vp = [tuple(int(x) for x in p.split()) for p in (v1, v2) if p]
        long_rows = (R == 'n'); k = int(C if long_rows else R)
        within, across = (Hp, Vp) if long_rows else (Vp, Hp)
        return dict(k=k, q=int(q) + 1, within=within, across=across, diag=[], shift=0)
    m = B2.match(name)
    if m:
        s, k, p1, p2, _, dg = m.groups()
        P = [tuple(int(ch) for ch in p) for p in (p1, p2) if p]
        return dict(k=int(k), q=2, within=P, across=P, diag=P if dg else [], shift=int(s))
    return None


def has_sub(seq, pat):
    L = len(pat)
    return any(tuple(seq[i:i + L]) == pat for i in range(len(seq) - L + 1))


def build(spec):
    k, q = spec['k'], spec['q']
    slices = [s for s in itertools.product(range(q), repeat=k) if not any(has_sub(s, p) for p in spec['within'])]
    A2 = set(p for p in spec['across'] if len(p) == 2); A3 = set(p for p in spec['across'] if len(p) == 3)
    D2 = set(p for p in spec['diag'] if len(p) == 2); D3 = set(p for p in spec['diag'] if len(p) == 3)
    if any(len(p) > 3 for p in spec['across'] + spec['diag']): return None
    def pair_ok(c, nx):
        if any((c[j], nx[j]) in A2 for j in range(k)): return False
        if any((c[j], nx[j + 1]) in D2 for j in range(k - 1)): return False
        return True
    def tri_ok(p, c, nx):
        if any((p[j], c[j], nx[j]) in A3 for j in range(k)): return False
        if any((p[j], c[j + 1], nx[j + 2]) in D3 for j in range(k - 2)): return False
        return True
    start = [(a, b) for a in slices for b in slices if pair_ok(a, b)]
    if len(start) > MAXS: return 'too-big'
    startset = set(start)
    succ = {st: [(st[1], nx) for nx in slices if (st[1], nx) in startset and tri_ok(st[0], st[1], nx)] for st in start}
    idx = {st: i for i, st in enumerate(start)}          # every state is reachable (start) and accepting
    T = [[idx[t] for t in succ[st]] for st in start]
    return len(slices), T, [1] * len(start), list(range(len(start)))


def terms(a1, T, v, u, upto):
    a = [None, a1]; m = len(T)
    for n in range(2, upto + 1):
        a.append(sum(v[i] for i in u))
        if n < upto:
            w = [0] * m
            for i, x in enumerate(v):
                if x:
                    for t in T[i]: w[t] += x
            v = w
    return a


POLY = re.compile(r'^Empirical: a\(n\) = ([^.;:]*?n[^.;:a]*?)(?: for n\s*>\s*(\d+))?\.?$')


def parse_poly(F):
    """'Empirical: a(n) = (1/9)*n^6 + (4/3)*n^5 - 7*n + 4 [for n>2].' -> ({deg: Fraction}, N) or (None, None)."""
    for line in F:
        m = POLY.match(line.strip())
        if not m or 'a(n-' in line: continue
        body = m.group(1).replace(' ', '')
        co = {}; ok = True
        for sign, term in re.findall(r'([+-]?)([^+-]+)', body):
            mm = re.match(r'^(?:\((\d+)/(\d+)\)|(\d+))?\*?(?:(n)(?:\^(\d+))?)?$', term)
            if not mm or not term: ok = False; break
            c = Fraction(int(mm.group(1)), int(mm.group(2))) if mm.group(1) else Fraction(int(mm.group(3)) if mm.group(3) else 1)
            deg = (int(mm.group(5)) if mm.group(5) else 1) if mm.group(4) else 0
            co[deg] = co.get(deg, 0) + (-c if sign == '-' else c)
        if ok and co and max(co) >= 1: return co, (int(m.group(2)) if m.group(2) else None)
    return None, None


def decide(A):
    t0 = time.time()
    name, data, off, F = read_entry(A)
    spec = parse_name(name)
    if spec is None: return dict(A=A, verdict='unparsed-name')
    co, N, fline = parse_rec(F)
    poly = None
    if co is None:
        poly, N = parse_poly(F)
        if poly is None: return dict(A=A, verdict='unparsed-recurrence', line=(fline or '')[:160])
    b = build(spec)
    if b is None: return dict(A=A, verdict='unparsed-name')
    if b == 'too-big': return dict(A=A, verdict='skipped-size', k=spec['k'])
    a1, T, v, u = b
    m = len(T)
    zero = (off == 0 and spec['shift'] == 0)        # a(0) = 1 is the empty array, not part of the automaton
    if zero: off = 1; data = data[1:]
    if poly is not None:
        # a(n) - p(n) lies in a representation of dimension m + deg + 1 (direct sum with a Jordan block),
        # so it is 0 for all n >= lo once it is 0 for m + deg + 1 consecutive n >= lo.
        deg = max(poly); shift = off - 1 - spec['shift']
        lo = max((N + 1) if N is not None else off, off)
        hi = lo + m + deg + 1
        a = terms(a1, T, v, u, max(hi, len(data) + off) - shift + 1)
        val = lambda n: a[n - shift]
        if not all(val(off + i) == x for i, x in enumerate(data)):
            return dict(A=A, verdict='data-mismatch', k=spec['k'], m=m)
        fail = next((n for n in range(lo, hi + 1) if sum(c * n ** e for e, c in poly.items()) != val(n)), None)
        return dict(A=A, verdict='TRUE' if fail is None else 'FALSE', k=spec['k'], q=spec['q'], m=m, order=deg + 1, N=lo - 1,
                    data_terms=len(data), checked_to=hi, first_fail=fail, form='polynomial', secs=round(time.time() - t0, 1))
    d = max(co)
    Nclaim = N if N is not None else d + off - 1 - (1 if zero else 0)
    shift = off - 1 - spec['shift']                 # OEIS index n  <->  number of slices n - shift
    lo = Nclaim + 1 - shift
    hi = max(lo, d + 2 + max(0, -shift)) + m
    need = max(hi, len(data) + 1 - shift) + 1
    a = terms(a1, T, v, u, need)
    val = lambda n: 1 if (zero and n == 0) else a[n - shift]     # a_OEIS(n)
    data_ok = all(val(off + i) == x for i, x in enumerate(data))
    if not data_ok:
        bad = next(i for i, x in enumerate(data) if val(off + i) != x)
        return dict(A=A, verdict='data-mismatch', k=spec['k'], at=bad + off, got=str(val(off + bad))[:30], want=str(data[bad])[:30], m=m)
    fail = None
    first_n = max(Nclaim + 1, off + d)              # OEIS n at which all lags exist
    last_n = max(first_n, d + 2 + shift + off) + m
    for n in range(first_n, last_n + 1):
        if val(n) - sum(c * val(n - lag) for lag, c in co.items()) != 0: fail = n; break
    return dict(A=A, verdict='TRUE' if fail is None else 'FALSE', k=spec['k'], q=spec['q'], m=m, order=d, N=Nclaim,
                data_terms=len(data), checked_to=last_n, first_fail=fail, secs=round(time.time() - t0, 1))


if __name__ == '__main__':
    procs = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    ids = []
    for l in open(os.path.join(HERE, 'oeis_unproved_rec.jsonl')):
        r = json.loads(l)
        if r['author'] == 'R. H. Hardin' and (B1.match(r['name']) or B2.match(r['name'])): ids.append(r['A'])
    print('family B entries', len(ids), file=sys.stderr)
    out = open(os.path.join(HERE, 'hardin_results_b.jsonl'), 'w')
    with Pool(procs) as p:
        for res in p.imap_unordered(decide, ids, chunksize=4):
            out.write(json.dumps(res) + '\n'); out.flush()
