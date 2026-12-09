#!/usr/bin/env python3
"""Decision procedure for one family of R. H. Hardin's "Empirical: a(n) = linear recurrence" lines.

Family A: "Number of nXk 0..1 arrays with every element (equal|unequal) to <set> <directions> adjacent
elements[, with upper left element zero]."  (1,123 OEIS entries, none listed on Left to Solve.)

For each entry:
  1. build the exact transfer automaton from the NAME alone (state = two consecutive slices);
  2. check that it reproduces every DATA term of the entry (validates the reading of the name);
  3. decide the empirical recurrence: with m = number of trim states, the residual
     r(n) = a(n) - sum c_i a(n-i) has a linear representation of dimension m, so by
     LinRep.eq_zero_of_short (Conj/FiniteCheck.lean) r vanishes for all n > N iff it vanishes for
     m consecutive n in the linear regime. All arithmetic is exact (Python integers).

Usage: python3 hardin_check.py [maxk=5] [procs=4]   ->  hardin_results.jsonl
"""
import re, json, sys, os, time
from multiprocessing import Pool

SEQ = '~/code/conjectures-scratch/oeisdata/seq'
HERE = os.path.dirname(os.path.abspath(__file__))
NAME = re.compile(r'^Number of (\w+) ?X ?(\w+) 0\.\.1 arrays with every element (equal|unequal) to (.+?) '
                  r'((?:king-move)|(?:(?:horizontally|vertically|diagonally|antidiagonally)(?:, | or )?)+) '
                  r'adjacent elements(, with upper left element zero)?\.?$')
TERM = re.compile(r'([+-]?)\s*(\d*)\s*\*?\s*a\(n\s*-\s*(\d+)\)')


def read_entry(A):
    name = ''; data = []; off = 1; F = []
    for line in open(os.path.join(SEQ, A[:4], A + '.seq'), encoding='utf-8', errors='replace'):
        t = line[1:2]; body = line[11:].rstrip('\n')
        if t in 'STU': data.append(body)
        elif t == 'N': name = body
        elif t == 'O': off = int(body.split(',')[0])
        elif t == 'F': F.append(body)
    return name, [int(x) for x in ''.join(data).split(',') if x.strip()], off, F


def parse_name(name):
    m = NAME.match(name)
    if not m: return None
    R, C, eq, lst, dirs, ul = m.groups()
    if (R == 'n') == (C == 'n'): return None
    S = set(int(x) for x in re.findall(r'\d+', lst))
    if not S or re.search(r'[a-zA-Z]', lst.replace('or', '').replace('exactly', '')): return None
    long_rows = (R == 'n')
    k = int(C if long_rows else R)
    if dirs == 'king-move': H = V = D = AD = True
    else:
        H = bool(re.search(r'\bhorizontally\b', dirs)); V = bool(re.search(r'\bvertically\b', dirs))
        D = bool(re.search(r'\bdiagonally\b', dirs)); AD = bool(re.search(r'\bantidiagonally\b', dirs))
    offs = []          # (d_long, d_short)
    if not long_rows: H, V = V, H     # long axis = columns: horizontal neighbours lie along the long axis
    if H: offs += [(0, 1), (0, -1)]
    if V: offs += [(1, 0), (-1, 0)]
    if D: offs += [(1, 1), (-1, -1)]
    if AD: offs += [(1, -1), (-1, 1)]
    return dict(k=k, equal=(eq == 'equal'), S=S, offs=offs, ul=bool(ul))


def parse_rec(F):
    """first 'Empirical: a(n) = ...' line -> (coeffs {lag: c}, N) meaning: holds for n > N (None = no bound given)."""
    for f in F:
        m = re.search(r'Empirical:?\s*a\(n\)\s*=\s*(.*)$', f)
        if not m: continue
        rhs = m.group(1)
        rhs = re.split(r'\.\s*-?\s*_|\s-\s_|\.\s+(?:Corrected|Recurrence|Conjectur|Empirical|Also|\[)', rhs)[0]   # strip signature / notes
        N = None
        mN = re.search(r'for\s+n\s*(>=|>)\s*(\d+)', rhs)
        if mN:
            N = int(mN.group(2)) - (1 if mN.group(1) == '>=' else 0)
            rhs = rhs[:mN.start()] + rhs[mN.end():]
        co = {}
        for s, c, lag in TERM.findall(rhs):
            co[int(lag)] = co.get(int(lag), 0) + (-1 if s == '-' else 1) * (int(c) if c else 1)
        rest = TERM.sub('', rhs).strip(' .;,')
        if not co or rest: return None, None, f
        return co, N, f
    return None, None, None


def build(spec):
    k = spec['k']; S = spec['S']; offs = spec['offs']; equal = spec['equal']
    n_sl = 1 << k
    bits = [[(s >> j) & 1 for j in range(k)] for s in range(n_sl)]
    def ok(p, c, nx):
        cb = bits[c]
        for j in range(k):
            cnt = 0; x = cb[j]
            for dl, ds in offs:
                jj = j + ds
                if jj < 0 or jj >= k: continue
                sl = c if dl == 0 else (p if dl < 0 else nx)
                if sl is None: continue
                if (bits[sl][jj] == x) == equal: cnt += 1
            if cnt not in S: return False
        return True
    first = [s for s in range(n_sl) if not (spec['ul'] and (s & 1))]
    a1 = sum(1 for c in first if ok(None, c, None))
    start = {}
    for s1 in first:
        for s2 in range(n_sl):
            if ok(None, s1, s2): start[(s1, s2)] = 1
    succ = {}
    def nexts(st):
        if st not in succ:
            p, c = st
            succ[st] = [(c, nx) for nx in range(n_sl) if ok(p, c, nx)]
        return succ[st]
    # reachable
    reach = set(start); stack = list(start)
    while stack:
        st = stack.pop()
        for t in nexts(st):
            if t not in reach: reach.add(t); stack.append(t)
    end = {st for st in reach if ok(st[0], st[1], None)}
    # co-reachable (within reach)
    pred = {}
    for st in reach:
        for t in succ[st]: pred.setdefault(t, []).append(st)
    co = set(end); stack = list(end)
    while stack:
        t = stack.pop()
        for st in pred.get(t, []):
            if st not in co: co.add(st); stack.append(st)
    trim = reach & co
    idx = {st: i for i, st in enumerate(sorted(trim))}
    T = [[idx[t] for t in succ[st] if t in idx] for st in sorted(trim)]
    v = [0] * len(idx)
    for st in start:
        if st in idx: v[idx[st]] = 1
    u = [i for st, i in idx.items() if st in end]
    return a1, T, v, u


def terms(a1, T, v, u, upto):
    """a(1..upto) exactly."""
    a = [None, a1]
    m = len(T)
    for n in range(2, upto + 1):
        a.append(sum(v[i] for i in u))
        if n < upto:
            w = [0] * m
            for i, x in enumerate(v):
                if x:
                    for t in T[i]: w[t] += x
            v = w
    return a


def decide(A):
    t0 = time.time()
    name, data, off, F = read_entry(A)
    spec = parse_name(name)
    if spec is None: return dict(A=A, verdict='unparsed-name')
    if spec['k'] > MAXK: return dict(A=A, verdict='skipped-k', k=spec['k'])
    co, N, fline = parse_rec(F)
    if co is None: return dict(A=A, verdict='unparsed-recurrence', k=spec['k'], line=(fline or '')[:200])
    a1, T, v, u = build(spec)
    m = len(T); d = max(co)
    Nclaim = N if N is not None else d + off - 1       # recurrence claimed for n > Nclaim (n as in the OEIS)
    shift = off - 1                                    # OEIS index n  <->  our length n - shift
    lo = Nclaim + 1 - shift                            # first length at which the claim applies
    hi = max(lo, d + 2) + m                            # m consecutive lengths in the linear regime
    need = max(hi, len(data) + 1)
    a = terms(a1, T, v, u, need)
    data_ok = all(a[i + 1] == x for i, x in enumerate(data))
    if not data_ok:
        bad = next(i for i, x in enumerate(data) if a[i + 1] != x)
        return dict(A=A, verdict='data-mismatch', k=spec['k'], at=bad + off, got=str(a[bad + 1])[:40], want=str(data[bad])[:40], m=m)
    fail = None
    for n in range(max(lo, d + 1), hi + 1):
        if a[n] - sum(c * a[n - lag] for lag, c in co.items()) != 0:
            fail = n + shift; break
    # smallest N for which the recurrence does hold (if it fails only at the start)
    holds_from = None
    if fail is not None:
        last_bad = None
        for n in range(d + 1, hi + m + 1 if hi + m + 1 <= need else need + 1):
            if a[n] - sum(c * a[n - lag] for lag, c in co.items()) != 0: last_bad = n
        holds_from = (last_bad + shift) if last_bad is not None else None
    return dict(A=A, verdict='TRUE' if fail is None else 'FALSE', k=spec['k'], m=m, order=d, N=Nclaim,
                data_terms=len(data), checked_to=hi + shift, first_fail=fail, last_fail_seen=holds_from,
                secs=round(time.time() - t0, 1))


MAXK = int(sys.argv[1]) if len(sys.argv) > 1 else 5
if __name__ == '__main__':
    procs = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    ids = []
    for l in open(os.path.join(HERE, 'oeis_unproved_rec.jsonl')):
        r = json.loads(l)
        if r['author'] == 'R. H. Hardin' and NAME.match(r['name']): ids.append(r['A'])
    print('family A entries', len(ids), file=sys.stderr)
    out = open(os.path.join(HERE, 'hardin_results.jsonl'), 'w')
    with Pool(procs) as p:
        for i, res in enumerate(p.imap_unordered(decide, ids, chunksize=4)):
            out.write(json.dumps(res) + '\n'); out.flush()
