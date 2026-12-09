#!/usr/bin/env python3
"""Vector-level certificate for the large members (too many states for the m-term window of hardin_check*.py).

Let x_n be the state-count vector after n slices (x_{n+1} = M x_n) and a(n) = u.x_n.  For a claimed recurrence
a(n) = sum_i c_i a(n-i) put  y_n = x_n - sum_i c_i x_{n-i}.  Then y_{n+1} = M y_n, so
    RIGHT: if y_{n0} = 0 (as a vector) then the recurrence holds for every n >= n0.
    LEFT : with l_j = u M^j and r = l_d - sum_i c_i l_{d-i}:  if r M^j = 0 (as a row vector) then it holds for n >= d+2+j.
Either is a complete proof once the finitely many earlier instances are checked directly. It needs about d
matrix-vector products instead of m + d, but it is only sufficient: if neither vector vanishes the verdict is
'undetermined' (the recurrence may still be true; the components that survive are invisible to u or unreachable from v).

Usage: python3 hardin_big.py validate|big [procs]   ->  hardin_big_<mode>.jsonl"""
import sys, os, json, re, time
from math import comb
from multiprocessing import Pool
sys.argv, ARGV = [sys.argv[0]], sys.argv
import hardin_check as ha
import hardin_check_b as hb
hb.MAXS = 10 ** 9
HERE = ha.HERE
J = 40


def push(T, x):
    w = [0] * len(x)
    for i, xi in enumerate(x):
        if xi:
            for t in T[i]: w[t] += xi
    return w


def pull(T, l):
    return [sum(l[t] for t in Ti) for Ti in T]


def setup(A):
    name, data, off, F = ha.read_entry(A)
    spec = ha.parse_name(name); fam = 'A'
    if spec is None:
        spec = hb.parse_name(name); fam = 'B'
        if spec is None: return None
    co, N, fline = ha.parse_rec(F)
    poly = None
    if co is None:
        poly, N = hb.parse_poly(F)
        if poly is None: return None
        deg = max(poly)
        co = {i: (-1) ** (i + 1) * comb(deg + 1, i) for i in range(1, deg + 2)}
    b = (ha.build if fam == 'A' else hb.build)(spec)
    if b is None or b == 'too-big': return None
    a1, T, v, u = b
    sshift = spec.get('shift', 0)
    zero = (off == 0 and sshift == 0)
    if zero: off = 1; data = data[1:]
    shift = off - 1 - sshift                     # OEIS n  <->  slices n - shift
    d = max(co)
    Nclaim = N if N is not None else (off if poly is not None else d + off - 1 - (1 if zero else 0))
    if poly is not None and N is None: Nclaim = off - 1
    return dict(fam=fam, spec=spec, a1=a1, T=T, v=v, u=u, co=co, d=d, N=Nclaim, shift=shift, zero=zero, data=data, off=off, poly=poly)


def decide(A):
    t0 = time.time()
    try:
        s = setup(A)
    except Exception as e:
        return dict(A=A, verdict='error', err=str(e)[:100])
    if s is None: return dict(A=A, verdict='unparsed')
    T, u, co, d, shift = s['T'], s['u'], s['co'], s['d'], s['shift']
    m = len(T)
    # slices index: a_s(1) = a1, a_s(n) = u.x_n for n >= 2 (x_2 = v).  OEIS a(n) = a_s(n - shift), a(0) = 1 if zero.
    first_claim = s['N'] + 1 - shift                         # first slice index where the recurrence is claimed
    if s['poly'] is not None: first_claim = max(first_claim, 1) + d   # polynomial: recurrence needs d earlier values
    n0 = max(first_claim, d + 2)                             # first n with all of x_{n-d..n} defined
    need = max(n0 + J, len(s['data']) + (0 if not s['zero'] else 0)) + 1
    uset = u
    a = {1: s['a1']}
    if s['zero']: a[0] = 1
    x = s['v']; n = 2
    coef = lambda j, base: 1 if j == base else -co.get(base - j, 0)
    y = [0] * m; method = None; holds_from = None
    stop_at = max(n0, len(s['data']) + s['off'] - shift)
    while True:
        a[n] = sum(x[i] for i in uset)
        if n0 - d <= n <= n0:
            c = coef(n, n0)
            if c:
                for i, xi in enumerate(x):
                    if xi: y[i] += c * xi
        if n >= stop_at: break
        x = push(T, x); n += 1
    data_ok = all(a[s['off'] + i - shift] == val for i, val in enumerate(s['data']))
    if not data_ok: return dict(A=A, verdict='data-mismatch', m=m, fam=s['fam'])
    for j in range(J + 1):
        if not any(y): method = 'right'; holds_from = n0 + j; break
        y = push(T, y)
    if method is None:
        l = [0] * m
        for i in uset: l[i] = 1
        r = [0] * m
        for j in range(d + 1):
            c = coef(j, d)
            if c:
                for i, li in enumerate(l):
                    if li: r[i] += c * li
            if j < d: l = pull(T, l)
        for j in range(J + 1):
            if not any(r): method = 'left'; holds_from = d + 2 + j; break
            r = pull(T, r)
    if method is None:
        return dict(A=A, verdict='undetermined', m=m, order=d, fam=s['fam'], k=s['spec']['k'], secs=round(time.time() - t0, 1))
    # finitely many earlier instances, checked directly (extend a(.) if needed)
    while n < holds_from:
        x = push(T, x); n += 1; a[n] = sum(x[i] for i in uset)
    lo_inst = max(first_claim, min(a) + d)
    bad = [k for k in range(lo_inst, holds_from) if a[k] - sum(c * a[k - i] for i, c in co.items()) != 0]
    if s['poly'] is not None:
        p = s['poly']; base = s['N'] + 1 - shift
        bad += [k for k in range(max(base, 1), max(base, 1) + d + 1)
                if sum(c * (k + shift) ** e for e, c in p.items()) != a.get(k, None)]
    return dict(A=A, verdict='TRUE' if not bad else 'FALSE', method=method, m=m, order=d, fam=s['fam'], k=s['spec']['k'],
                first_fail=(bad[0] + shift) if bad else None, data_terms=len(s['data']), secs=round(time.time() - t0, 1))


if __name__ == '__main__':
    mode = ARGV[1] if len(ARGV) > 1 else 'validate'; procs = int(ARGV[2]) if len(ARGV) > 2 else 4
    prev = [json.loads(l) for f in ('hardin_results.jsonl', 'hardin_results_b.jsonl') for l in open(os.path.join(HERE, f))]
    if mode == 'validate': ids = [r['A'] for r in prev if r['verdict'] in ('TRUE', 'FALSE')]
    else: ids = [r['A'] for r in prev if r['verdict'].startswith('skipped')]
    print(mode, len(ids), file=sys.stderr)
    out = open(os.path.join(HERE, 'hardin_big_%s.jsonl' % mode), 'w')
    with Pool(procs) as p:
        for res in p.imap_unordered(decide, ids, chunksize=1 if mode == 'big' else 8):
            out.write(json.dumps(res) + '\n'); out.flush()
