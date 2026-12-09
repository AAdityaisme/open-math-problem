"""Evaluate a Walnut msd_fib automaton file (DFA or DFAO) on integer tuples."""
import sys, re
from math import floor, sqrt

def zeck(n, width):
    fibs = [1, 2]
    while len(fibs) < width: fibs.append(fibs[-1] + fibs[-2])
    out = []
    for f in fibs[:width][::-1]:
        if f <= n: out.append(1); n -= f
        else: out.append(0)
    assert n == 0
    return out

def load(path):
    lines = [l.strip() for l in open(path) if l.strip() and not l.startswith('/*')]
    header = lines[0].split()
    assert all(h.startswith('msd_fib') for h in header), header
    states, cur = {}, None
    for l in lines[1:]:
        m = re.fullmatch(r'(\d+) (-?\d+)', l)
        if m:
            cur = int(m.group(1)); states[cur] = {'out': int(m.group(2)), 'tr': {}}
            continue
        lhs, rhs = l.split('->')
        states[cur]['tr'][tuple(int(x) for x in lhs.split())] = int(rhs.split()[0])
    return len(header), states

def run(aut, args):
    k, states = aut
    w = 1
    while any(x >= fib_at(w) for x in args): w += 1
    w += 1
    digits = [zeck(x, w) for x in args]
    q = 0
    for i in range(w):
        sym = tuple(d[i] for d in digits)
        if sym not in states[q]['tr']: return 0
        q = states[q]['tr'][sym]
    return states[q]['out']

def fib_at(w):
    a, b = 1, 2
    for _ in range(w): a, b = b, a + b
    return a
