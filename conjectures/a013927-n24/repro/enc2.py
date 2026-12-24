# Parallel-step (forall-step, Foata-normal) SAT encoding of a tight A013927 solution.
# usage: enc.py n T out.cnf [prefix_moves_file]
import sys, itertools
n, T, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from core import start as _start, move as _move, wave_bounds as _wb
init = _start(n); premoves = []
if len(sys.argv) > 4 and sys.argv[4]:
    for w in sys.argv[4].split(','):
        k = w[0]; a, b = map(int, w[1:].split('-'))
        for i in _wb(k, a, b):
            init = _move(init, i, n); assert init is not None; premoves.append(i + 1)
cl = []; nv = [0]
def new():
    nv[0] += 1; return nv[0]
TRUE = new(); cl.append([TRUE])
L = {}; H = {}
for t in range(T + 1):
    for p in range(n):
        for v in range(2, n + 1):
            L[t, p, v] = new(); H[t, p, v] = new()
def ge(D, t, p, v):
    if v <= 1: return TRUE
    if v > n: return -TRUE
    return D[t, p, v]
M = {(t, i): new() for t in range(T) for i in range(n - 1)}
sp = lambda p: n - p; gp = lambda p: p + 1
S = {}; G = {}
for t in range(T + 1):
    for p in range(n):
        for D in (L, H):
            for v in range(2, n): cl.append([-D[t, p, v + 1], D[t, p, v]])
        for v in range(2, n + 1): cl.append([-L[t, p, v], H[t, p, v]])
        for v in range(1, n + 1):
            if v not in (sp(p), gp(p)): cl.append([-ge(L, t, p, v), ge(H, t, p, v + 1)])
        for X, val in ((S, sp(p)), (G, gp(p))):
            x = X[t, p] = new()
            cl += [[-x, ge(L, t, p, val)], [-x, -ge(H, t, p, val + 1)], [-ge(L, t, p, val), ge(H, t, p, val + 1), x]]
        if t:
            cl.append([-S[t, p], S[t - 1, p]]); cl.append([-G[t - 1, p], G[t, p]])
def fix(t, p, l, h):
    for v in range(2, n + 1):
        cl.append([L[t, p, v] if l >= v else -L[t, p, v]]); cl.append([H[t, p, v] if h >= v else -H[t, p, v]])
for p in range(n): fix(0, p, *init[p]); fix(T, p, gp(p), gp(p))
def eq(m, t, A, pa, B, pb):  # under m: A[t+1][pa] == B[t][pb]
    for v in range(2, n + 1):
        cl.append([-m, -B[t, pb, v], A[t + 1, pa, v]]); cl.append([-m, B[t, pb, v], -A[t + 1, pa, v]])
for t in range(T):
    for i in range(n - 1):
        m = M[t, i]; a, b = i, i + 1
        if i + 1 < n - 1: cl.append([-m, -M[t, i + 1]])
        for v in range(2, n + 1):
            cl.append([-m, -L[t, b, v], L[t, a, v]]); cl.append([-m, -H[t, b, v], H[t, a, v]])
        for v in range(1, n + 1): cl.append([-m, -ge(L, t, b, v), ge(H, t, a, v + 1)])
        eq(m, t, L, a, L, b); eq(m, t, H, a, L, a); eq(m, t, L, b, H, b); eq(m, t, H, b, H, a)
        if t:
            cl.append([-m] + [M[t - 1, j] for j in (i - 1, i, i + 1) if 0 <= j < n - 1])
    for p in range(n):
        ms = [M[t, j] for j in (p - 1, p) if 0 <= j < n - 1]
        for D in (L, H):
            for v in range(2, n + 1):
                cl.append(ms + [-D[t, p, v], D[t + 1, p, v]]); cl.append(ms + [D[t, p, v], -D[t + 1, p, v]])
with open(out, 'w') as f:
    f.write(f"p cnf {nv[0]} {len(cl)}\n")
    for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
open(out + '.pre', 'w').write(' '.join(map(str, premoves)))
with open(out + '.map', 'w') as f:
    for (t, i), v in M.items(): f.write(f"{v} {t} {i}\n")
print(f"n={n} T={T} vars={nv[0]} clauses={len(cl)}")
