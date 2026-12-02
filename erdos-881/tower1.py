# One element per stage: at each stage only the smallest unwitnessed element b >= beta must get a witness
# n <= X (n not a sum of <= 4 elements of the current set minus b).  New elements go in [T+1, Y]; (Y, X] stays empty.
# DFS with backtracking over stage solutions and geometries.
import sys, time
from stage import solve
def sums(L, r, cap):
    cur = 1; out = [1]; mask = (1 << (cap + 1)) - 1
    for j in range(r):
        nxt = cur
        for a in L: nxt |= cur << a
        cur = nxt & mask; out.append(cur)
    return out
def info(L, N0, beta):
    cap = 4 * max(L) + 5
    S3 = sums(L, 3, cap)[3]; T = N0 - 1
    while (S3 >> (T + 1)) & 1: T += 1
    pend = []
    for a in L:
        if a < beta: continue
        S4 = sums([v for v in L if v != a], 4, T)[4]
        if all((S4 >> n) & 1 for n in range(a + 1, T + 1)): pend.append(a)
    return T, pend
def dfs(L, N0, beta, depth, maxdepth, t0, budget, branch, log):
    T, pend = info(L, N0, beta)
    print('  ' * depth + f'd{depth} |L|={len(L)} max={max(L)} T={T} pending={len(pend)} next={pend[:3]}', flush=True)
    if depth > log[0]: log[0] = depth; log[1] = list(L)
    if not pend or depth == maxdepth: print('DONE', L, flush=True); return True
    b = pend[0]
    for extra in (0, 1, 2, 4, 8, 16, 32):
        for width in (b // 2 + 2, b + 2, 2 * b + 2, 3 * b + 2):
            if time.time() - t0 > budget: return False
            Y = T + width; X = Y + b + extra
            if X > 700: continue
            res, ncl = solve(N0, T + 1, Y, X, L, [b], branch)
            for New, wit in res:
                if not New: continue
                print('  ' * depth + f'  b={b} Y={Y} X={X} New={New} wit={wit[b]}', flush=True)
                if dfs(sorted(L + New), N0, beta, depth + 1, maxdepth, t0, budget, branch, log): return True
    return False
if __name__ == '__main__':
    L = [int(v) for v in sys.argv[1].split()]; N0 = int(sys.argv[2]); beta = int(sys.argv[3])
    maxdepth = int(sys.argv[4]); budget = float(sys.argv[5]); branch = int(sys.argv[6])
    log = [0, L]
    r = dfs(L, N0, beta, 0, maxdepth, time.time(), budget, branch, log)
    print('result', r, 'deepest', log[0], 'L', log[1], flush=True)
