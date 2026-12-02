import sys, time
from stage import solve, check
def info(L, N0, beta):
    S = [{0}]
    for j in range(3): S.append(S[-1] | {s + a for s in S[-1] for a in L})
    T = N0
    while T + 1 in S[3]: T += 1
    miss, out = check(N0, T, L, [a for a in L if a >= beta])
    U = [a for a in L if a >= beta and not out[a]]
    return T, U, miss
L = [int(v) for v in sys.argv[1].split()]; N0 = int(sys.argv[2]); beta = int(sys.argv[3])
T, U, miss = info(L, N0, beta)
print('L', L, 'coverage limit', T, 'missed below', miss, 'unwitnessed', U, flush=True)
for Y, X in [tuple(int(v) for v in g.split(',')) for g in sys.argv[4:]]:
    t = time.time(); res, ncl = solve(N0, T + 1, Y, X, L, U, 1)
    if not res: print('  Y', Y, 'X', X, 'UNSAT', round(time.time() - t), 's', flush=True)
    for New, wit in res:
        T2, U2, miss2 = info(L + New, N0, beta)
        print('  Y', Y, 'X', X, 'SAT New', New, 'wit', wit, '| new coverage limit', T2, 'unwitnessed now', U2, round(time.time() - t), 's', flush=True)
