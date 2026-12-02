# Sweep: many second levels over a fixed first level, then test each for a third level.
import sys, time, multiprocessing as mp
from stage import solve, check
N0, beta = 6, 6
def info(L):
    S = [{0}]
    for j in range(3): S.append(S[-1] | {s + a for s in S[-1] for a in L})
    T = N0
    while T + 1 in S[3]: T += 1
    miss, out = check(N0, T, L, [a for a in L if a >= beta])
    return T, [a for a in L if a >= beta and not out[a]]
def third(args):
    L2, Y, X = args
    T, U = info(L2)
    t = time.time()
    res, ncl = solve(N0, T + 1, Y, X, L2, U, 1)
    return (L2, T, U, Y, X, res[0] if res else None, round(time.time() - t))
if __name__ == '__main__':
    L1 = [int(v) for v in sys.argv[1].split()]; Y2, X2, want = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    T1, U1 = info(L1)
    res, _ = solve(N0, T1 + 1, Y2, X2, L1, U1, want)
    print('first level', L1, 'T', T1, 'U', U1, 'second levels found', len(res), flush=True)
    jobs = []
    for New, wit in res:
        L2 = L1 + New; T2, U2 = info(L2); mu = max(U2)
        for f in (2.0, 2.6):
            Y3 = int(f * T2); jobs.append((L2, Y3, Y3 + mu + 2))
    with mp.Pool(6) as pool:
        for L2, T, U, Y, X, r, dt in pool.imap_unordered(third, jobs):
            print('L2 new part', L2[len(L1):], 'T2', T, 'Y3', Y, 'X3', X, 'SAT ' + str(r) if r else 'UNSAT', dt, 's', flush=True)
