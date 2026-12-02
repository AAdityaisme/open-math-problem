# For a base L and each b: can b alone be given a witness by one stage?  Tries several geometries.
import sys, time
from stage import solve
from tower1 import info
L = [int(v) for v in sys.argv[1].split()]; N0 = int(sys.argv[2]); bs = [int(v) for v in sys.argv[3].split()]
T, pend = info(L, N0, 0)
print('L', L, 'T', T, 'pending', pend, flush=True)
for b in bs:
    found = None; t = time.time(); tried = 0
    for width in range(2, int(sys.argv[4]) + 1, int(sys.argv[5])):
        for extra in (0, 3, 9, 20):
            Y = T + width; X = Y + b + extra; tried += 1
            res, ncl = solve(N0, T + 1, Y, X, L, [b], 1)
            if res: found = (Y, X, res[0]); break
        if found: break
    print('b', b, 'found' if found else 'none', found, 'tried', tried, round(time.time() - t), 's', flush=True)
