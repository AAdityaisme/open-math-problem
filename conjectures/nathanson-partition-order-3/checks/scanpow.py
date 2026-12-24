"""For each eventually periodic 3-colouring: which powers of two 2^w (w<WMAX) are removable."""
import itertools, sys
from multiprocessing import Pool
from nath import *
h = 3; L = 19; WMAX = 12; TAIL = 8
def canon(word):
    mp = {}; out = []
    for c in word:
        if c not in mp: mp[c] = len(mp)
        out.append(mp[c])
    return tuple(out)
def job(args):
    prefix, period = args
    cls = class_fn(prefix, period); N = 1 << L
    f = build_f(cls, h, L); P = powers(f, h, N)
    dead = [w for w in range(WMAX) if Ea(P, h, 1 << w, N)[1 << (L - TAIL):].sum() == 0]
    return prefix, period, dead
if __name__ == '__main__':
    pmax = int(sys.argv[1]); mmax = int(sys.argv[2])
    jobs = set()
    for p in range(0, pmax + 1):
        for prefix in itertools.product(range(h), repeat=p):
            for m in range(1, mmax + 1):
                for period in itertools.product(range(h), repeat=m):
                    if len(set(period)) < h: continue
                    if any(m % d == 0 and period == period[:d] * (m // d) for d in range(1, m)): continue
                    if p > 0 and prefix[-1] == period[-1]: continue
                    w = canon(prefix + period)
                    jobs.add((w[:p], w[p:]))
    jobs = sorted(jobs)
    with Pool(4) as pool:
        for prefix, period, d in pool.imap(job, jobs, chunksize=4):
            print(''.join(map(str, prefix)) + '(' + ''.join(map(str, period)) + ')', ' '.join(map(str, d)), flush=True)
