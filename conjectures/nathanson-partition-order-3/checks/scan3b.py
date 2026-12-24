"""h=3: prefix x period scan; prints minimal/dead for each eventually periodic partition."""
import itertools, sys
from multiprocessing import Pool
from nath import *
h = 3; L = 17; AMAX = 512; TAIL = 7

def canon(word):
    # relabel classes by first appearance
    mp = {}; out = []
    for c in word:
        if c not in mp: mp[c] = len(mp)
        out.append(mp[c])
    return tuple(out)

def job(args):
    prefix, period = args
    d = dead_list(prefix, period, h, L, AMAX, TAIL)
    return prefix, period, d

if __name__ == '__main__':
    pmax = int(sys.argv[1]); mmax = int(sys.argv[2])
    jobs = set()
    for p in range(0, pmax + 1):
        for prefix in itertools.product(range(h), repeat=p):
            for m in range(1, mmax + 1):
                for period in itertools.product(range(h), repeat=m):
                    if len(set(period)) < h: continue
                    if any(m % d == 0 and period == period[:d] * (m // d) for d in range(1, m)): continue
                    # prefix must not be absorbable: last prefix symbol != last period symbol
                    if p > 0 and prefix[-1] == period[-1]: continue
                    w = canon(prefix + period)
                    jobs.add((w[:p], w[p:]))
    jobs = sorted(jobs)
    with Pool(4) as pool:
        for prefix, period, d in pool.imap(job, jobs, chunksize=4):
            print(''.join(map(str, prefix)) + '(' + ''.join(map(str, period)) + ')', 'MIN' if not d else 'dead ' + ' '.join(map(str, d[:14])), flush=True)
