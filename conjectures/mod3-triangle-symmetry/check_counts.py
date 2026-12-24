"""Brute-force counts for A361818, A361833, A371636 by word length w, against the published formulas."""
from itertools import product

def rows(a):
    t = [a]
    while len(t[-1]) > 1:
        r = t[-1]
        t.append(tuple((-u - v) % 3 for u, v in zip(r, r[1:])))
    return t

for w in range(1, 11):
    rot = fix = bal = 0
    for a in product(range(3), repeat=w):
        if a[0] == 0:
            continue
        t = rows(a)
        left = tuple(r[0] for r in t)
        right = tuple(r[-1] for r in t)
        fix += left == a
        is_rot = a == left[::-1] == right
        rot += is_rot
        bal += is_rot and a[0] == 1
    want = (2 * 3 ** ((w - 1) // 3), 2 * 3 ** ((w - 1) // 2), 3 ** ((w - 1) // 3))
    print(w, (rot, fix, bal), want)
    assert (rot, fix, bal) == want
