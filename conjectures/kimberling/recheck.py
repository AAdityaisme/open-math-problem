"""Independent recheck of the numbers in all-21-gap-conjectures.md.

Rebuilds Kimberling's 11 greedy avoidance sets (OEIS guide A325417) from the
OEIS wording, then checks: the 21 gap conjectures, the five valuation lemmas,
the corruption test, and the one-flip ghost of A077477.
Run: python3 recheck.py > recheck.out   (about 3 minutes, no packages)
"""
import random

N = 2_000_000
NC, SEEDS, SEEDLEN = 300_000, 20, 40

# name: (f, g, entry and set for gaps of S, entry and set for gaps of the complement)
SYS = {
    "A325417": (lambda y: 2*y,     lambda y: 3*y + 1,  ("A325444", {1,2,3,4}),       ("A325445", {1,2,3,4,6})),
    "A325419": (lambda y: 3*y,     lambda y: 2*y + 1,  ("A325494", {1,2,3}),         ("A325495", {1,2,3,4})),
    "A077477": (lambda y: 2*y + 1, lambda y: 3*y + 1,  ("A325496", {1,2,3,4}),       ("A325497", {1,2,3,4,6})),
    "A325425": (lambda y: 2*y,     lambda y: 3*y // 2, ("A325518", {1,2,3,4,5,6}),   ("A325519", {1,2,3,4,5,6,7})),
    "A325427": (lambda y: 2*y + 1, lambda y: 3*y // 2, ("A325520", {1,2,3,4,5,6}),   None),
    "A325429": (lambda y: 3*y,     lambda y: 3*y // 2, ("A325522", {1,2,3}),         ("A325523", {1,2,3,5})),
    "A325462": (lambda y: 2*y,     lambda y: 3*y - 1,  ("A325526", {1,2,3,4}),       ("A325527", {1,2,3,4,6})),
    "A325464": (lambda y: 2*y,     lambda y: 3*y - 2,  ("A325528", {1,2,3,4}),       ("A325529", {1,2,3,4,5})),
    "A325440": (lambda y: 2*y - 1, lambda y: 3*y - 1,  ("A325530", {1,2,3,4}),       ("A325531", {1,2,3,4,6})),
    "A325442": (lambda y: 2*y - 1, lambda y: 3*y,      ("A325532", {1,2,3}),         ("A325533", {1,2,3,4})),
    "A325539": (lambda y: 2*y + 1, lambda y: 3*y + 2,  ("A325541", {1,2,3,4}),       ("A325542", {1,2,3,4,5,6,7})),
}


def build(f, g, n, seed=None, force=None):
    """mem[x] for 1 <= x <= n. seed: labels for 1..len(seed). force: {x: label}."""
    mem = bytearray(n + 1)
    excl = bytearray(n + 1)
    for x in range(1, n + 1):
        if seed is not None and x <= len(seed):
            m = seed[x - 1]
        elif force and x in force:
            m = force[x]
        else:
            m = not excl[x]
        if m:
            mem[x] = 1
            for t in (f(x), g(x)):
                if x < t <= n:
                    excl[t] = 1
    return mem


def gaps(mem, want, lo=0):
    """(gap, start) for consecutive x with mem[x] == want, start > lo."""
    prev = None
    for x in range(1, len(mem)):
        if mem[x] == want:
            if prev is not None and prev > lo:
                yield x - prev, prev
            prev = x


def v(p, n):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


print(f"== 1. The 21 conjectures, every term up to {N:,}")
sets = {}
for name, (f, g, s_stmt, c_stmt) in SYS.items():
    mem = sets[name] = build(f, g, N)
    for want, stmt in ((1, s_stmt), (0, c_stmt)):
        if stmt is None:
            continue
        entry, T = stmt
        seen = {}
        for d, _ in gaps(mem, want):
            seen[d] = seen.get(d, 0) + 1
        ok = set(seen) <= T
        print(f"{entry:16} of {name} {'S' if want else 'C'}  holds={ok}  exact={set(seen) == T}  counts={dict(sorted(seen.items()))}")
        assert ok

print("\n== 2. Free residue classes mod 6 (no preimage, so always a member)")
for name, (f, g, _, _) in SYS.items():
    has_pre = set()
    for y in range(1, 400):
        for t in (f(y), g(y)):
            if t > y:
                has_pre.add(t)
    free = [r for r in range(6) if all(x not in has_pre for x in range(r if r else 6, 600, 6))]
    print(f"{name}: free residues mod 6 = {free}")

print(f"\n== 3. Valuation lemmas, every n up to {N:,}")
LEMMAS = [
    ("A325445", "A325417", 0, 2, 0),
    ("A325497", "A077477", 5, 2, -1),
    ("A325527", "A325462", 0, 2, 0),
    ("A325529", "A325464", 0, 2, 0),
    ("A325529", "A325464", 1, 3, 1),
    ("A325531", "A325440", 1, 2, 1),
]
for entry, name, r, p, fix in LEMMAS:
    mem = sets[name]
    bad = [n for n in range(7, N + 1) if n % 6 == r and mem[n] != (v(p, n - fix) % 2 == 0)]
    print(f"{entry}: n = {r} mod 6 is in {name} iff v{p}(n - ({fix})) is even: exceptions = {len(bad)}")
    assert not bad

print(f"\n== 4. Corruption test: first {SEEDLEN} labels random, true rule after; "
      f"runs of {SEEDS} with a violation in ({NC // 2:,}, {NC:,}]")
random.seed(881)
seeds = [[random.getrandbits(1) for _ in range(SEEDLEN)] for _ in range(SEEDS)]
for name, (f, g, s_stmt, c_stmt) in SYS.items():
    hit = {1: 0, 0: 0}
    for seed in seeds:
        mem = build(f, g, NC, seed=seed)
        for want, stmt in ((1, s_stmt), (0, c_stmt)):
            if stmt and any(d not in stmt[1] for d, _ in gaps(mem, want, lo=NC // 2)):
                hit[want] += 1
    for want, stmt in ((1, s_stmt), (0, c_stmt)):
        if stmt:
            print(f"{stmt[0]:16} {hit[want]:2} of {SEEDS}")

print("\n== 5. One-flip ghost: A077477's rule with 8 declared a non-member")
f, g = SYS["A077477"][0], SYS["A077477"][1]
assert sets["A077477"][8] == 1
ghost = build(f, g, N, force={8: 0})
bad = [(s, d) for d, s in gaps(ghost, 0) if d not in {1, 2, 3, 4, 6}]
print("complement gaps outside {1,2,3,4,6}: (start, gap) =", bad)
print("27 * 4^j - 7 for j = 2..8:", [27 * 4**j - 7 for j in range(2, 9) if 27 * 4**j - 7 <= N])
