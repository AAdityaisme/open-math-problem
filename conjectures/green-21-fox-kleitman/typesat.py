"""Search for r-colourings of the positive integers avoiding a*x + b*y = c*z (a, b, c > 0)
where the colour of n depends only on its type: for each listed prime p with params (m, k),
(v_p(n) mod m, (n / p^v_p(n)) mod p^k).

Realised type triples are collected from sampled solutions (a subset of the true set, so UNSAT means
no colouring of this form exists; SAT colourings are then checked by brute force on all solutions
with x, y <= --check, and on random large solutions).

usage: typesat.py a b c r p:m:k [p:m:k ...] [L:s:m]  (L:s:m = floor(log_s n) mod m) [--samples N] [--check X] [--seed S]
"""
import random
import sys
from math import gcd, log


def val(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v, n


def typ(n, spec):
    out = []
    for p, m, k in spec:
        if isinstance(p, float):
            out.append(int(log(n) / log(p) + 1e-12) % m)
            continue
        v, u = val(n, p)
        out.append((v % m, u % p**k))
    return tuple(out)


def rand_num(rng, primes, top):
    n = rng.randint(1, top)
    for p in primes:
        e = min(int(rng.expovariate(0.35)), 14)
        n *= p**e
    return n


def solutions(a, b, c, rng, primes, samples):
    for _ in range(samples):
        x = rand_num(rng, primes, rng.choice([7, 50, 400, 5000]))
        y = rand_num(rng, primes, rng.choice([7, 50, 400, 5000]))
        s = a * x + b * y
        if s % c == 0:
            yield x, y, s // c
        else:
            g = c // gcd(s, c)
            yield x * g, y * g, s * g // c


def main():
    a, b, c, r = map(int, sys.argv[1:5])
    spec = [(float(t[2:].split(":")[0]), int(t.split(":")[2]), 0) if t.startswith("L:") else tuple(map(int, t.split(":")))
            for t in sys.argv[5:] if ":" in t and not t.startswith("-")]
    opt = lambda k, d: int(sys.argv[sys.argv.index(k) + 1]) if k in sys.argv else d
    samples, check, seed = opt("--samples", 400000), opt("--check", 3000), opt("--seed", 1)
    rng = random.Random(seed)
    primes = [p for p, _, _ in spec if isinstance(p, int)] or [2]
    R = set()
    for x, y, z in solutions(a, b, c, rng, primes, samples):
        R.add((typ(x, spec), typ(y, spec), typ(z, spec)))
    types = sorted({t for tr in R for t in tr})
    mono = [tr for tr in R if tr[0] == tr[1] == tr[2]]
    print(f"types={len(types)} realised triples={len(R)} self-triples={len(mono)}", flush=True)
    if mono:
        print("UNSAT (a type forms a monochromatic solution by itself)")
        return
    idx = {t: i for i, t in enumerate(types)}
    var = lambda t, col: idx[t] * r + col + 1
    cl = [[var(t, col) for col in range(r)] for t in types]
    for tr in R:
        s = set(tr)
        for col in range(r):
            cl.append([-var(t, col) for t in s])
    cl.append([var(types[0], 0)])
    from pysat.solvers import Solver
    with Solver(name="cadical195", bootstrap_with=cl) as s:
        if not s.solve():
            print("UNSAT (no colouring of this form, given the sampled triples)")
            return
        model = set(l for l in s.get_model() if l > 0)
    F = {t: next(col for col in range(r) if var(t, col) in model) for t in types}
    print("SAT; checking by brute force", flush=True)
    bad = 0
    col = lambda n: F.get(typ(n, spec))
    for x in range(1, check + 1):
        for y in range(1, check + 1):
            sm = a * x + b * y
            if sm % c:
                continue
            z = sm // c
            cs = (col(x), col(y), col(z))
            if None in cs:
                print("unseen type at", x, y, z)
                bad += 1
            elif cs[0] == cs[1] == cs[2]:
                bad += 1
                if bad < 5:
                    print("mono", x, y, z, typ(x, spec), typ(y, spec), typ(z, spec))
    rng2 = random.Random(seed + 7)
    for x, y, z in solutions(a, b, c, rng2, primes, samples):
        cs = (col(x), col(y), col(z))
        if None in cs or cs[0] == cs[1] == cs[2]:
            bad += 1
    print("violations:", bad)
    if not bad:
        for t in types:
            print(t, F[t])


if __name__ == "__main__":
    main()
