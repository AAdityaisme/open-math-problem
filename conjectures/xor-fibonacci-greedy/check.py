"""Greedy XOR walks A340447 (Fibonacci), A340406 (primes), A340446 (cubes): compare with the OEIS b-files and test the block theorem.
Usage: python3 -I check.py <folder with b340447.txt, b340406.txt, b340446.txt downloaded from oeis.org>"""
import sys
from pathlib import Path
L = 1 << 21
fib = [1, 2]
while fib[-1] < L: fib.append(fib[-1] + fib[-2])
sieve = bytearray([1]) * L
sieve[0] = sieve[1] = 0
for i in range(2, 1450):
    if sieve[i]: sieve[i*i::i] = bytes(len(range(i*i, L, i)))
STEPS = {'A340447': fib, 'A340406': [i for i in range(L) if sieve[i]], 'A340446': [k**3 for k in range(1, 129)]}

def greedy(S, n):
    a, used = [0], {0}
    while len(a) < n:
        w = next(a[-1] ^ s for s in S if a[-1] ^ s not in used)
        a.append(w); used.add(w)
    return a

def basis(S):
    """Greedy basis: each b_i is the least step outside the span of the smaller steps."""
    lead, out = {}, []
    for s in S:
        x = s
        while x and x.bit_length() in lead: x ^= lead[x.bit_length()]
        if x: lead[x.bit_length()] = x; out.append(s)
    return out

for name, S in STEPS.items():
    a = greedy(S, 1 << 16)
    raw = (Path(sys.argv[1]) / f'b{name[1:]}.txt').read_text()
    b = [int(l.split()[1]) for l in raw.splitlines() if l.strip() and l[0] != '#']
    assert a[:len(b)] == b, name
    bas = basis(S)
    ruler = all(a[n] ^ a[n+1] == bas[((n+1) & -(n+1)).bit_length()-1] for n in range(len(a)-1))
    span, blocks = {0}, []
    for k in range(17):
        blocks.append(set(a[:1 << k]) == span)
        if k < 16: span |= {x ^ bas[k] for x in span}
    seen = set(a)
    missing = next(i for i in range(len(a)+1) if i not in seen)
    print(name, 'b-file terms matched', len(b), '| ruler step', ruler, '| first 2^k terms = span', all(blocks), '| first missing', missing, '| basis', bas[:14])
