"""Usage: check.py b377980.txt b184616.txt   Greedy vs block rule vs OEIS b-files, n <= 2^14."""
import sys
read = lambda f: [int(l.split()[1]) for l in open(f) if l.strip() and l[0] != "#"]
b, bneg = map(read, sys.argv[1:3])
def neg(n): return 0 if n == 0 else 2*neg((n+1)//2)+1 if n % 4 == 3 else 2*neg(n//2)
J = lambda k: (2**k - (-1)**k)//3
N = 2**14
B = [neg(n) for n in range(4*N)]
used, low, g = bytearray(4*N), 0, []
for n in range(N+1):
    while used[low]: low += 1
    m = low
    while used[m] or B[n] & B[m]: m += 1
    used[m] = 1; g.append(m)
r = []
while len(r) <= N:
    s = len(r)
    if B[s] == 0: r.append(s)
    else:
        L = J(B[s].bit_length()); r += range(s+L, s+2*L); r += range(s, s+L)
assert B[:len(bneg)] == bneg, "neg"
assert g[:len(b)] == b, "b-file"
assert r[:N+1] == g, "block rule"
assert all(abs(v-n) in {J(k) for k in range(40)} for n, v in enumerate(g)), "Jacobsthal"
print("all checks pass:", len(b), "b-file terms, greedy = block rule for n <=", N)
