"""Literal check of Hasler's conjecture on A355506: greedy rule vs the A136119 deletion sieve. Usage: check.py [N]"""
import sys

N = int(sys.argv[1]) if len(sys.argv) > 1 else 6000

pos, a = {}, [0]
for n in range(1, N + 1):
    k = 1
    while k in pos or (k + 1 in pos and n - pos[k + 1] < k) or (k - 1 in pos and n - pos[k - 1] < k - 1):
        k += 1
    pos[k] = n
    a.append(k)

seq = list(range(1, 4 * N))
n = 1
while n + seq[n - 1] <= len(seq):
    del seq[n + seq[n - 1] - 1]
    n += 1
w = [v for v in seq[: n - 1] if v <= N]
kept = set(w)
u = [v for v in range(1, N + 1) if v not in kept]

assert a[1:21] == [1, 2, 4, 6, 8, 3, 10, 12, 5, 14, 16, 7, 18, 20, 22, 9, 24, 26, 11, 28]
assert w[:12] == [1, 3, 4, 5, 7, 8, 10, 11, 13, 14, 15, 17] and u[:8] == [2, 6, 9, 12, 16, 19, 23, 26]
assert a[1] == 1 and a[2] == 2
assert all(a[v] == 2 * i for i, v in enumerate(w, 1) if i > 1)
assert all(a[v] == 2 * i - 1 for i, v in enumerate(u, 1) if i > 1)
assert len(w) + len(u) == N
print("ok, all n <=", N)
