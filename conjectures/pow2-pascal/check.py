"""Literal check of the A307433 conjecture and its block structure for all rows below 2^11."""
L = 11
# A092754 by its recursion, A206332 as its complement in the positive integers
b = [0, 1]
for n in range(2, 2 ** L):
    b.append(2 * b[n // 2] + 1 + n % 2)
inB = set(b[1:])
A206332 = [None] + [m for m in range(1, 2 ** L) if m not in inB]
assert A206332[1:32] == [2,5,6,11,12,13,14,23,24,25,26,27,28,29,30] + list(range(47, 63))
rows, first, row = [], {}, [1]
for n in range(2 ** L):
    if n:
        s = [x + y for x, y in zip(row, row[1:])]
        row = [1] + [x if x & (x - 1) == 0 else 1 for x in s] + [1]
    rows.append(row)
    for v in set(row):
        first.setdefault(v, n)
    if n:
        N = 1 << (n.bit_length() - 1); r = n - N
        assert row == rows[r] + [2 ** (r + 1)] * (N - 1 - r) + rows[r]
assert [x for r in rows[:7] for x in r] == [1,1,1,1,2,1,1,1,1,1,1,2,2,2,1,1,1,4,4,1,1,1,2,1,8,1,2,1]
K = 2 ** (L - 1) - 1
assert all(first[2 ** k] == A206332[k] for k in range(1, K + 1))
print(f"ok: rows < {2**L}, k = 1..{K}")
