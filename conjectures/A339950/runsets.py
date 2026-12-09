# For each difference d, the set of run lengths over all d-sections of the Fibonacci word (prefix of length N).
# Interior runs only (bounded on both sides inside the prefix), plus the initial run of each section separately.
import numpy as np, sys
N = int(sys.argv[1]); D = int(sys.argv[2])
w = np.array([0], dtype=np.uint8)
a, b = np.array([0],np.uint8), np.array([0,1],np.uint8)  # f_{n}: 0, 01, 010, ...
while len(b) < N: a, b = b, np.concatenate([b, a])
w = b[:N]
res = {}
for d in range(1, D+1):
    M = N // d
    S = w[:M*d].reshape(M, d).T  # row k = section k
    ch = np.nonzero(S[:, 1:] != S[:, :-1])
    lens, init = set(), set()
    rows, cols = ch
    # boundaries per row
    order = np.lexsort((cols, rows))
    rows, cols = rows[order], cols[order]
    same = rows[1:] == rows[:-1]
    lens = set(np.unique((cols[1:] - cols[:-1])[same]).tolist())
    first = np.ones(len(rows), bool); first[1:] = ~same
    init = set(np.unique(cols[first] + 1).tolist())
    res[d] = (sorted(lens), sorted(init - lens))
    print(d, len(lens), sorted(lens)[:12], ('init-extra', sorted(init - lens)) if init - lens else '', flush=True)
