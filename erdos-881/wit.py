import sys
def sums(S, h, X):
    R = {0}
    for _ in range(h): R = R | {s + v for s in R for v in S if s + v <= X}
    return R
def show(L):
    L = sorted(L); A = [0] + L
    X = 0; S3 = sums(A, 3, 4 * L[-1])
    while X + 1 in S3: X += 1
    print('L =', L, 'X =', X)
    for a in L:
        R = sums([v for v in A if v != a], 4, X)
        w = [n for n in range(a, X + 1) if n not in R]
        typ = ''
        if w:
            n = w[0]; m = n - a
            typ = 'I' if a > m else 'II'
        print('  a=%4d needed for %s %s' % (a, w[:12], typ), ' top elt below first witness:', max([v for v in A if w and v <= w[0]] or [0]))
for s in sys.argv[1:]: show([int(v) for v in s.split(',')])
