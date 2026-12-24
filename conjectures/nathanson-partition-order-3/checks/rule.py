"""Conjectured/proved rule: non-minimal iff exists x!=y with W_y-1 subset W_x and
(some p in W_x has p+1 in W_x, or some p>=1 in W_x has p+1 not in W_y)."""
def colour(pre, per, n):
    p, m = len(pre), len(per)
    return [pre[b] if b < p else per[(b - p) % m] for b in range(n)]
def witnesses(w):
    """list of (x, y, kind, p, dead_exponent) from a long colour prefix w (ignores the last few positions)"""
    n = len(w) - 2; out = []
    for y in range(3):
        if w[0] == y: continue
        preds = set(w[b - 1] for b in range(1, n) if w[b] == y)
        if len(preds) != 1: continue
        x = preds.pop()
        if x == y: continue
        for p in range(n):
            if w[p] != x: continue
            if w[p + 1] == x: out.append((x, y, 'T1', p, p + 1))        # 2^(p+1) removable, E within 2^(p+3)
            elif p >= 1 and w[p + 1] != y: out.append((x, y, 'T3', p, p + 1))
    return out
def parse(s):
    pre, per = s.split('('); per = per.rstrip(')')
    return tuple(map(int, pre)), tuple(map(int, per))
if __name__ == '__main__':
    import sys, collections
    c = collections.Counter(); bad = []
    for line in open(sys.argv[1]):
        parts = line.split()
        pre, per = parse(parts[0])
        ismin = (len(parts) == 1) or parts[1] == 'MIN'
        w = colour(pre, per, len(pre) + 4 * len(per) + 4)
        pred_min = not witnesses(w)
        c[(pred_min, ismin)] += 1
        if pred_min != ismin: bad.append(parts[0])
    print(dict(c), 'mismatches:', bad[:10])
