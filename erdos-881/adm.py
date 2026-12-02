# Local obstructions that rule out any FUTURE witness n for b (n large, all future elements above the current cover limit T).
# Partner of b: s in L\{b} (0 allowed) with b + s = c + d, c, d in (L\{b}) u {0}, {c,d} != {b,s}.
#  RW2: b+s = c+d and b+c = e+f (e,f != b)      -> every n gets a b-free representation (except n = 3b+s)
#  A2 : b has a partner and 2b = e+f (e,f != b)  -> same, no exception
#  A3 : b+s = c+d and 2b+s is a sum of <= 3 elements of L\{b}  -> same (except n = 3b+s)
import sys
def obstructions(L, b):
    S = sorted(set(L) - {b}); S0 = [0] + S; Sset = set(S0)
    two = {}
    for i, c in enumerate(S0):
        for d in S0[i:]: two.setdefault(c + d, []).append((c, d))
    three = set()
    for v in two:
        for a in S0: three.add(v + a)
    out = []
    partners = {s: two[b + s] for s in S0 if b + s in two}
    for s, reps in partners.items():
        for c, d in reps:
            for x in (c, d):
                if b + x in two: out.append(('RW2', s, (c, d), x, two[b + x][0]))
        if 2 * b + s in three: out.append(('A3', s, reps[0]))
    if partners and 2 * b in two: out.append(('A2', two[2 * b][0]))
    return partners, out
if __name__ == '__main__':
    L = [int(v) for v in sys.argv[1].split()]; beta = int(sys.argv[2])
    for b in L:
        if b < beta: continue
        p, o = obstructions(L, b)
        print(b, 'partners', sorted(p), 'obstructions', len(o), o[:2])
