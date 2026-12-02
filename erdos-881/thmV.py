# Check of Theorem V at k = 3 on a basis with no recurring 3-term progression in the deleted part.
# A = binary positional basis of order 3 (bits in positions = r mod 3), which is a minimal basis.
# Delta = {1, 8} (jointly recurring: h in A_0 with bits 0 and 3 clear).  Donors: t with t-1, t-9 in A or t-8, t-9 in A.
import numpy as np, itertools, sys
N = 1 << 21
masks = [sum(1 << i for i in range(r, 24, 3)) for r in range(3)]
allm = masks[0] | masks[1] | masks[2]
A = np.zeros(N + 1, dtype=bool)
for x in range(N + 1):
    if any(x & (allm ^ m) == 0 for m in masks): A[x] = True
idx = np.nonzero(A)[0]
def sumset(X, Y):
    out = np.zeros(N + 1, dtype=bool)
    for a in np.nonzero(X)[0]: out[a:] |= Y[:N + 1 - a]
    return out
A2 = sumset(A, A); A3 = sumset(A, A2)
assert A3.all(), 'A is not a basis of order 3 on the range'
Delta = [1, 8]; g = max(Delta)
H = [h for h in idx if h > 0 and all(h + d <= N and A[h + d] for d in Delta)]
def donor(t):
    for d1 in Delta:
        for d2 in Delta:
            if t - d1 > 0 and A[t - d1] and t - d1 - d2 >= 0 and A[t - d1 - d2]: return True
    return False
donors = [t for t in idx if t > 0 and donor(t)]
print('|A| =', len(idx), '|H| =', len(H), 'donors:', len(donors), donors[:8])
# B: every element of H with gaps > g, skipping the first two donors' chains (dense choice; the theorem needs only two donors)
t1, t2 = donors[0], donors[1]
keep = set()
for t in (t1, t2):
    for d1 in Delta:
        for d2 in Delta: keep |= {t, t - d1, t - d1 - d2}
B = []; last = -100
for h in H:
    if h in keep or h <= max(t1, t2) + 20: continue
    if h > last + g: B.append(h); last = h
Bdense = list(B)
Bsparse = []
for h in B:
    if not Bsparse or h > 4 * Bsparse[-1] + abs(t1 - t2): Bsparse.append(h)
for name, BB in (('sparse (as in the theorem)', Bsparse), ('all of H with gaps > g', Bdense)):
    C = A.copy(); C[BB] = False
    C2 = sumset(C, C); C3 = sumset(C, C2); C4 = sumset(C, C3)
    print(name, '|B| =', len(BB), BB[:8], 'lost at order 3:', int((~C3).sum()), '| lost at order 4:', int((~C4).sum()), np.nonzero(~C4)[0][:6])
