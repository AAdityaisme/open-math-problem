"""Check the examples quoted in RESULT.md section 2 by brute force (all a in A below 256, n < 2^19)."""
import numpy as np
from nath import class_fn, build_f, powers, Ea
L = 19; N = 1 << L
def dead(pre, per, amax=256, tail=8):
    f = build_f(class_fn(pre, per), 3, L); P = powers(f, 3, N); out = []
    for a in range(1, amax):
        if f[a]:
            idx = np.nonzero(Ea(P, 3, a, N))[0]
            if len(idx) == 0 or idx[-1] < (1 << (L - tail)): out.append((a, int(idx[-1]) if len(idx) else 0))
    return out
X, Y, Z = 0, 1, 2
cases = [('period x y z z', (), (X, Y, Z, Z)),
         ('period x y x y z z', (), (X, Y, X, Y, Z, Z)),
         ('period x z x y', (), (X, Z, X, Y)),
         ('x z then period x y z', (X, Z), (X, Y, Z)),
         ('z x z then period x y z', (Z, X, Z), (X, Y, Z)),
         ('z z then period x y z', (Z, Z), (X, Y, Z)),
         ('period x y x y z', (), (X, Y, X, Y, Z))]
for name, pre, per in cases:
    d = dead(pre, per)
    print('%-26s' % name, 'minimal on this range' if not d else 'removable (a, max E_a): ' + str(d[:4]))
