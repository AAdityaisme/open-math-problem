import numpy as np
from nath import *
from rule import witnesses, colour, parse
L = 20; N = 1 << L
for name in ['0000(00121)', '0012(00121)', '0101(20120)', '0101(22010)', '0120(00121)', '0122(20120)', '0122(22010)']:
    pre, per = parse(name); w = colour(pre, per, 40)
    wit = witnesses(w); e = min(t[4] for t in wit); kind = [t[2] for t in wit if t[4] == e][0]
    f = build_f(class_fn(pre, per), 3, L); P = powers(f, 3, N)
    idx = np.nonzero(Ea(P, 3, 1 << e, N))[0]
    print(name, 'smallest witness exponent', e, kind, '|E| below 2^20:', len(idx), 'max', int(idx[-1]) if len(idx) else 0, 'bound 2^(e+2) =', 1 << (e + 2))
