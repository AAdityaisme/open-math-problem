# usage: export.py n boundaries.txt out.txt  -> "i a b" lines in OEIS labelling (start {1,1}..{n,n})
import sys
from core import start, move
n = int(sys.argv[1]); bs = list(map(int, open(sys.argv[2]).read().split())); s = start(n); out = []
for b in bs:
    l, h = s[b - 1]; lp, hp = s[b]
    out.append(f"{b} {n + 1 - h} {n + 1 - lp}")
    s = move(s, b - 1, n); assert s is not None
open(sys.argv[3], 'w').write('\n'.join(out) + '\n')
