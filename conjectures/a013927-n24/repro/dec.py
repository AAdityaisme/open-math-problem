# usage: dec.py model.txt cnf.map -> prints 1-indexed boundaries in time order
import sys
true = set()
for line in open(sys.argv[1]):
    if line.startswith('v'): true.update(int(x) for x in line[1:].split() if int(x) > 0)
mv = []
for line in open(sys.argv[2]):
    v, t, i = map(int, line.split())
    if v in true: mv.append((t, i))
mv.sort(); print(' '.join(str(i + 1) for t, i in mv))
