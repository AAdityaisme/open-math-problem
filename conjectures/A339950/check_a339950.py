import sys; sys.path.insert(0, sys.argv[2])
from fibaut import load, run
from math import isqrt
S = sys.argv[1]
phi_floor = lambda n: (n + isqrt(5 * n * n)) // 2
phin = load(f'{S}/phin.txt')
assert all(run(phin, (n, s)) == (s == phi_floor(n)) for n in range(300) for s in range(500)), 'phin'
a189378 = [6,13,19,26,34,40,47,53,61,68,74,81,89,95,102,108,116,123,129,136,142,150,157,163,170,178,184,191,197,205,212,218,225,233,239,246,252,259]
formula = [n + phi_floor(2*n) + phi_floor(n) + n for n in range(1, 200)]
assert formula[:len(a189378)] == a189378, 'A189378 formula'
val = load(f'{S}/a189378val.txt')
assert all(run(val, (n, z)) == (z == formula[n-1]) for n in range(1, 120) for z in range(800)), 'a189378val'
a339950 = [1,7,14,20,27,35,41,48,54,62,69,75,82,90,96,103,109,117,124,130,137,143,151,158,164,171,179,185,192,198,206,213,219,226,234,240,247,253,260,268,274,281,287,295,302,308,315,323,329,336,342,350,357,363,370,376,384,391,397,404]
reble2 = load(f'{S}/reble2.txt')
got = [d for d in range(1, 405) if run(reble2, (d,))]
assert got == a339950, got
assert [1] + [x + 1 for x in formula[:59]] == a339950
print('phin ok (n<300); A189378 formula = entry (38 terms); a189378val ok (n<120); reble2 = A339950 data (60 terms, d<=404); conjectured formula = data (60 terms)')
