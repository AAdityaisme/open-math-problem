import json
def start(n): return tuple((n - i, n - i) for i in range(n))
def goal(n): return tuple((i + 1, i + 1) for i in range(n))
def move(s, i, n, tight=True):
    l, h = s[i]; lp, hp = s[i + 1]
    if not (lp < h and lp <= l and hp <= h): return None
    if tight:
        if l == h and l != n - i: return None
        if lp == hp and lp != n - i - 1: return None
        if l == lp and l != i + 1: return None
        if hp == h and h != i + 2: return None
    t = list(s); t[i] = (lp, l); t[i + 1] = (hp, h); return tuple(t)
def wave_bounds(k, a, b):
    return list(range(b - 2, a - 2, -1)) if k == 'W' else list(range(a - 1, b - 1))
def sigma(s, n): return tuple((n + 1 - h, n + 1 - l) for (l, h) in s)
def sols(): return {int(k): v for k, v in json.load(open('strehler_solutions.json')).items()}
