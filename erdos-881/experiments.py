"""Numerical companions to REPORT.md (Erdos #881, order k = 2 -> 3).

Subcommands (all work on truncations A cap [0, X], so they are evidence, not proof):
  free X      Theorem A: count elements whose deletion loses nothing from 3A.
  lemmac X    Conjecture C: after deleting one free element d, which free b stop being free?
  pairs X     Locality: for every pair of free elements that jointly block some n, report b'/b.
  thmb X      Theorem B / Corollary B1: build B as in the proof and check that 3(A minus B) = 3A.
"""
import sys
import numpy as np


def sums(elems, X, h):
    """Indicator of the at-most-h-fold sumset of elems (0 counts as the empty summand), up to X."""
    cur = np.zeros(X + 1, bool)
    cur[0] = True
    for _ in range(h):
        nxt = cur.copy()
        for a in elems:
            if a:
                nxt[a:] |= cur[:X + 1 - a]
        cur = nxt
    return cur


def digit_basis(X, base, da, db):
    def build(ds):
        out, k = [0], 0
        while base ** k <= X:
            out = [x + d * base ** k for x in out for d in ds if x + d * base ** k <= X]
            k += 1
        return set(out)
    return sorted(build(da) | build(db))


def random_basis(X, c, seed):
    rng = np.random.default_rng(seed)
    return [0] + [n for n in range(1, X + 1) if rng.random() < min(1, c / np.sqrt(n))]


def bases(X):
    return {
        "base4 {0,1}u{0,2}": digit_basis(X, 4, [0, 1], [0, 2]),
        "base9 {0,1,2}u{0,3,6}": digit_basis(X, 9, [0, 1, 2], [0, 3, 6]),
        "random 3/sqrt(n) seed 100": random_basis(X, 3.0, 100),
    }


def free_elements(A, X, lo, hi, deleted=()):
    base = sums([a for a in A if a not in deleted], X, 3)
    out = []
    for b in A:
        if lo < b <= hi and b not in deleted:
            red = sums([a for a in A if a != b and a not in deleted], X, 3)
            if (red >= base)[b:].all():
                out.append(b)
    return out


def cmd_free(X):
    for name, A in bases(X).items():
        fr = free_elements(A, X, 0, X // 4)
        print(f"{name}: free {len(fr)} of {len([a for a in A if 0 < a <= X // 4])} elements <= X/4")


def cmd_lemmac(X):
    for name, A in bases(X).items():
        fr = free_elements(A, X, 0, X // 4)
        rows = []
        for d in fr[:8]:
            still = set(free_elements(A, X, d, X // 4, deleted=(d,)))
            rows.append((d, [b for b in fr if b > d and b not in still]))
        print(f"{name}: (d, free b that conflict with d) -> {rows}")


def cmd_pairs(X):
    for name, A in bases(X).items():
        full = sums(A, X, 3)
        fr = free_elements(A, X, 0, X // 4)
        worst = []
        for i, b in enumerate(fr):
            for b2 in fr[i + 1:]:
                red = sums([a for a in A if a not in (b, b2)], X, 3)
                miss = np.nonzero(full & ~red)[0]
                if len(miss):
                    worst.append((round(b2 / b, 2), b, b2, int(miss[0])))
        worst.sort(reverse=True)
        print(f"{name}: {len(worst)} conflicting pairs; largest ratios (b'/b, b, b', n): {worst[:5]}")


def cmd_thmb(X):
    for name, A in bases(X).items():
        S = set(A)
        full = sums(A, X, 3)
        s, H = max(((s, [a for a in A if a > 2 * s and a - s in S and a + s in S])
                    for s in A if 0 < s <= 40), key=lambda p: len(p[1]))
        B = []
        for h in H:
            if h <= X // 2 and (not B or h > 2 * B[-1]):
                B.append(h)
        red = sums([a for a in A if a not in B], X, 3)
        lost = [n for n in range(X + 1) if full[n] and not red[n]]
        assert not lost, f"{name}: Theorem B construction lost {lost[:5]}"
        print(f"{name}: s={s}, |H|={len(H)}, B={B}, 3A preserved up to {X}")


if __name__ == "__main__":
    cmd, X = sys.argv[1], int(sys.argv[2])
    {"free": cmd_free, "lemmac": cmd_lemmac, "pairs": cmd_pairs, "thmb": cmd_thmb}[cmd](X)
