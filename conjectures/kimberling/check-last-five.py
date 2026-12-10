"""Numeric check of every lemma in last-five-proofs.md (the five conjectures of
Kimberling's A325417 guide that were still open on 2026-12-09).
Run: python3 check-last-five.py > check-last-five.out   (about 30 s, no packages)
"""
N = 6_000_000


def build(f, g, n):
    mem = bytearray(n + 1)
    excl = bytearray(n + 1)
    for x in range(1, n + 1):
        if not excl[x]:
            mem[x] = 1
            for t in (f(x), g(x)):
                if x < t <= n:
                    excl[t] = 1
    return mem


def v(p, n):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def report(name, bad):
    print(f"{name}: exceptions = {len(bad)} {bad[:5]}")
    assert not bad


print(f"All checks run over every x up to {N:,}.\n")

print("== Set A = A325419 (avoid 3y, 2y+1)")
A = build(lambda y: 3 * y, lambda y: 2 * y + 1, N)
R = range(1, N + 1)
report("A1  x = 2, 4 mod 6 is a member", [x for x in R if x % 6 in (2, 4) and not A[x]])
report("A2  x = 0 mod 6: member iff v3(x) even", [x for x in R if x % 6 == 0 and A[x] != (v(3, x) % 2 == 0)])
report("A3  x = 5 mod 6: member iff v2(x+1) even", [x for x in R if x % 6 == 5 and A[x] != (v(2, x + 1) % 2 == 0)])
report("A4  x = 3 mod 6 is never a member", [x for x in R if x % 6 == 3 and A[x]])
report("A5a x = 7 mod 12 is a member", [x for x in R if x % 12 == 7 and not A[x]])
report("A5b x = 1 mod 12, x > 1: member iff v3(x-1) odd", [x for x in R if x % 12 == 1 and x > 1 and A[x] != (v(3, x - 1) % 2 == 1)])
K = range(0, (N - 7) // 6)
report("A325494: some member among 6k+5, 6k+6, 6k+7", [k for k in K if not (A[6*k+5] or A[6*k+6] or A[6*k+7])])
report("A325495: some non-member among 6k+5, 6k+6, 6k+7", [k for k in K if A[6*k+5] and A[6*k+6] and A[6*k+7]])

print("\n== Set B = A325442 (avoid 2y-1, 3y)")
B = build(lambda y: 2 * y - 1, lambda y: 3 * y, N)
report("B1  x = 2, 4 mod 6 is a member", [x for x in R if x % 6 in (2, 4) and not B[x]])
report("B2  x = 0 mod 6: member iff v3(x) even", [x for x in R if x % 6 == 0 and B[x] != (v(3, x) % 2 == 0)])
report("B3  x = 1 mod 6, x > 1: member iff v2(x-1) even", [x for x in R if x % 6 == 1 and x > 1 and B[x] != (v(2, x - 1) % 2 == 0)])
report("B4  x = 3 mod 6 is never a member", [x for x in R if x % 6 == 3 and B[x]])
report("B5a x = 5 mod 12 is a member", [x for x in R if x % 12 == 5 and not B[x]])
report("B5b x = 11 mod 12: member iff v3(x+1) odd", [x for x in R if x % 12 == 11 and B[x] != (v(3, x + 1) % 2 == 1)])
report("A325532: some member among 6k+5, 6k+6, 6k+7", [k for k in K if not (B[6*k+5] or B[6*k+6] or B[6*k+7])])
report("A325533: some non-member among 6k+5, 6k+6, 6k+7", [k for k in K if B[6*k+5] and B[6*k+6] and B[6*k+7]])

print("\n== Set C = A325425 (avoid 2y, floor(3y/2))")
C = build(lambda y: 2 * y, lambda y: 3 * y // 2, N)
report("C1  x = 5 mod 6 is a member", [x for x in R if x % 6 == 5 and not C[x]])
report("C2  x is a member iff 3x is", [x for x in range(1, N // 3 + 1) if C[x] != C[3 * x]])
report("C3  x = 7 mod 9, 10 mod 12, 30 mod 36 are non-members",
       [x for x in R if (x % 9 == 7 or x % 12 == 10 or x % 36 == 30) and C[x]])
report("C4  x = 10 mod 18 is a non-member", [x for x in R if x % 18 == 10 and C[x]])
report("C5  x = 16 mod 24 is a non-member", [x for x in R if x % 24 == 16 and C[x]])
bad = []
for c in range(0, 13):
    for M in range(2, N, 2):
        if M % 3 == 0:
            continue
        y = 1 + 3 ** c * M
        z = 1 + 2 ** c * M
        if y > N or z > N:
            break
        if bool(C[y]) != (bool(C[z]) != (c % 2 == 1)):
            bad.append((c, M))
report("C6  M even, 3 not | M: 1 + 3^c M is a member iff (1 + 2^c M is a member) xor (c odd)", bad)
KK = range(1, (N - 4) // 36)
report("C7  never 4k in, 8k+1 out, 9k+1 in", [k for k in KK if C[4*k] and not C[8*k+1] and C[9*k+1]])
report("C8  never 36k, 36k+3, 36k+4 all members", [k for k in KK if C[36*k] and C[36*k+3] and C[36*k+4]])
gaps = set()
prev = None
for x in R:
    if not C[x]:
        if prev:
            gaps.add(x - prev)
        prev = x
print("A325519: gaps of the complement seen:", sorted(gaps))
