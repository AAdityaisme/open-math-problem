"""A105266: the literal greedy rule vs Layman's literal base-3 condition vs the working form."""
N = 100_000


def rep(n):
    s = ""
    while n:
        s, n = str(n % 3) + s, n // 3
    return s


def layman(n):
    s = rep(n)
    only_zeros_follow_one = all(set(s[i + 1:]) <= {"0"} for i, c in enumerate(s) if c == "1")
    head = s.rstrip("0")
    return only_zeros_follow_one and (head == s or head[-1] == "1")


inS, terms = bytearray(N), []
blocked = bytearray(2 * N + 2)
for z in range(1, N):
    if blocked[z]:
        continue
    for x in terms:
        blocked[2 * z + 1 - x] = 1
    terms.append(z)

assert terms[:16] == [1, 2, 3, 7, 8, 9, 19, 20, 21, 25, 26, 27, 55, 56, 57, 61]
assert terms == [n for n in range(1, N) if layman(n)]
assert terms == [n for n in range(1, N) if "1" not in rep((n - 1) // 3)]
print(len(terms), "terms below", N, "all agree")
