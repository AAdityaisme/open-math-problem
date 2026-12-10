#!/usr/bin/env python3
"""Independent referee verification of last-five-proofs.md up to N = 2,000,000."""

import os
import time
from collections import Counter

N = 2_000_000
OEIS_DIR = os.path.expanduser("scratch (not in this repository): oeisdata/seq/A325")


def v_p(n: int, p: int) -> int:
    assert n > 0
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def build_greedy(limit: int, f, g) -> bytearray:
    banned = bytearray(limit + 1)
    in_s = bytearray(limit + 1)
    for x in range(1, limit + 1):
        if not banned[x]:
            in_s[x] = 1
            fx = f(x)
            gx = g(x)
            assert fx >= x and gx >= x, f"Non-monotone at x={x}: fx={fx}, gx={gx}"
            if fx <= limit:
                banned[fx] = 1
            if gx <= limit:
                banned[gx] = 1
    return in_s


def verify_rule(in_s: bytearray, limit: int, preimages_fn) -> None:
    for x in range(1, limit + 1):
        pres = preimages_fn(x)
        expected = 1 if all(not in_s[y] for y in pres) else 0
        assert in_s[x] == expected, f"Rule failed at x={x}: got {in_s[x]}, expected {expected}"


def parse_oeis_terms(seq_id: str) -> list[int]:
    path = os.path.join(OEIS_DIR, f"{seq_id}.seq")
    parts = []
    with open(path, "r") as fh:
        for line in fh:
            if line[:2] in ("%S", "%T", "%U"):
                tokens = line.split(None, 2)
                if len(tokens) == 3:
                    parts.append(tokens[2].strip())
    joined = "".join(parts)
    return [int(t) for t in joined.split(",") if t.strip()]


def extract_seq_and_compl(in_s: bytearray, limit: int):
    seq = [x for x in range(1, limit + 1) if in_s[x]]
    comp = [x for x in range(1, limit + 1) if not in_s[x]]
    return seq, comp


def diffs(xs: list[int]) -> list[int]:
    return [xs[i + 1] - xs[i] for i in range(len(xs) - 1)]


def check_set_a():
    print("=== Checking Set A (A325419 / A325494 / A325495) ===")
    t0 = time.time()
    in_s = build_greedy(N, lambda y: 3 * y, lambda y: 2 * y + 1)

    def pre_a(x: int) -> list[int]:
        res = []
        if x % 3 == 0:
            res.append(x // 3)
        if x % 2 == 1 and x >= 3:
            res.append((x - 1) // 2)
        return res

    for x in range(1, 5000):
        brute = [y for y in range(1, x) if 3 * y == x or 2 * y + 1 == x]
        assert sorted(set(pre_a(x))) == brute

    verify_rule(in_s, N, pre_a)
    assert in_s[1] == 1

    seq, comp = extract_seq_and_compl(in_s, N)
    d_seq = diffs(seq)
    d_comp = diffs(comp)
    for sid, computed in [
        ("A325419", seq),
        ("A325420", comp),
        ("A325494", d_seq),
        ("A325495", d_comp),
    ]:
        oeis_terms = parse_oeis_terms(sid)
        assert computed[: len(oeis_terms)] == oeis_terms, f"OEIS mismatch for {sid}"
        print(f"  OEIS {sid}: matched all {len(oeis_terms)} listed terms")

    # Lemma A and every intermediate proof claim for 2 <= x <= N
    for x in range(2, N + 1):
        r = x % 6
        pres = pre_a(x)
        if r in (2, 4):
            assert pres == []
            expected = 1
        elif r == 0:
            assert pres == [x // 3]
            y = x // 3
            assert y % 2 == 0 and y >= 2
            if y % 3 != 0:
                assert y % 6 in (2, 4) and v_p(x, 3) == 1
            else:
                assert y % 6 == 0 and v_p(y, 3) == v_p(x, 3) - 1
            expected = 1 if v_p(x, 3) % 2 == 0 else 0
        elif r == 5:
            y = (x - 1) // 2
            assert pres == [y]
            assert y >= 2 and y % 3 == 2 and y + 1 == (x + 1) // 2
            if v_p(x + 1, 2) == 1:
                assert y % 6 == 2
            else:
                assert v_p(x + 1, 2) >= 2 and y % 6 == 5 and v_p(y + 1, 2) == v_p(x + 1, 2) - 1
            expected = 1 if v_p(x + 1, 2) % 2 == 0 else 0
        elif r == 3:
            k = (x - 3) // 6
            assert set(pres) == {2 * k + 1, 3 * k + 1}
            if k == 0:
                assert x == 3 and in_s[1] == 1
            elif k % 2 == 1:
                assert (3 * k + 1) % 6 == 4 and in_s[3 * k + 1] == 1
            elif k % 4 == 2:
                assert (3 * k + 1) % 12 == 7 and in_s[3 * k + 1] == 1
            else:
                assert k % 4 == 0 and k >= 4
                i = k // 4
                assert (3 * k + 1) % 12 == 1
                if v_p(12 * i, 3) % 2 == 0:
                    assert i % 3 == 0
                    t = i // 3
                    assert v_p(36 * t, 3) == 2 + v_p(t, 3)
                    assert v_p(t, 3) % 2 == 0
                    assert 2 * k + 1 == 24 * t + 1
                    assert v_p(24 * t, 3) == 1 + v_p(t, 3) and v_p(24 * t, 3) % 2 == 1
                    assert in_s[2 * k + 1] == 1
                else:
                    assert in_s[3 * k + 1] == 1
            expected = 0
        else:
            assert r == 1
            j = (x - 1) // 6
            assert j >= 1 and pres == [3 * j]
            if j % 2 == 1:
                assert (3 * j) % 6 == 3 and x % 12 == 7
                expected = 1
            else:
                assert (3 * j) % 6 == 0 and x % 12 == 1
                assert v_p(3 * j, 3) == v_p(x - 1, 3)
                expected = 1 if v_p(x - 1, 3) % 2 == 1 else 0
        assert in_s[x] == expected, f"Lemma A failed at x={x}"
    print(f"  Lemma A + intermediate steps: 0 exceptions for 2 <= x <= {N}")

    # Key step: n = 0 mod 6, n >= 6, v3(n) odd => n+1 in S
    for n in range(6, N, 6):
        if v_p(n, 3) % 2 == 1:
            assert in_s[n + 1] == 1
    print("  Key step (Set A): 0 exceptions")

    for k in range(0, (N - 7) // 6 + 1):
        assert in_s[6 * k + 5] or in_s[6 * k + 6] or in_s[6 * k + 7]
        assert not (in_s[6 * k + 5] and in_s[6 * k + 6] and in_s[6 * k + 7])

    c_seq = Counter(d_seq)
    c_comp = Counter(d_comp)
    assert set(c_seq.keys()).issubset({1, 2, 3}), f"Bad A325494 gaps: {c_seq}"
    assert set(c_comp.keys()).issubset({1, 2, 3, 4}), f"Bad A325495 gaps: {c_comp}"
    assert comp[0] == 3
    print(f"  A325494 gap distribution ({len(d_seq)} gaps): {dict(sorted(c_seq.items()))}")
    print(f"  A325495 gap distribution ({len(d_comp)} gaps): {dict(sorted(c_comp.items()))}")
    print(f"  Done in {time.time() - t0:.2f}s")


def check_set_b():
    print("\n=== Checking Set B (A325442 / A325532 / A325533) ===")
    t0 = time.time()
    in_s = build_greedy(N, lambda y: 2 * y - 1, lambda y: 3 * y)

    def pre_b(x: int) -> list[int]:
        res = []
        if x % 3 == 0:
            res.append(x // 3)
        if x % 2 == 1 and x >= 3:
            res.append((x + 1) // 2)
        return res

    for x in range(1, 5000):
        brute = [y for y in range(1, x) if 2 * y - 1 == x or 3 * y == x]
        assert sorted(set(pre_b(x))) == brute

    verify_rule(in_s, N, pre_b)
    assert in_s[1] == 1

    seq, comp = extract_seq_and_compl(in_s, N)
    d_seq = diffs(seq)
    d_comp = diffs(comp)
    for sid, computed in [
        ("A325442", seq),
        ("A325443", comp),
        ("A325532", d_seq),
        ("A325533", d_comp),
    ]:
        oeis_terms = parse_oeis_terms(sid)
        assert computed[: len(oeis_terms)] == oeis_terms, f"OEIS mismatch for {sid}"
        print(f"  OEIS {sid}: matched all {len(oeis_terms)} listed terms")

    # Lemma B and every intermediate proof claim for 2 <= x <= N
    for x in range(2, N + 1):
        r = x % 6
        pres = pre_b(x)
        if r in (2, 4):
            assert pres == []
            expected = 1
        elif r == 0:
            y = x // 3
            assert pres == [y] and y % 2 == 0 and y >= 2
            if y % 3 != 0:
                assert y % 6 in (2, 4) and v_p(x, 3) == 1
            else:
                assert y % 6 == 0 and v_p(y, 3) == v_p(x, 3) - 1
            expected = 1 if v_p(x, 3) % 2 == 0 else 0
        elif r == 1:
            assert x >= 7
            y = (x + 1) // 2
            assert pres == [y] and y % 3 == 1 and y - 1 == (x - 1) // 2
            if v_p(x - 1, 2) == 1:
                assert y % 6 == 4
            else:
                assert v_p(x - 1, 2) >= 2 and y % 6 == 1 and y >= 7 and v_p(y - 1, 2) == v_p(x - 1, 2) - 1
            expected = 1 if v_p(x - 1, 2) % 2 == 0 else 0
        elif r == 3:
            k = (x - 3) // 6
            assert set(pres) == {2 * k + 1, 3 * k + 2}
            if k % 2 == 0:
                assert (3 * k + 2) % 6 == 2 and in_s[3 * k + 2] == 1
            elif k % 4 == 1:
                assert (3 * k + 2) % 12 == 5 and in_s[3 * k + 2] == 1
            else:
                assert k % 4 == 3
                i = (k - 3) // 4
                assert (3 * k + 2) % 12 == 11
                if v_p(12 * i + 12, 3) % 2 == 0:
                    assert (i + 1) % 3 == 0
                    t = (i + 1) // 3
                    assert t >= 1
                    assert v_p(36 * t, 3) == 2 + v_p(t, 3) and v_p(t, 3) % 2 == 0
                    assert 2 * k + 1 == 24 * t - 1 and (24 * t - 1) % 12 == 11
                    assert v_p(24 * t, 3) == 1 + v_p(t, 3) and v_p(24 * t, 3) % 2 == 1
                    assert in_s[2 * k + 1] == 1
                else:
                    assert in_s[3 * k + 2] == 1
            expected = 0
        else:
            assert r == 5
            j = (x - 5) // 6
            assert j >= 0 and pres == [3 * j + 3]
            if j % 2 == 0:
                assert (3 * j + 3) % 6 == 3 and x % 12 == 5
                expected = 1
            else:
                assert (3 * j + 3) % 6 == 0 and x % 12 == 11
                assert v_p(3 * j + 3, 3) == v_p(x + 1, 3)
                expected = 1 if v_p(x + 1, 3) % 2 == 1 else 0
        assert in_s[x] == expected, f"Lemma B failed at x={x}"
    print(f"  Lemma B + intermediate steps: 0 exceptions for 2 <= x <= {N}")

    # Key step: n = 0 mod 6, n >= 6, v3(n) odd => n-1 in S
    for n in range(6, N + 1, 6):
        if v_p(n, 3) % 2 == 1:
            assert in_s[n - 1] == 1
    print("  Key step (Set B, n >= 6): 0 exceptions")

    for k in range(0, (N - 7) // 6 + 1):
        assert in_s[6 * k + 5] or in_s[6 * k + 6]
        assert not (in_s[6 * k + 5] and in_s[6 * k + 6] and in_s[6 * k + 7])

    c_seq = Counter(d_seq)
    c_comp = Counter(d_comp)
    assert set(c_seq.keys()).issubset({1, 2, 3}), f"Bad A325532 gaps: {c_seq}"
    assert set(c_comp.keys()).issubset({1, 2, 3, 4}), f"Bad A325533 gaps: {c_comp}"
    assert comp[0] == 3
    print(f"  A325532 gap distribution ({len(d_seq)} gaps): {dict(sorted(c_seq.items()))}")
    print(f"  A325533 gap distribution ({len(d_comp)} gaps): {dict(sorted(c_comp.items()))}")
    print(f"  Done in {time.time() - t0:.2f}s")


def check_set_c():
    print("\n=== Checking Set C (A325425 / A325519) ===")
    t0 = time.time()
    in_s = build_greedy(N, lambda y: 2 * y, lambda y: (3 * y) // 2)

    def pre_c(x: int) -> list[int]:
        res = []
        if x % 2 == 0:
            res.append(x // 2)
        if x % 3 == 0:
            res.append((2 * x) // 3)
        if x % 3 == 1 and x > 1:
            res.append((2 * x + 1) // 3)
        return res

    for x in range(1, 5000):
        brute = [y for y in range(1, x) if 2 * y == x or (3 * y) // 2 == x]
        assert sorted(set(pre_c(x))) == sorted(brute)

    verify_rule(in_s, N, pre_c)
    assert in_s[1] == 1 and in_s[2] == 0

    seq, comp = extract_seq_and_compl(in_s, N)
    d_comp = diffs(comp)
    for sid, computed in [
        ("A325425", seq),
        ("A325426", comp),
        ("A325519", d_comp),
    ]:
        oeis_terms = parse_oeis_terms(sid)
        assert computed[: len(oeis_terms)] == oeis_terms, f"OEIS mismatch for {sid}"
        print(f"  OEIS {sid}: matched all {len(oeis_terms)} listed terms")

    # C1
    for x in range(5, N + 1, 6):
        assert pre_c(x) == [] and in_s[x] == 1
    print("  C1: 0 exceptions")

    # C2 and intermediate preimage checks
    for x in range(1, N // 3 + 1):
        assert in_s[x] == in_s[3 * x]
        expected_pres = [2 * x] if x % 2 == 1 else [3 * x // 2, 2 * x]
        assert sorted(pre_c(3 * x)) == sorted(expected_pres)
        if x % 3 == 1 and x > 1:
            assert pre_c(2 * x) == [x]
    print(f"  C2 + intermediate preimage checks (1 <= x <= {N // 3}): 0 exceptions")

    # C3, C3', C4
    for x in range(7, N + 1, 9):
        assert in_s[x] == 0
    for x in range(10, N + 1, 12):
        assert in_s[x] == 0
    for x in range(30, N + 1, 36):
        assert in_s[x] == 0
    for x in range(14, N + 1, 18):
        assert pre_c(x) == [x // 2] and in_s[x] == 1
    for x in range(10, N + 1, 18):
        assert in_s[x] == 0
    print("  C3, C3', C4: 0 exceptions")

    # C5
    for s in range(0, (N - 16) // 24 + 1):
        x = 24 * s + 16
        assert in_s[x] == 0
        assert pre_c(12 * s + 8) == [6 * s + 4]
        assert in_s[12 * s + 8] != in_s[6 * s + 4]
        if s % 2 == 1:
            assert in_s[3 * s + 2] == 1 and in_s[6 * s + 4] == 0 and in_s[12 * s + 8] == 1
        else:
            r = s // 2
            if r % 3 == 0:
                assert in_s[16 * s + 11] == 1
            elif r % 3 == 1:
                assert in_s[4 * s + 3] == 1 and in_s[6 * s + 4] == 0 and in_s[12 * s + 8] == 1
            else:
                assert in_s[3 * s + 2] == 1 and in_s[6 * s + 4] == 0 and in_s[12 * s + 8] == 1
    print("  C5 (and all 4 subcases): 0 exceptions")

    # C6 (M >= 2 positive even, 3 nmid M, c >= 0)
    c6_count = 0
    for M in range(2, N, 2):
        if M % 3 == 0:
            continue
        c = 0
        while True:
            x3 = 1 + (3**c) * M
            x2 = 1 + (2**c) * M
            if x3 > N or x2 > N:
                break
            assert in_s[x3] == (in_s[x2] ^ (c % 2))
            c6_count += 1
            c += 1
    print(f"  C6 ({c6_count} pairs (M, c) with M > 0 checked up to {N}): 0 exceptions")

    # C7 and intermediate step checks
    for k in range(1, (N - 1) // 9 + 1):
        assert not (in_s[4 * k] == 1 and in_s[8 * k + 1] == 0 and in_s[9 * k + 1] == 1)
        if in_s[9 * k + 1] == 1:
            assert k % 2 == 0
            assert pre_c(6 * k + 1) == [4 * k + 1]
            assert in_s[4 * k + 1] == 1
    print(f"  C7 + steps 1-2 (1 <= k <= {(N - 1) // 9}): 0 exceptions")

    # C8 and intermediate step checks
    for k in range(1, (N - 4) // 36 + 1):
        assert not (in_s[36 * k] == 1 and in_s[36 * k + 3] == 1 and in_s[36 * k + 4] == 1)
        assert in_s[36 * k] == in_s[4 * k]
        assert pre_c(12 * k + 1) == [8 * k + 1]
        assert in_s[36 * k + 3] == (1 - in_s[8 * k + 1])
        assert pre_c(18 * k + 2) == [9 * k + 1]
        if in_s[36 * k + 4] == 1:
            assert in_s[18 * k + 2] == 0 and in_s[9 * k + 1] == 1
    print(f"  C8 + intermediate equivalences (1 <= k <= {(N - 4) // 36}): 0 exceptions")

    bad_mod36 = {7, 10, 16, 22, 25, 28, 30, 34}
    for x in range(1, N + 1):
        if x % 36 in bad_mod36:
            assert in_s[x] == 0
    c_comp = Counter(d_comp)
    assert set(c_comp.keys()).issubset({1, 2, 3, 4, 5, 6, 7}), f"Bad A325519 gaps: {c_comp}"
    assert comp[0] == 2
    print(f"  A325519 gap distribution ({len(d_comp)} gaps): {dict(sorted(c_comp.items()))}")
    print(f"  Done in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    check_set_a()
    check_set_b()
    check_set_c()
    print("\nALL INDEPENDENT CHECKS PASSED.")
