#!/usr/bin/env python3
"""Replay a move list for OEIS A013927 (Winkler's "sorting pairs in bins").

Start: n piles {1,1},{2,2},...,{n,n} from left to right.
A move "i a b" swaps one card of value a in pile i with one card of value b
in pile i+1 (piles numbered 1..n). The goal is {n,n},...,{1,1}.
Usage: python3 check.py n moves.txt   (one move per line: "i a b"; '#' comments ok)
"""
import sys


def main():
    n = int(sys.argv[1])
    piles = [[k, k] for k in range(1, n + 1)]
    count = 0
    for lineno, line in enumerate(open(sys.argv[2]), 1):
        line = line.split('#')[0].strip()
        if not line:
            continue
        i, a, b = map(int, line.split())
        if not 1 <= i < n:
            sys.exit(f"line {lineno}: no pile pair {i}|{i + 1}")
        left, right = piles[i - 1], piles[i]
        if a not in left or b not in right:
            sys.exit(f"line {lineno}: card {a} not in pile {i} or card {b} not in pile {i + 1}")
        left.remove(a); right.remove(b)
        left.append(b); right.append(a)
        count += 1
    final = [tuple(sorted(p)) for p in piles]
    target = [(k, k) for k in range(n, 0, -1)]
    print("n =", n)
    print("final position:", ' '.join('{%d,%d}' % p for p in final))
    print("moves:", count)
    print("reversed:", final == target)
    print("Winkler bound ceil(n(2n-1)/3):", -(-n * (2 * n - 1) // 3))


if __name__ == '__main__':
    main()
