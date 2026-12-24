# Schoenfield's formula for A264776 fails at n = 15

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Setup.** a(n) is the least positive integer such that P_n = a(1)|a(2)|...|a(n) (decimal concatenation) is
pentagonal. The conjecture: a(n) = ceil((a(n-1) + 5/12)·10^(7·2^(n-6))) for all n ≥ 7.

P is pentagonal with index k ≥ 1 iff 24P + 1 = s² with s = 6k − 1, so s ≡ 5 (mod 6).

## Why the formula holds for a while
Let P have root s. Appending 2h digits gives 24(P·10^(2h) + x) + 1 = s²·10^(2h) − 10^(2h) + 24x + 1 = t², t ≡ 5 (mod 6).
Taking t = s·10^h + 3 works: s·10^h ≡ 5·4 ≡ 2 (mod 6), so t ≡ 5, and x = (10^(2h) + 6s·10^h + 8)/24.
For n = 6, s = 173008250000003, and this choice with h = 14, 28, 56, ... is exactly the conjectured chain.

**No shorter extension of even length 2i on this chain.** Let H be the exponent of the current step, so s ≈ 1.73·10^H, and i < H.
Write t = s·10^i + d. From 24x + 1 < 24·10^(2i) we get 2ds < 23·10^i, so d ≤ 0. From x > 0 we get d ≥ 0, because d ≤ −1
would need 2s ≤ 10^i (up to a lower-order term). And d = 0 gives t ≡ 2 (mod 6). Contradiction.

**Shorter odd lengths 2i+1 are not excluded.** Here t must lie just above √10·s·10^i, in an interval of length about
34·10^i/s, which is about 2·10^(i−H+1), and be ≡ 5 (mod 6). At i = H−1 a solution has a chance of about 1/3, at
i = H−2 about 1/30, and so on. This is only a heuristic, but it says the pattern has no reason to last.

## The counterexample
Suppose the formula held for every n ≥ 7. The definition gives a(1..6) = 1, 2, 47, 160, 6070026, 47418729166667
(finite check), and the formula then fixes a(7), ..., a(15). In particular P_14 has 7168 digits and a(15) has 7168 digits.

Let k be the 7166-digit integer in `k15.txt`. The pentagonal number k(3k−1)/2 has 14333 digits. Its first 7168 digits
are P_14, and the remaining 7165 digits form

    x = 839761293335390235744801137706...740910138387658167379652205735   (no leading zero).

So x > 0 extends P_14 to a pentagonal number and x < a(15). This contradicts minimality. ∎

`witness.py` replays this in under a second.

## Exact statement proved in Lean
For the sequence defined literally as above (shown to exist): the formula holds for 7 ≤ n ≤ 14, a(15) = x has 7165 digits,
and the formula fails at n = 15. Minimality at each of the 15 steps is certified length by length: for each shorter
length L there is an index k with pent(k) < P·10^L + 10^(L−1) and P·10^L + 10^L ≤ pent(k+1), so no pentagonal number
is obtained by appending exactly L digits.

**Existence.** From root s, choose h with 0.3·10^h ≤ s < 3·10^h. The choice t = s·10^h + 3 then gives an x with exactly
2h digits, so an extension always exists.
