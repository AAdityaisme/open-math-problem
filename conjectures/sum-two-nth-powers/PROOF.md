# Proofs for the two A366419 / A366420 comments

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Notation: `cnt(n,m)` = number of distinct values of `(x^n + y^n) mod n^m`; A121278(n) = `cnt(n,2)`.
Call `z` *representable mod M* if `x^n + y^n ≡ z (mod M)` for some integers `x, y`.

## 1. Claim (B): for odd n and m > 1, cnt(n,m) = A121278(n) · n^(m-2)

It is enough to show: **z is representable mod n^m iff z is representable mod n^2.** Then the representable residues
mod n^m are exactly the lifts of those mod n^2, and each class mod n^2 has n^(m-2) lifts. "Only if" is reduction mod n^2.
The case n = 1 is trivial, so let n ≥ 3 be odd.

**Step 1: the first summand can be made a unit.** For any x, y there are x', y' with gcd(x', n) = 1 and
x'^n + y'^n ≡ x^n + y^n (mod n^2). By CRT it is enough to do this modulo each prime power p^e exactly dividing n^2.
- p does not divide x: keep (x, y).
- p divides x but not y: swap them.
- p divides both: p^n divides x^n and y^n, and e ≤ n because p^e ≤ n^2 < 3^n ≤ p^n. So the sum is 0 mod p^e.
  Take (1, -1), whose sum is 1 + (-1)^n = 0 **because n is odd**.

**Step 2: lift one power of n at a time, moving only x.** Let l ≥ 0, gcd(x, n) = 1 and x^n + y^n = z - t·n^(l+2).
Put h = n^(l+1)·s. Then

    (x+h)^n = x^n + n x^(n-1) h + C(n,2) x^(n-2) h^2 + c h^3.

- n x^(n-1) h = n^(l+2) · x^(n-1) s.
- C(n,2) = n·(n-1)/2 is a multiple of n **because n is odd**, so the third term is divisible by n^(2l+3), hence by n^(l+3).
- h^3 is divisible by n^(3l+3), hence by n^(l+3).

So (x+h)^n + y^n ≡ z + n^(l+2)(x^(n-1) s - t) (mod n^(l+3)). Since x is a unit mod n, choose s with x^(n-1) s ≡ t (mod n).
The new x is still ≡ x (mod n), so it is still a unit, and the step repeats. ∎

No factoring is needed in Step 2. CRT is used only in Step 1.

## 2. Claim (A) is false

(A) says cnt(p^k, m) = A121278(p)·p^(k-1)·p^(k(m-2)) for primes p > 2. By (B) with n = p^k this is equivalent to
A121278(p^k) = A121278(p)·p^(k-1). At p = 11, k = 2: A121278(11) = 51, so (A) predicts 561, but A121278(121) = 671.
By (B) the failure occurs for every m > 1. Lean proves A121278(11) = 51 and A121278(121) ≥ 671 (an explicit list of
671 pairs), which is enough.

## 3. Why (A) fails (paper and numerics only, not in Lean)

Let T_j(p) be the number of distinct sums mod p^j of two elements of W = {0} ∪ {(p-1)-th roots of unity mod p^j}.
The p^k-th powers of units mod p^(2k) are the numbers ω·u with ω a root of unity and u ≡ 1 (mod p^(k+1)) arbitrary. So a sum
with at least one unit term depends only on its class mod p^(k+1), and the sum 0 + 0 equals 1 + (-1). Hence

    A121278(p^k) = p^(k-1) · T_(k+1)(p),   and (A) at (p,k) says T_(k+1)(p) = T_2(p).

Two sums of roots of unity can agree mod p^2 and differ mod p^3. For p = 11, 6^121 + 4^121 and 5^121 + 5^121 agree mod 11^2
but are 538 and 1264 mod 11^3. T_2(11) = 51 and T_3(11) = 61, and 61·11 = 671.
`mechanism.py` finds that (A) fails at k = 2 for 37 of the 45 odd primes below 200, the first being 11 and 17.
