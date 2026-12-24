# Proofs

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23. Notation: base word a_0 … a_{w-1} over F_3, a_0 the most significant digit.
T(0,j) = a_j and T(i+1,j) = −(T(i,j) + T(i,j+1)). The left border is b_i = T(i,0); write b = L(a).

## A361833 (ours): 2·3^⌊(w−1)/2⌋ positive terms with w ternary digits

A361832(k) = k says L(a) = a, because both words have w digits in {0,1,2}.

1. **L is an involution.** The rule t + u + v = 0 gives T(i,j+1) = −(T(i,j) + T(i+1,j)). So the transposed
   array T(j,i) obeys the same rule, with base b and left border a. Hence L(L(a)) = a.
2. **L is triangular.** If a and a' agree before position n, then L(a)_n − L(a')_n = (−1)^n (a_n − a'_n).
   This is the case j = 0 of T^i a(j) − T^i a'(j) = (−1)^i (a_{j+i} − a'_{j+i}) for words that agree
   before j+i, by induction on i.
3. **Even n: the condition at n is free.** Suppose L(a)_m = a_m for all m < n. Apply (2) to L(a) and a, and use (1):
   a_n − L(a)_n = L(a)_n − a_n. So 2(L(a)_n − a_n) = 0 and L(a)_n = a_n.
4. **Odd n: exactly one digit works.** Keep a_m for m < n and put x at position n. By (2),
   L(a')_n = L(a)_n + a_n − x, so L(a')_n = x iff 2x = L(a)_n + a_n, which has one solution in F_3.
5. **Count.** Position 0 has 2 choices (nonzero digit; n = 0 is even, so no condition). Each later even position
   multiplies the count by 3 and each odd one by 1. There are ⌊(w−1)/2⌋ even positions in 1..w−1.
   This gives 2·3^⌊(w−1)/2⌋.
6. **A117855(w)** counts nonzero base-3 palindromes of length w. Choosing the first ⌈w/2⌉ digits, the first
   nonzero, gives 2·3^(⌈w/2⌉−1), the same number.

Shorter view: L is a reflection of the triangle, and rotating the triangle turns "fixed by L" into "one side is a
palindrome". The Lean file follows steps 1–6.

## A361818 and A371636 (already settled by others)

Barbé–von Haeseler 2001, Theorem 3.4: for a semisymmetric quasigroup (G,⋆), the number of rotationally symmetric
triangles of size n is |G|^k, |G|^(k+1), |Fix(⋆)|·|G|^k for n = 3k, 3k+1, 3k+2. Take G = Z/3 and x⋆y = −(x+y).
Then x⋆x = −2x = x, so |Fix(⋆)| = 3 and the count is 3^⌈n/3⌉ for every n ≥ 1.

The three corner values are equal in a symmetric triangle. Adding a constant c to every entry keeps the rule
(3c = 0) and the symmetry, so each corner value occurs equally often, 3^(⌈n/3⌉−1) = 3^⌊(n−1)/3⌋ times.
- A361818: leading digit 1 or 2, so 2·3^⌊(w−1)/3⌋.
- A371636: a positive number has leading balanced digit +1, so 3^⌊(w−1)/3⌋ = A127975(w−1).
