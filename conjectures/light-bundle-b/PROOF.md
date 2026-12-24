# Proofs: light-bundle-b

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Lean versions of all four: `LightBundleB.lean`. Only sections 1 and 2 are new as far as we could find.

## 1. A391137: k²+1 has only divisors of the form m²+1 iff k ∈ {0, 3} or k²+1 is prime

**If.** The divisors of 1, of 10 and of a prime k²+1 are {0²+1}, {0²+1, 1²+1, 2²+1, 3²+1} and {0²+1, k²+1}.

**Two primes.** Let p = a²+1 < q = b²+1 be primes with pq = m²+1. Then b < m < q, and
m² − b² = pq − q = a²q, so q divides (m−b)(m+b). Since 0 < m−b < q, q divides m+b. As m+b < 2q, m+b = q.
So m = b²−b+1 and m²+1 = ((b−1)²+1)(b²+1), which gives a = b−1. One of a, b is odd, so one of p, q is an
even prime, i.e. 2. Hence a = 1, b = 2 and pq = 10.
Also p² = m²+1 is impossible for p > 1.

**Only if.** Let k > 0 and N = k²+1 be composite with every divisor of the form m²+1. Take primes p, q with
pq | N. By the above {p, q} = {2, 5}, so N = 10e. If a prime r divides e, then 2r and 5r divide N, so r = 5
(from 2r) and r = 2 (from 5r), a contradiction. So e = 1, N = 10, k = 3. ∎

## 2. A374318: a(n) ∈ {0, 1, 2}, and a(n) = 1 iff n ≡ 1, 2 (mod 4)

**Bound.** Claim: b(k+1) ≤ 2k+1 for 1 ≤ k ≤ n. It holds at the start, b(n+1) = 0. If b(k+1) ≥ k then
b(k) = b(k+1) − k ≤ k+1. Otherwise b(k) = b(k+1) + k ≤ 2k−1. For k ≥ 2 both are ≤ 2(k−1)+1, so the claim
passes to k−1. At k = 1 the two cases give a(n) = b(1) ≤ 2 and ≤ 1.

**Parity.** b(k) ≡ b(k+1) + k (mod 2), so a(n) ≡ n(n+1)/2 (mod 2). Among 0, 1, 2 only 1 is odd, and
n(n+1)/2 is odd iff n ≡ 1, 2 (mod 4), which is A042963. ∎

## 3. A225294: a(n) is even for n > 1 (already proved by others)

Mod 2 the factors with even k are 1 and those with odd k are u = 1 − xA. Pairing n = 2j and 2j+1 gives
A(1 − x²/u) = 1 + x/u, i.e. A(u − x²) = u + x. Mod 2 this is (A + 1 + x)(xA + 1) = 0, and xA + 1 is a unit,
so A ≡ 1 + x. Lean also proves that the equation has exactly one power series solution. ∎

## 4. A140488: a(n+98) = a(n) + 420 for n ≥ 9 (already implied by A140485)

On this orbit the second-smallest non-divisor d is at most 8, and 4 ∤ a(n) whenever d = 8. So d depends only
on a(n) mod 420. The residues met are a finite closed set, and a(107) = 457 = a(9) + 420. Induct. ∎
