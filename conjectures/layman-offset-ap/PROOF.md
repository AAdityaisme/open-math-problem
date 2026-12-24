# Proof of Layman's conjecture for A105266

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.
Updated: 2026-12-23

**Theorem.** Let a(1) = 1 and let a(n) be the least integer above a(n−1) such that no three terms x < y < z satisfy
z − y = y − x + 1, i.e. x + z = 2y + 1. Then {a(n)} is exactly the set of positive integers whose base-3
representation satisfies (i) only 0's follow a 1 and (ii) a final run of 0's follows a 1.

Let D be the set of integers c ≥ 0 with no base-3 digit 1. For r < 3: 3q + r ∈ D iff r ≠ 1 and q ∈ D.
Let P = {n ≥ 1 : ⌊(n−1)/3⌋ ∈ D} = {3c + i + 1 : c ∈ D, i ∈ {0,1,2}}.

## Step 1. P has no forbidden triple
- Every c ∈ D is even, since each term 2·3^j is.
- If a, b, c ∈ D and a + c = 2b, then a = b = c. Mod 3 the last digits α, β, γ ∈ {0,2} satisfy α + γ ≡ 2β, which
  forces α = β = γ. Remove them and induct.
- Suppose x = 3a+i+1, y = 3b+j+1, z = 3c+k+1 are in P, x < y < z and x + z = 2y + 1. Then
  3(a + c − 2b) = 2j + 1 − i − k ∈ [−3, 5], so a + c − 2b ∈ {−1, 0, 1}. It is even, so it is 0 and a = b = c.
  Then i < j < k gives (i,j,k) = (0,1,2), and i + k = 2 ≠ 3 = 2j + 1. Contradiction.

## Step 2. Every positive z ∉ P is blocked by two smaller elements of P
**Lemma.** If c ∉ D, there are a, b ∈ D with b < c and a + c = 2b + e, e ∈ {0, 1}.

Proof by induction on c = 3q + r.
- If q ∈ D, then r = 1. Take a = b = 3q, so e = 1.
- If q ∉ D, take a', b' for q with carry e', and set a = 3a' + α, b = 3b' + β:

| e' | r | (α, β) | new e |
|---|---|---|---|
| 0 | 0 | (0, 0) | 0 |
| 0 | 1 | (0, 0) | 1 |
| 0 | 2 | (2, 2) | 0 |
| 1 | 0 | (2, 2) | 1 |
| 1 | 1 | (0, 2) | 0 |
| 1 | 2 | (0, 2) | 1 |

  All of α, β are 0 or 2, so a, b ∈ D. Since b' < q, b ≤ 3b' + 2 < 3q ≤ c. ∎

Now let z = 3c + k + 1 with c ∉ D, and take a, b, e from the lemma. Put x = 3a + i + 1, y = 3b + j + 1, both in P.
The equation x + z = 2y + 1 becomes 3e + i + k = 2j + 1. Choose:

| | k = 0 | k = 1 | k = 2 |
|---|---|---|---|
| e = 0: (i, j) | (1, 0) | (0, 0) | (1, 1) |
| e = 1: (i, j) | (0, 1) | (1, 2) | (0, 2) |

Order: b < c gives y < z. If e = 0, then a = 2b − c < b, so x < y. If e = 1, then a = 2b + 1 − c ≤ b, and i < j, so x < y.

## Step 3. The greedy sequence enumerates P
1 ∈ P and P is infinite. Suppose a(1..n) are the first n elements of P. The next element of P is allowed by Step 1.
Any integer strictly between is not in P, so by Step 2 it completes a forbidden triple with two smaller elements of P,
which are already terms. So a(n+1) is the next element of P.

## Step 4. P is Layman's digit set
Let G(q), q ≥ 1, mean: only 0's follow a 1 in q, and the lowest nonzero digit of q is 1.

**G(q) iff q − 1 ∈ D.** Induct on q = 3p + r.
- r = 1: G(q) iff p has no digit 1, iff 3p = q − 1 ∈ D.
- r = 2: G(q) fails, and q − 1 = 3p + 1 ∉ D.
- r = 0: G(q) iff G(p) iff p − 1 ∈ D iff 3(p−1) + 2 = q − 1 ∈ D.

Now let n = 3p + r ≥ 1.
- r ∈ {1, 2}: there is no final run of 0's, and (i) says p has no digit 1, i.e. p = ⌊(n−1)/3⌋ ∈ D.
- r = 0: (i) and (ii) together say G(p), i.e. p − 1 = ⌊(n−1)/3⌋ ∈ D.

So n satisfies (i) and (ii) iff n ∈ P. ∎
