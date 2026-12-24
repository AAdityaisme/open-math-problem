# A273098: a(2^k − 1) = 2^k for every k ≥ 3

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Notation: k ≥ 3, M = 2^k, N = M − 1, B(j) = C(N, j) for 0 ≤ j ≤ N. So 8 | M, and B(j) = B(N − j).
"m separates" means B(0), …, B(⌊N/2⌋) are pairwise incongruent mod m. We show that M separates and that no
m with 1 ≤ m < M does.

## 1. M separates (known)

IMO Shortlist 2008 N4: B(0), …, B(2^(k−1) − 1) are 1, 3, 5, …, 2^k − 1 mod 2^k in some order.
The Lean file proves this too, by the usual induction on k:
C(2n+1, 2j) ≡ (−1)^j C(n, j) and C(2n+1, 2j+1) ≡ −C(2n+1, 2j) (mod 2^(k+1)), where n + 1 = 2^k.

## 2. Even m < M does not separate

Every B(j) is odd. The first half of the row has M/2 entries, and there are only m/2 < M/2 odd residues mod m.

## 3. Odd m < M does not separate (the new part)

**Tools.** Let D be odd.

- **(F1)** M·B(j) = (j+1)·C(M, j+1). So D | j+1 implies D | B(j). By symmetry, D | M − j implies D | B(j).
- **(F2)** If p | C(M, Lx) and Lp is odd, then Lp | B(Lx − 1). (Same identity.)
- **(F3)** Kummer: if n mod p^t < r mod p^t, then p | C(n, r).
- **(P)** Let D | m and let Z ⊆ [0, N] with D | B(j) for every j in Z. If |Z| > 2m/D, then m does not separate.
  *Proof.* On Z the values lie in the m/D residue classes mod m that are multiples of D, so three indices share a class.
  Two of these three do not sum to N. Replace each index j > N/2 of that pair by N − j.
  This gives two different indices in the first half with congruent values.
- **(C)** For D ∤ M+1 put C_D = {Dh − 1} ∪ {M − Dh}, 1 ≤ h ≤ ⌊M/D⌋. By (F1), D | B(j) on C_D. The two parts are
  disjoint because D ∤ M+1, so |C_D| = 2⌊M/D⌋. Also, j ∈ C_D forces D | j+1 or D | M − j.

By (C), if D | m, m < M and D ∤ M+1, then |C_D| ≥ 2m/D. So **one extra index** j outside C_D with D | B(j) is enough for (P).

**Case 0: m | M+1.** Write M+1 = cm. Then c ≠ 1 because m < M, and c ≠ 2 because M+1 is odd, so M+1 ≥ 3m.
Use (P) with D = 1 and Z = [0, N]: M > 2m.

Otherwise there are a prime p and i ≥ 0 with L = p^i | M+1 and q = p^(i+1) | m, but q ∤ M+1.

**Case A: m + q ≤ M.** Then ⌊M/q⌋ ≥ m/q + 1, so |C_q| ≥ 2m/q + 2. Use (P) with D = q.

From here on M − m < q. Since L | M+1−m and 0 < M+1−m ≤ q, write M+1 = m + Lα. Here α ≠ p, because q ∤ M+1. So 1 ≤ α ≤ p−1.

**Case B: α < p−1.** Take D = q and j = L(p−1) − 1.
- M mod q = Lα − 1 < L(p−1) < q, so p | C(M, L(p−1)) by (F3), and q | B(j) by (F2).
- j ∉ C_q: q ∤ L(p−1), and M − j = m − L(p−1−α) with 0 < L(p−1−α) < q.

From here on α = p−1, so M+1 = m + L(p−1).

**Case C: pq | m.** Take D = pq and j = q − 1.
- M mod pq = L(p−1) − 1 < q, so p | C(M, q), and pq | B(q−1) by (F2).
- j ∉ C_pq: pq ∤ q, and pq | M − j = M+1−q would give q | M+1.

From here on m = qG with p ∤ G.

**Case D: G ∤ M+1.** Take D = m. By CRT choose 0 ≤ j < m with j ≡ −1 (mod q) and j ≡ M (mod G).
- By (F1), q | B(j) and G | B(j), so m | B(j).
- j ∉ C_m: m | j+1 would give G | (j+1) + (M−j) = M+1, and m | M−j would give q | M+1.

From here on G | M+1. Then G | L(p−1), so G | p−1. Write p−1 = Gw. Since G is odd, w is even, so 2G ≤ p−1.

**Case E1: i ≥ 1.** Write L = pP and take D = p. Let
- Z₁ = {px + p−1 : 0 ≤ x < P(pG+p−1) − 1}. Here p | j+1.
- Z₂ = {p(pPu + P(p−1) + s) + c : 0 ≤ u < G, 0 ≤ s < P, 0 ≤ c ≤ p−2}. Here j mod q ≥ L(p−1) > L(p−1) − 2 = N mod q,
  so p | B(j) by (F3).

Z₁ and Z₂ are disjoint (look mod p), and |Z₁| + |Z₂| = 2pPG + P(p−1−G) − 1. This exceeds 2m/p = 2pPG when P(p−1−G) ≥ 2.
Since p−1−G ≥ G ≥ 1, the only exception is P = 1, G = 1, p = 3. That gives M+1 = 9+6 = 15, but M is not 14.

**Case E2: i = 0, w ≥ 4.** Now m = pG and N = pG + p−3. The indices G−1 and p−2−G are different and both at most N/2.
- Mod p: by Lucas B(j) ≡ C(p−3, j) for j < p, and (G−1) + (p−2−G) = p−3, so the two values agree.
- Mod G: G divides G and p−1−G = G(w−1), so both values are 0 by (F1).

Since gcd(p, G) = 1, B(G−1) ≡ B(p−2−G) (mod m).

**Case E3: i = 0, w = 2.** Now p = 2G+1 and M+1 = pG + p−1 = G(2G+3).

*G has a prime factor ℓ ≠ 3.* Otherwise G = 3^s ≡ 1 or 3 (mod 8), and G(2G+3) ≡ 5 or 3 (mod 8). But M+1 ≡ 1 (mod 8).
(This uses k ≥ 3. At k = 2 the exception G = 1, p = 3 is real: a(3) = 3.)

Write G = Ac with A = ℓ^f, f ≥ 1, ℓ ∤ c. As ℓ ∤ 2c, choose 1 ≤ h < ℓ with 2ch ≡ −1 (mod ℓ). Take D = pℓ and j = ph − 1.
- ph = A·2ch + h ≡ A(ℓ−1) + h (mod Aℓ), and A(ℓ−1) + h < Aℓ since h < ℓ ≤ A.
- M+1 = A·c(2G+3), and ℓ ∤ c(2G+3) because ℓ ≠ 3. So M mod Aℓ ≤ A(ℓ−1) − 1.
- By (F3) ℓ | C(M, ph), so pℓ | B(ph−1) by (F2).
- j ∉ C_pℓ: ℓ ∤ h, so pℓ ∤ ph. And p ∤ M+1 = pG + p−1, so p ∤ M+1−ph = M − j. Also pℓ ∤ M+1.

All cases are covered, so no odd m < M separates. With sections 1 and 2, a(2^k − 1) = 2^k. ∎

The smallest E3 example is k = 6, m = 55: p = 11, G = ℓ = 5, h = 2.
