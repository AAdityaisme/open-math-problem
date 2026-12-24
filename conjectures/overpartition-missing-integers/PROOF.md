# Proof: M_k(4N) ≡ M_k(N) (mod 32 / 128), arXiv 2612.30858, Conjecture in §6

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Claim** (Kalita–Saikia, arXiv:2612.30858 v1, final section). Let k, N ≥ 1.
(i) If k ≡ 1 (mod 4) and N ≡ 3, 5 (mod 8), then M_k(4N) ≡ M_k(N) (mod 32).
(ii) If k ≡ 4 (mod 8) and N ≡ 5 (mod 8), then M_k(4N) ≡ M_k(N) (mod 128).

Here M_k(n) is the (even − odd) count of k-tuples of overpartitions of total size n, by total number of
missing integers, and Σ M_k(n) qⁿ = ((−3q;q)_∞/(−q;q)_∞)^k (the paper's eq. (1.2), from Bhoria–Eyyunni–Santra at w = −1).

## Notation
All series are in ℤ[[q]]. f ≡ g (mod 2^e) means coefficientwise.
- T = Σ_{n≥1} q^{n²}, A = Σ_{n≥1} (−1)ⁿ q^{n²}, so φ(−q) = 1 + 2A.
- λ_j = q^j/(1 − q^j), B = Σ_j λ_j = Σ d(n) qⁿ, V = Σ_{i<j} λ_iλ_j.
- t_m(n) = #{(a_1,…,a_m) ∈ ℤ_{≥1}^m : Σ a_i² = n}, so [qⁿ]T^m = t_m(n) and [qⁿ]A^m = (−1)ⁿ t_m(n).
- o_4(n) = #{(a,b,c,d) all odd, ≥ 1 : a²+b²+c²+d² = n}.
- ρ_e(n) = #{(x,y) ∈ ℤ_{≥1}² : x² + e y² = n}.
- For a fixed N, δf := [q^{4N}]f − [q^N]f.

## Step 1. The generating function has the shape (1+2A)(1+4B+16V+64R)
1 + 3qⁿ = (1 − qⁿ)(1 + 4λ_n) and (−q;q)_∞ = Π(1−q^{2n})/(1−qⁿ), so
(−3q;q)_∞/(−q;q)_∞ = Π_n (1−qⁿ)/(1+qⁿ) · Π_n (1 + 4λ_n) = φ(−q) · Π_n(1 + 4λ_n)
(Gauss: Π(1−qⁿ)/(1+qⁿ) = φ(−q)). Expanding the product by the number of factors,
Π(1+4λ_n) = 1 + 4B + 16V + 64R with R ∈ ℤ[[q]].

## Step 2. Two binomial expansions (checked in Lean as ring identities: `alg1`, `alg2`)
For D = (1+2A)(1+4B+16V+64R) and t ≥ 0:
- D^{1+4t} ≡ 1 + 2A + 4B + 8AB + 16V + 8t(A + A² + 2A³ + 2A⁴ + 2B) (mod 32),
- D^{4+8t} ≡ 1 + 8A + 24A² + 32A³ + 16A⁴ + 16B + 64V + 96B² + 16t(A + 7A² + 4A³ + 6A⁴ + 2B + 4B²) (mod 128).

## Step 3. Arithmetic facts, for N odd and not a square
(N ≡ 3, 5 mod 8 is never a square, since odd squares are ≡ 1 mod 8.)

**(F1)** t_1(N) = t_1(4N) = 0.

**(F2)** t_2(4N) = t_2(N), t_3(4N) = t_3(N). In a sum of m ≤ 3 squares equal to 4N ≡ 4 (mod 8), the number of odd terms is ≡ 0 (mod 4) (odd squares are 1 mod 8, even squares 0 or 4), so all terms are even; halve them.

**(F3)** t_4(4N) = t_4(N) + o_4(4N): same argument, and with four terms the odd count is 0 or 4.

**(F4)** o_4(4N) = 2t_4(N) + 4t_3(N) + 3t_2(N) + t_1(N) (Jacobi pairing). Let R(n) = {x ∈ ℤ⁴ : Σx_i² = n} and r(n) = |R(n)|.
Counting by sign and position of zero coordinates, r(N) = 16t_4 + 32t_3 + 24t_2 + 8t_1 (at N), and the
all-odd vectors in R(4N) number 16·o_4(4N). The map M(a,b,c,d) = ((a+b)/2, (a−b)/2, (c+d)/2, (c−d)/2) halves Σx²
and has inverse (u,v,w,z) ↦ (u+v, u−v, w+z, w−z). So:
 - M is a bijection from the all-odd vectors of R(4N) to {y ∈ R(2N) : y_1 ≢ y_2, y_3 ≢ y_4 (mod 2)};
 - M is a bijection from {y ∈ R(2N) : y_1 ≡ y_2, y_3 ≡ y_4} to R(N).
Since 2N ≡ 2 (mod 4), every y ∈ R(2N) has exactly two odd coordinates. Coordinate permutations show each
of the 6 position pairs occurs equally often, say c times. The first set is 4 of the patterns (4c). The second set is
the patterns {1,2} and {3,4} (2c). So 16·o_4(4N) = 4c = 2r(N), which gives (F4).

**(F5)** t_2(N) and t_4(N) are even: the swaps (a,b) ↦ (b,a) and (a,b,c,d) ↦ (c,d,a,b) are involutions whose fixed
points would give 2a² = N or 2(a²+b²) = N, which is impossible for odd N. By (F4), o_4(4N) ≡ t_2(N) ≡ 0 (mod 2).

**(F6)** d(4N) = 3d(N), σ(4N) = 7σ(N), d(N) is even (N is not a square), and σ(N) ≡ d(N) (mod 2) (every divisor is odd).

**(F7)** d(n) is odd iff n is a square, so B = T + 2C and B² ≡ T² (mod 4). With (F2), δ(B²) ≡ δ(T²) = 0 (mod 4).

**(F8)** 2V = B² − Σ_jλ_j², and [qⁿ]Σ_jλ_j² = Σ_{j|n}(n/j − 1) = σ(n) − d(n). By (F6), δ(Σλ_j²) = 6σ(N) − 2d(N) ≡ 0
(mod 4), so with (F7), 2δV ≡ 0 (mod 4): **δV is even.**

**(F9) Two involution lemmas** (Zagier's windmill and a variant; both maps are Lean-checked):
 - (Z) If m ≡ 1 (mod 4) is not a square, then ρ_4(m) ≡ d(m)/2 (mod 2). On S = {(x,y,z) ≥ 1 : x² + 4yz = m}, the swap
   y ↔ z has ρ_4(m) fixed points. Zagier's involution (x+2z, z, y−x−z) if x < y−z; (2y−x, y, x−y+z) if y−z < x < 2y;
   (x−2y, x−y+z, y) if x > 2y has as fixed points exactly x = y, i.e. the factorisations m = x(x+4z), one per divisor
   x < √m (x ≡ m/x mod 4 automatically). Two involutions on one finite set have fixed-point counts of equal parity.
 - (J) If m ≡ 3 (mod 8), then ρ_2(m) ≡ d(m)/2 (mod 2). Same argument on {(x,y,z) ≥ 1 : x² + 2yz = m} with the five-piece
   map in `C.lean` (`jac`), whose fixed points are x = y, i.e. m = x(x + 2z), one per divisor x < √m.

**(F10) δ(AB) ≡ d(N) (mod 4) for N ≡ 3, 5 (mod 8).** [qⁿ]AB = Σ_{b≥1}(−1)^b d(n − b²) (with d(0) = 0). Split [q^{4N}]AB by the parity of b.
 - b odd: 4N − b² ≡ 3 (mod 8), so it is not a square and d(4N−b²) = 2·dl, with dl ≡ ρ_2(4N−b²) (mod 2) by (J). Then
   Σ_{b odd} ρ_2(4N−b²) = #{(b,x,y) : b² + x² + 2y² = 4N, b odd}, and x is forced odd. The swap b ↔ x pairs these up,
   with fixed points b = x, i.e. odd solutions of b² + y² = 2N, which again pair up (b = y would make N a square). So the odd-b part is ≡ 0 (mod 4).
 - b = 2c: compare (−1)^c d(N − c²) in [q^N]AB with d(4(N − c²)). If c is even, m = N − c² is odd, and the difference is
   3d(m) − d(m) = 2d(m) ≡ 2·[m is a square] (mod 4). If c is odd, then m ≡ N−1 (mod 8). For N ≡ 5, m = 4u with u odd:
   d(16u) + d(4u) = 8d(u) ≡ 0. For N ≡ 3, m = 2u with u odd: d(8u) + d(2u) = 6d(u) ≡ 2·[u is a square] (mod 4).
 Hence δ(AB) ≡ 2·#{c even, a ≥ 1 : c² + a² = N} + 2·[N≡3]·#{c odd, y ≥ 1 : c² + 2y² = N} (mod 4).
 For N ≡ 5 this is 2ρ_4(N) (N ≡ 1 mod 4 forces a odd). For N ≡ 3, the first set is empty (a sum of an even and an odd square is ≡ 1 mod 4),
 and the second is ρ_2(N). By (Z)/(J), 2ρ ≡ d(N) (mod 4).

**(F11)** For N ≡ 1 (mod 4): t_2(N) = 2ρ_4(N) (exactly one of a, b is even).

## Step 4. Case (i): k = 1 + 4t, N ≡ 3, 5 (mod 8)
At index N (odd) [q^N]A^m = −t_m(N); at 4N it is +t_m(4N). Hence δA = 0 (F1), δA² = 2t_2(N), δA³ = 2t_3(N),
δA⁴ = 2t_4(N) + o_4(4N) (F2, F3), δB = 2d(N) (F6). By Step 2,
δ(D^k) ≡ 8d + 8δ(AB) + 16δV + 16t·t_2 + 32t·t_3 + 16t(2t_4 + o_4) + 32t·d (mod 32)
 ≡ 8(d + δ(AB)) + 16δV + 16t·t_2 + 16t·o_4 (mod 32).
δV, t_2, and o_4 are even (F8, F5), and d + δ(AB) ≡ 2d ≡ 0 (mod 4) (F10, F6). So δ(D^k) ≡ 0 (mod 32). ∎(i)

## Step 5. Case (ii): k = 4 + 8t, N ≡ 5 (mod 8)
Now δA⁴ = 2t_4 + o_4 = 4t_4 + 4t_3 + 3t_2 by (F4). Step 2 gives
δ(D^k) ≡ 96t_2 + 128t_3 + 64t_4 + 32d + 64δV + 96δ(B²) + 16t(32t_2 + 32t_3 + 24t_4 + 4d + 4δ(B²)) (mod 128).
t_4 is even (F5), δV is even (F8), 4 | δ(B²) (F7), and d is even. So every term except 96t_2 + 32d vanishes mod 128, and
96t_2 + 32d = 32(6ρ_4(N) + d(N)) by (F11). By (Z), 2ρ_4 ≡ d (mod 4), so 6ρ_4 + d ≡ 2ρ_4 + d ≡ 2d ≡ 0 (mod 4). ∎(ii)

## Checks
- `w2/steps.py` (scratch) asserts each of F5–F11 numerically for N < 701; `w/main.py` checks the claim itself for k ≤ 60, N ≤ 250
  (no failure; mod 64 / mod 256 fail for 23 of the k, so the moduli are sharp in general).
- Lean status: see RESULT.md.
