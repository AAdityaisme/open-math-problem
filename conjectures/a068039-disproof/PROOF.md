# A068039: Barker's empirical g.f. is false (first failure n = 36)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Let a(n) = #{S ⊆ {1..n} : ΣS ≡ 0 mod 18} and c(n,r) the count for residue r.
Splitting on whether n+1 ∈ S: c(n+1,r) = c(n,r) + c(n,(r-(n+1)) mod 18), c(0,r) = [r=0].
Running this 36 steps gives a(36) = 3,817,749,168.

Write P, Q for the entry's numerator (with its leading minus) and denominator; Q(0) = -1, so
G = P/Q is a power series. Let A = Σ a(n)xⁿ. Then (A - G)·Q = A·Q - P. Its coefficients
D(n) = Σ_{i+j=n} a(i) q_j - p_n are 0 for n = 0..35 and -20 at n = 36 (direct computation).
Since ord Q = 0, ord(A - G) = 36, so [xⁿ]G = a(n) for n ≤ 35 and
[x³⁶](A - G)·q_0 = -20, i.e. [x³⁶]G = a(36) - 20 = 3,817,749,148 ≠ a(36).

Independent recounts of a(36): the DP above; the Kitchloo–Pachter formula quoted in A068009
(18 | 36: (1/18) Σ_{d|18, d odd} φ(d) 2^{36/d}); a full meet-in-the-middle count over all 2³⁶
subsets (2¹⁸ × 2¹⁸ residue histograms); and Heinz's A068009 b-file, index 1448 = T(18,36)
= 3817749168 (index 1502 = T(18,37) = 7635497648 also matches the DP). See recount.py / recount.out.
The g.f. also differs at every n from 36 to 41 checked consecutively.
