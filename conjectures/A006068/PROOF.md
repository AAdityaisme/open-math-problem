# Proof of Kurkov's recurrence for A006068

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Let G(x) = x XOR ⌊x/2⌋ (Gray code) and g its inverse (A006068). Recursively g(0) = 0, g(n) = n XOR g(⌊n/2⌋); then g(n)/2 = g(n/2) by induction, so G(g(n)) = g(n) XOR g(⌊n/2⌋) = n. G is injective (g(G(m)) = m by the same induction), so g is the unique inverse.

**g is XOR-linear.** g(a XOR b) = g(a) XOR g(b), by strong induction on a, since ⌊(a XOR b)/2⌋ = ⌊a/2⌋ XOR ⌊b/2⌋. Also x < 2^k implies g(x) < 2^k.

**n = 1.** A063946(1) = 1, A053645(1) = 0, so the right side is g(0) + 1 = 1 = g(1).

**n ≥ 2.** Write k = ⌊log₂ n⌋ ≥ 1, n = 2^k XOR r with r < 2^k, h = 2^(k-1). Then A063946(n) = 2^k XOR m with m = r XOR h < 2^k, so A053645(A063946(n)) = m and A053644(n) = 2^k. Also g(2^k) = 2^k XOR g(h). By linearity

g(n) = g(2^k) XOR g(r) = 2^k XOR (g(h) XOR g(r)) = 2^k XOR g(m) = g(m) + 2^k,

the last step because g(m) < 2^k, so XOR with 2^k is addition. ∎
