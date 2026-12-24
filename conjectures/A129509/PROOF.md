# Proof of Arndt's continued fraction for A129509

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Work in ℚ[[q]]. Let φ(G) = 1 + q/(1 + q²/G), defined for G with nonzero constant term; φ(G) has constant term 1.

**Contraction.** For such G, G': φ(G) − φ(G') = q(1+q²/G)⁻¹(1+q²/G')⁻¹ · q²(G − G')/(GG'). So if q^N | G − G' then q^(N+3) | φ(G) − φ(G'); in particular q^(N+1) divides it. Hence the iterates φ^N(T) from any admissible tail T form a Cauchy sequence that converges to the unique fixed point G* of φ, and q^N | φ^N(T) − G*.

**The fixed point.** G = φ(G) ⇔ (G − 1)(G + q²) = qG. Put A = 1 + q − G* (constant term 0). Substituting G* = 1 + q − A and expanding gives A(1 + q + q² − A) = q³. Also from the fixed-point equation, q²(1 − 1/G*) = 1 + q − G* = A.

**Identify A with the g.f.** With P = 1 + q + q², S := P − 2A has constant term 1 and S² = P² − 4A(P − A) = P² − 4q³ = 1 + 2q + 3q² − 2q³ + q⁴ = D. Square roots of D with constant term 1 are unique ((S−S')(S+S') = 0 and S+S' has constant term 2, in an integral domain). So A = (P − √D)/2, the entry's g.f.

**Conclusion.** q²(1 − 1/φ^N(T)) − A = q²(1/G* − 1/φ^N(T)) = q² (φ^N(T) − G*)/(G* φ^N(T)), which is divisible by q^(N+2). So the depth-N truncation agrees with the g.f. in all coefficients below N (in fact below N+2). ∎
