# OEIS A129509: Arndt's 2013 continued-fraction generating function

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Status: proved (Lean-checked, 2026-12-09).** Not announced anywhere.

## Statement

A129509 is defined by its g.f. (1 + x + x² − √(1 + 2x + 3x² − 2x³ + x⁴))/2 (Name line; the square root is the power series with constant term 1, as in the entry's PARI code). The Formula section says, verbatim (https://oeis.org/A129509, fetched 2026-12-09):

> Conjecture: g.f.: q^2*(1 - 1/G(0)) where G(k) = 1 + q/(1 + q^2 / G(k+1) ). [_Joerg Arndt_, Jul 17 2013]

## Lean statement (`A129509.lean`)

`cf G = 1 + X * (1 + X^2 * G⁻¹)⁻¹` is one level of G(k) = 1 + q/(1 + q²/G(k+1)). Cutting the infinite fraction at depth N with any tail T (constant term ≠ 0) is `cf^[N] T`.

```lean
theorem arndt (S : ℚ⟦X⟧) (hS0 : constantCoeff S = 1) (hS : S ^ 2 = D)
    (T : ℚ⟦X⟧) (hT : constantCoeff T ≠ 0) (N n : ℕ) (hn : n < N) :
    coeff n (X ^ 2 * (1 - (cf^[N] T)⁻¹)) = coeff n (C (1 / 2 : ℚ) * (P - S))
```

So every depth-N truncation agrees with the g.f. through degree N−1: the continued fraction converges formally to the g.f., whatever tail is used. `S` is the entry's square root: the file proves one exists (`sqrt_exists`) and it is unique (`sqrt_unique`). `data` checks, from the g.f. itself, that the first 20 listed terms are right.

## Openness checks (2026-12-09)

- OEIS entry and history: the line is still "Conjecture"; later edits (Somos 2014: another continued fraction with "convergence is one power series term per iteration", stated without proof) do not prove Arndt's.
- Web search "A129509 continued fraction Arndt conjecture … proof": nothing relevant (only Han–Hu's Thue–Morse continued fractions over F₂).
- Not in the Ekhad–Yang–Zeilberger Mathar paper (different author, and not in its 37-sequence list).
