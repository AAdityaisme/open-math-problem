# OEIS A192744: Mathar's 2014 and 2015 recurrences

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Status: proved (Lean-checked, 2026-12-09).** Not announced anywhere. Honest weight: an elementary holonomic identity; the entry still calls both recurrences conjectures.

## Statement

A192744 (Clark Kimberling, 2011): "Constant term of the reduction by x^2->x+1 of the polynomial p(n,x)", p(0,x)=1, p(n,x)=x*p(n-1,x)+n!. The Formula section says, verbatim (https://oeis.org/A192744, fetched 2026-12-09):

> Conjecture: a(n) +(-n-2)*a(n-1) +2*(n-1)*a(n-2) +3*a(n-3) +(-n+2)*a(n-4)=0. - _R. J. Mathar_, May 04 2014
>
> Conjecture: (-n+2)*a(n) +(n^2-n-1)*a(n-1) +(-n^2+3*n-3)*a(n-2) -(n-1)^2*a(n-3) =0. - _R. J. Mathar_, Dec 16 2015

## Lean statements (`A192744.lean`)

`a n = (p n %ₘ (X^2 - X - 1)).coeff 0`, `p` built from the entry's recursion; `decide` confirms all 22 listed terms. `mathar2014 n` is the first recurrence at index n+4 and `mathar2015 n` the second at index n+3, so each holds for every index where all its terms exist (offset 0). Axioms: propext, Classical.choice, Quot.sound only.

## Openness checks (2026-12-09)

- History: last edit #16 (Dec 16 2015, Mathar's second recurrence, approved by Berselli); both lines still "Conjecture".
- Web search "A192744 Mathar conjecture recurrence … proof": only OEIS pages; no proof.
- Not in the Ekhad–Yang–Zeilberger Mathar paper (arXiv 1707.04654): that covers algebraic g.f.s and A192744 is not in its 37-sequence output.
