# kimb-reductions-explicit: RESULT (2026-12-22)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Status: settled.** All 13 of Colin Barker's 2012 "Empirical G.f." conjectures below are proved, on paper
(`PROOF.md`) and in Lean 4 (`KimbReductionsExplicit.lean`: no `sorry`, no `native_decide`, axioms only
propext, Classical.choice, Quot.sound).
**New: 12. Already settled before us: 1 (A192355).** None of the 13 is deep: one Cayley–Hamilton argument
covers all of them, the same mechanism as LtS's merged A192348 proof.

| Entry | c | Claimed g.f. (verbatim) | Lean | b-file match | Novelty |
|---|---|---|---|---|---|
| A192232 | 1 | `-x*(x^2+x-1)/(x^4+x^3-3*x^2-x+1)` | `A192232.gf` | 1000/1000 | new |
| A192235 | 1 | `x^2*(3-x)*(1+x)/(1-2*x-2*x^2-2*x^3+x^4)` | `A192235.gf` | 1000/1000 | new |
| A192352 | 1 | `-x*(x^3-x^2-2*x+1)/((x^2-3*x+1)*(x^2-x-1))` | `A192352.gf` | 30/30 | new |
| A192353 | 1 | `x*(x^3-4*x^2-2*x+1)/((x^2+3*x+1)*(5*x^2-5*x+1))` | `A192353.gf` | 27/27 | new |
| A192354 | 1 | `x^2*(3*x^2-x+1)/((x^2+3*x+1)*(5*x^2-5*x+1))` | `A192354.gf` | 26/26 | new |
| A192355 | 2 | `x*(2*x^3-5*x^2-2*x+1)/((x-1)*(3*x+1)*(4*x-1))` | `A192355.gf` | 1000/1000 | **already settled**: Greubel's 2018 entry comment derives a(n) = (4ⁿ⁻¹+2(−3)ⁿ⁻¹+2)/6 (n ≥ 2), which gives the g.f. |
| A192465 | 2 | `-x*(3*x-1)*(8*x^2-3)/((x-1)*(x+1)*(2*x-1)*(4*x-1))` | `A192465.gf` | 24/24 | new |
| A192468 | 3 | `-x*(81*x^4-87*x^3-x^2+20*x-4)/((x-1)*(3*x^2+x-1)*(9*x^2-7*x+1))` | `A192468.gf` | 22/22 | new |
| A192469 | 3 | `-2*x*(x-1)*(3*x-1)/((3*x^2+x-1)*(9*x^2-7*x+1))` | `A192469.gf` | 22/22 | new |
| A192471 | 1 | `-x*(2*x-1)*(x^3-3*x^2-x+2)/((x-1)*(x^2-3*x+1)*(x^2+x-1))` | `A192471.gf` | 28/28 | new |
| A192472 | 1 | `-x*(3*x^4-8*x^3-x^2+8*x-3)/((x-1)*(x^2-3*x+1)*(x^2+x-1))` | `A192472.gf` | 28/28 | new |
| A192474 | 1 | `-x*(2*x^4-2*x^3-9*x^2+11*x-3)/((x-1)*(x^2-3*x+1)*(x^2+x-1))` | `A192474.gf` | 29/29 | new |
| A192475 | 1 | `-x*(x^3-3*x^2-3*x+2)/((x^2-3*x+1)*(x^2+x-1))` | `A192475.gf` | 28/28 | new (Najafi's 2014 a(n) = F(2n)+F(n+1) is unproved on the page but trivially implies it) |

## The 5 checks

1. **Live OEIS text** (JSON fetched 2026-12-22 04:25 UTC, `oeis/`): every g.f. is still tagged "Empirical".
   The only derivation on any page is Greubel's on A192355.
2. **Openness**, 2026-12-22 UTC:
   * **trureturing mirror:** FETCH_HEAD 511b6b9 (2026-12-22 11:47 +0800), `git grep` per A-number: 0 hits for
     all 13.
   * **Left to Solve:**
     * The live `statements/` (51,430 files), `proofs/` (79,994), `reductions/` (40,242), `evidence/` and
       `research/` trees, untruncated, 04:44 UTC: 0 files for any of the 13. The neighbours A192344–51,
       A192357/8, A192466 and A192473 are proved there.
     * `gh search issues --include-prs` per `a1922xx`, 04:20 UTC: nothing, except #207578 for A192232.
     * #207578 is an open *review* of the merged A192348 proof (PR #31429). It cites the A192232 intro. It
       is not about any of our 13, so nothing was dropped.
   * **GitHub code and PR search:** only jOEIS and LODA programs that compute the terms; the PR hits are
     unrelated repos. The lowercase code query for `a192471` hit the rate limit; its uppercase query was clean.
3. **Whole statement:** each Lean `gf` is the full conjectured identity
   Σ_{n≥1} a(n)xⁿ = N(x)·D(x)⁻¹ over ℚ⟦x⟧, N and D copied mechanically from the OEIS text by `gen.py`.
4. **Lean:** `lake env lean Conj/KimbReductionsExplicit.lean`: 0 errors, 2 min 40 s with the full b-files. All 26 `#print axioms`
   (13 `gf` and 13 `bfile`) give `[propext, Classical.choice, Quot.sound]`.
5. **Side-by-side** (below).

## Side-by-side: source vs Lean

* **Reduction.** Source: "Constant term / Coefficient of x in the reduction ... by x^2 -> x+c", where
  A192232 defines the reduction as "replace x^2 by x+c until degree < 2". Lean: `red c f := f %ₘ (X^2 - X - C c)`,
  then `.coeff 0` or `.coeff 1`. Repeated substitution changes f by multiples of the monic x² − x − c and ends
  at degree < 2, so the result is the remainder.
* **Fibonacci polynomials** (A192232). Source: "n-th Fibonacci polynomial", Mathematica `Fibonacci[n, x]`.
  Lean: `p 0 = 0, p 1 = 1, p (n+2) = X * p (n+1) + p n`, the standard definition; offset 1, a n = coefficient
  of p n.
* **Chebyshev U** (A192235). Source: "n-th 2nd-kind Chebyshev polynomial". Lean: Mathlib's
  `Polynomial.Chebyshev.U ℤ n`, offset 1.
* **Half-sums** (A192352–A192355). Source: p(n,x) = (1/2)((x+k)^n + (x−k)^n), and the Mathematica table
  starts at n = 0 with offset 1, so a(n) uses p(n−1). Lean: `p` by its two-term recurrence, with
  `two_mul_p : 2 * p n = (X + k)^n + (X - k)^n` proved, and `a n := ... p (n - 1)`.
* **Trinomials** (A192465–A192475). Source: p(n,x) = 1 + x^i + x^j as named in each entry. Lean:
  `p n := 1 + X ^ i + X ^ j`, verbatim; offset 1, a n uses p n.
* **G.f.** Source: "Empirical G.f.: N/D". Lean:
  `PowerSeries.mk (fun n => if n = 0 then 0 else a n) = N * D⁻¹` in ℚ⟦X⟧. Same form as LtS's A192348 statement.
* **Data.** `bfile : (List.range m).map (fun n => a (n+1)) = [b-file values]`, by `decide +kernel` (`a` is
  rewritten to its computable pair form by the proved `a_eq`).

## Files

* This folder:
  * `PROOF.md`: the paper proof.
  * `KimbReductionsExplicit.lean`: a copy of `/Users/aadi/code/conjectures-lean/Conj/KimbReductionsExplicit.lean`.
* `/Users/aadi/code/conjectures-scratch/kimb-reductions-explicit/`:
  * (`gen.py`, `verify.py`, `charpoly.py` also copied here; they read `claims.txt`, `oeis/`, `bfiles/` from the scratch folder.)
* `verify.py`: exact check against data, the full b-files and the g.f. to n = 2000. All True.
  * `charpoly.py`: state-matrix characteristic polynomials vs the claimed denominators.
  * `gen.py`: writes the Lean file.
  * Search logs: `lts_*.txt`, `tru_*.txt`, `gh_search.txt`, `pr207578.json`.
  * `oeis/`, `bfiles/`: the fetched OEIS JSON and b-files.
