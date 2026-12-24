# kimb-reductions-indirect: RESULT (2026-12-22)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Verdict: 4 settled (A192313, A192337, A192345, A192374), 2 already settled by others (A192245, A192339).**
Proof: `PROOF.md`. Lean: `KimbReductionsIndirect.lean` = `/Users/aadi/code/conjectures-lean/Conj/KimbReductionsIndirect.lean`.

| Entry | Family | Barker 2012 "Empirical G.f." (verbatim) | Status |
|---|---|---|---|
| A192245 | reduction of the sequence T(n) | `x^2*(3-3*x+2*x^2)/(1-x)/(1-x-x^2)^3` | already settled: Wiktorowicz 2026 PDF on the entry (a192245.pdf), and Theorem A of his A192232 note |
| A192313 | A157751 polys, const term, c=1 | `x*(x+1)*(x^2-3*x+1)/(x^4+6*x^3+x^2-4*x+1)` | **settled here** |
| A192337 | A157751 polys, x-coeff, c=1 | `-x^2*(x^2+x-1)/(x^4+6*x^3+x^2-4*x+1)` | **settled here** |
| A192339 | A157751 polys, x-coeff, c=2 | `-x^2*(x+1)*(2*x-1)/((x^2+2*x-1)*(4*x^2+2*x-1))` | already settled: Shreyas Samir Kolte, github.com/highphysicist/oeis-A192338-A192339-proof (Lean, 2026-11-23; file opened: defines A157751 via x↦−x reflection, proves the order-4 recurrence) |
| A192345 | A162516 polys (page says "A161516", a typo), x-coeff | `x^2*(3*x^2+1)/(9*x^4+6*x^3-10*x^2-2*x+1)` | **settled here** |
| A192374 | A162517 polys, x-coeff | `2*x^2/(9*x^4+6*x^3-10*x^2-2*x+1)` | **settled here** |

## The five checks (for the 4 settled here)
- [x] **1. Published as conjectured.** Each entry's FORMULA line reads "Empirical G.f.: … [_Colin Barker_, Nov 13 2012]"
  (A192374: Nov 23 2012). https://oeis.org/A192313, /A192337, /A192345, /A192374 (JSON+text saved in
  `/Users/aadi/code/conjectures-scratch/kimb-reductions-indirect/oeis/`, fetched 2026-12-22 05:20 UTC).
- [x] **2. Open today** (queries in `openness.log`, 2026-12-22 UTC):
  * OEIS pages: no links at all (no b-file, no PDF), no other formula; history dates are only Jun 2011 (creation) and Nov 2012 (Barker).
    Parents: A157751 / A162516 / A162517 links are b-files, Greubel programs, and two J. Number Theory papers on A161516
    (q-series, unrelated). Wiktorowicz's A192232 PDF, opened in full: Theorem A covers reductions of *sequences* b(k)
    polynomial in k (its table lists 21 entries, A192068–A192312); it does not cover polynomial families like ours.
  * trureturing mirror, `dev` FETCH_HEAD 6b4749660 (2026-12-22 12:59 +0800), `git grep` Problems/Blueprint: 0 for all
    6 entries and for A157751/A162516/A162517.
  * Left to Solve: untruncated statements/proofs/reductions/evidence/research listings (sibling lane, 04:44 UTC today):
    0 files for our 4. (The neighbours A192338, A192344, A192373 are proved there: same families, different entries.)
    `gh search issues --include-prs` on LtS, formal-conjectures, formal-papers-2026: nothing. cdev9/oeis-proof-notes:
    repo not searchable (does not exist or private).
  * All GitHub: `gh search code/prs/repos` per A-number: only jOEIS, LODA, OEIS-Spider term dumps, number coincidences,
    and the Kolte repo (A192339 only). snapss-dev/discoveries @044a89a: 0 hits. Web search ×2: nothing.
- [x] **3. Whole statement.** Each g.f. is proved as an identity of formal power series over ℚ, all n.
- [x] **4. Lean.** `slot.sh lean lake env lean Conj/KimbReductionsIndirect.lean`: 0 errors, 41 s. No `sorry`, no
  `native_decide`; all 10 `#print axioms` (4 `gf`, 4 `data`, `P_binet`, `Q_binet`) = [propext, Classical.choice, Quot.sound].
- [x] **5. Statement match.**

| OEIS text | Lean |
|---|---|
| "n-th polynomial at A157751": p(n,x) = (x+1)p(n−1,x) + p(n−1,−x), p(0)=1 (Mathematica in A192313) | `A157751.F` with `(F n).comp (-X)`, literally |
| P(n,x) = ((x+d)^n+(x−d)^n)/2, d=√(x+4) (A192344 Mathematica) | `A192345.P` by recurrence + `P_binet`: 2·P(n)(x) = (x+d)^n+(x−d)^n whenever d²=x+4, any comm. ring |
| p(n,x) = ((x+d)^n−(x−d)^n)/(2d) (A192374 Comments) | `A192374.Q` by recurrence + `Q_binet`: 2d·Q(n)(x) = (x+d)^n−(x−d)^n |
| "reduction … by x^2->x+1" (A192232) | `red 1 f = f %ₘ (X^2 − X − C 1)` (sibling's definition) |
| offset 1; Mathematica reads Part[t,n] = p(n−1) (A192313/37/45), p(n) (A192374) | `a n := (red 1 (F (n-1))).coeff 0` etc.; `data` theorems reproduce all 20/20/26/25 published terms by `decide +kernel` |
| "G.f.: N/D", series Σ_{n≥1} a(n)xⁿ | `PowerSeries.mk (fun n => if n = 0 then 0 else a n) = N * D⁻¹` over ℚ, N and D copied verbatim |

## Numerics
`verify.py 400`: literal definitions (A157751 via x↦−x, Binet via binomial expansion, reduction by repeated
x^k→x^(k−1)+c·x^(k−2)) match all published terms and Barker's series through n = 400 for all 5 open-or-Kolte entries.

## Honest scope
The method is routine (ring map to Z[φ] + Cayley–Hamilton); LtS already holds proofs for the sibling entries
A192338/A192344/A192373 of the same families. These four were simply never written up. Not posted anywhere.
