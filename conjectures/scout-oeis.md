# Scout: OEIS lane

Updated: 2026-12-09 (final shortlist; replaces draft 1)

Scratch: `~/code/conjectures-scratch/oeis/`. Entry texts fetched 2026-12-08 ~23:50 PT (`internal/`, cleaned in `internal_clean/`, JSON search pages in `cache/`). `python3 verify_top15.py` re-run 2026-12-09: all 15 original leads print True / match. New checks this session: `work/stacks.py` (A001523/A342528 g.f., n ≤ 40), `work/a370724.py` (Fibonacci-word circulants). Papers fetched to `web/`.

**Weight warning.** Many OEIS "conjectures" are mechanical fits (Mathar, Barker, Kurkov fitting a g.f. or recurrence to terms). They pass README rules 1-2 but a reader may not count them as conjectures in the spirit of the goal. Each item carries a weight: **light** (mechanical fit, routine proof), **medium** (needs a real argument), **heavy** (someone would cite it). If the bar is "would a mathematician care", start at #6, #10, #11 and #12.

**Openness method.** For each: the entry text as of 2026-12-08 still says "Conjecture" and contains no proof comment (grepped for prov/proof/theorem/"is true"); one web search per lead on 2026-12-09 (results noted). An OEIS history check (`/A______/history`) was NOT done for any item; do it before claiming.

## Ranked shortlist (by chance of a full machine-checked resolution)

| # | Entry | Statement (who, when) | Route | Weight |
|---|---|---|---|---|
| 1 | [A006068](https://oeis.org/A006068) | a(n) = a(A053645(A063946(n))) + A053644(n), n>0 (Kurkov, 2023-09-09) | Lean, bit lemma | light |
| 2 | [A192752](https://oeis.org/A192752) | g.f. (1+5x-2x²)/((x-1)(x²+x-1)) (Mathar, 2014-05-04) | Lean, linear recurrence | light |
| 3 | [A129509](https://oeis.org/A129509) | g.f. q²(1-1/G(0)), G(k)=1+q/(1+q²/G(k+1)) (Arndt, 2013-07-17) | continued fraction = root of the quadratic; Lean PowerSeries | light |
| 4 | [A063250](https://oeis.org/A063250) | conjectured g.f. 1/(1-x)·Σ_j x^(2^j) - (1-x^(2^j))Σ_k x^(2^j(2^k-1)) (Kurkov, 2019-09-29) | use Wu's "leftmost 0" description; Walnut base 2 or Lean | light |
| 5 | [A192744](https://oeis.org/A192744) | two holonomic recurrences (Mathar, 2014) for the constant term of p(n,x) reduced by x²→x+1 | closure of P-recursive sequences; Lean induction | light |
| 6 | [A339950](https://oeis.org/A339950) | a(n) = A189378(n-1)+1 for n≥2 (Reble, 2021-04-06) | Walnut, Fibonacci base | medium |
| 7 | [A371798](https://oeis.org/A371798) | algebraic g.f. with sqrt(1-4x) (Spezia, 2024-12-27, from Elizalde et al. p.13) | kernel method / Riordan; check Elizalde et al. first | light-medium |
| 8 | [A255673](https://oeis.org/A255673) | two binomial-sum formulas for A = 1 + xA³ + x²A⁶ (Kruchinin, 2013) | Lagrange inversion | medium |
| 9 | [A390208](https://oeis.org/A390208) | g.f. (1/3)(∏1/(1-x^j)³ - ∏1/(1-x^{3j})) | roots-of-unity filter on colour sum; Lean PowerSeries | medium |
| 10 | [A001523](https://oeis.org/A001523) / [A342528](https://oeis.org/A342528) | a(n)-a(n-1) = A342528(n-1), n≥2 (Chaz Reid, 2026-11-26) | q-series identity or bijection | medium-heavy |
| 11 | [A293076](https://oeis.org/A293076) family (guide in [A294532](https://oeis.org/A294532)) | a(n)/a(n-1) → golden ratio for every sequence in the guide (Kimberling, 2017) | elementary analysis, one argument for the whole guide | medium |
| 12 | [A370724](https://oeis.org/A370724) | a(L(n)) = ±L(n-2) (Shallit, 2024-02); the a(F(n)) half looks settled | Walnut + Reutenauer–Shallit Cor. 4.2 | medium |
| 13 | [A049980](https://oeis.org/A049980) | floor-sum divisor formula (Hadjicostas, 2019-09-27) | elementary; Lean | medium |
| 14 | [A071304](https://oeis.org/A071304) | a(n+1) = a(n)·b(n+1), b = #{x∈F₅ⁿ⁺¹: Σxᵢ²=1} (Hadjicostas, 2019-12-20) | orbit-stabilizer | medium (classical) |
| 15 | [A005994](https://oeis.org/A005994) / [A203286](https://oeis.org/A203286) | a(n)+a(n+1) = A203286(n+1) (Mathar 2025), needs A203286's empirical g.f. (Barker 2018) | transfer matrix for A203286, then g.f. algebra | medium |

Reserves (dropped from the 15): A125790 row g.f. (Kurkov 2025, medium); A165372 a(n)=64n-104 (Barker 2018; brute force only reached n=4, needs a transfer-matrix proof); A215066 periodicity mod k (Bala 2021, heavy).

## Notes per candidate

**1. A006068.** Proof sketch found 2026-12-09. With g the inverse Gray code and n = 2^k + r (r < 2^k): g(n) = 2^k + (2^k - 1 - g(r)), since every lower prefix parity flips. Kurkov's m = r XOR 2^(k-1). Both cases (r below or above 2^(k-1)) give g(m) = 2^k - 1 - g(r), so g(n) = g(m) + 2^k. Five lines; Lean via `Nat.testBit` lemmas. Web search: no proof found. Checked n ≤ 10000.

**2-5.** Mechanical; proof is algebra plus induction. Each is a half-day Lean job. No web hits.

**6. A339950.** Entry (rev #33, 2025-01-18) still says "Conjecture". [Schaeffer–Shallit–Zorcic, arXiv:2402.08331 §8](https://arxiv.org/abs/2402.08331) prove A189378 is the set of k whose (k+1)-sections of the Fibonacci word avoid 000 and 111. [Joshi–Rust, arXiv:2501.05830 Remark 3.13](https://arxiv.org/abs/2501.05830) say a Walnut DFA "enumerates A339950" and cite Shallit's book Fig. 8.3. So both sides already have automata, and the identity should be one Walnut `eval` away. **Prior-art risk is high**: Shallit's *Logical Approach to Automatic Sequences* §8 may already state it. Read the book's Fig. 8.3 context before working.

**10. A001523 / A342528.** Freshest item (13 days old). A342528 counts compositions whose odd-position parts and even-position parts are each weakly decreasing. That gives an interleaving of two partitions, so C(x) = Σ_k x^{2k}/((x;x)_k)² + Σ_k x^{2k+1}/((x;x)_{k+1}(x;x)_k). The stacks g.f. is U(x) = Σ_k x^k/((x;x)_k (x;x)_{k-1}). `work/stacks.py` confirms both series match the entries and U(n)-U(n-1) = C(n-1) for 2 ≤ n ≤ 40. The task is the q-series identity (1-x)·U(x) = 1 - x + x·C(x), or a bijection; the entry also asks "Is there a bijective proof?" for a related fact. No web hit. Probably the most citable item that is still realistic.

**11. Kimberling golden-ratio family.** Guide entries list ~30 equations a(n) = a(n-1)+a(n-2)+b(n-2)+(small term), b the complement of a, each with "Conjecture: a(n)/a(n-1) → φ". Route: a grows at least like Fibonacci, so b(n) = n + O(log n); then a(n) = a(n-1)+a(n-2)+O(n), and a(n)/φ^n converges to a positive limit. One proof covers the guide; Lean needs real analysis but no heavy library. Web search 2026-12-09: [arXiv:2611.36931](https://arxiv.org/abs/2611.36931) (Nov 2026) settles a *different* Kimberling family (2b(n-1)-b(n-2)+kn bounds) and says all were still listed as conjectures in Sept 2026; no proof of the ratio limit found. Recent activity means someone may be about to do this one; check arXiv again before starting.

**12. A370724.** Determinant of the n×n circulant built from the first n letters of the Fibonacci word. [Reutenauer–Shallit, arXiv:2409.09824](https://arxiv.org/abs/2409.09824) (Sept 2024, after the entry was written) prove Christoffel-matrix determinants are ± row-sum × (difference of entries)^(n-1); the length-F(n) prefix is a conjugate of a Christoffel word, so |a(F(n))| = number of 1s = F(n-2). That half is very likely settled, and the entry was never updated. For the Lucas half, `work/a370724.py` finds every length-L(n) prefix up to length 521 circularly balanced and coprime to its number of 1s, which is L(n-2). So each one is a Christoffel conjugate too. Exact determinants match ±L(n-2) for lengths up to 47 (sympy was run only for n ≤ 60). The proof is a Walnut statement plus that corollary. Its weight depends on whether the corollary may be cited or must be formalized. Also tell the OEIS that the F(n) half follows from the paper.

**13. A049980.** [de Vega, arXiv:2004.09505](https://arxiv.org/abs/2004.09505) proves a divisor formula for a sibling count (A049988, nondecreasing APs). Hadjicostas's formula may be a corollary, so read it before starting; risk medium.

**14. A071304.** SO_{n+1}(F₅) acts transitively on vectors of norm 1 (Witt). The stabilizer is SO_n of the complementary form, which for norm-1 vectors is the standard form on n coordinates, so the ratio is b(n+1). This is textbook, and a referee would call it classical, but the entry still says "We conjecture". The Lean route needs Witt's theorem, which Mathlib may lack.

## Searches run 2026-12-09 (web, one per lead)
A006068 Kurkov identity (none); A289587 mesh patterns (no formula; Tannock thesis family; not shortlisted); triangular grid maximum independent sets (no exact count; not shortlisted); A001523/A342528 (none); A339950 Walnut (Joshi–Rust, SSZ); Shallit book + A339950 (inconclusive); A370724 (Reutenauer–Shallit); Kimberling complementary ratio (2611.36931, 2610.05776); A049980 (de Vega 2020); A215066 (none).

Side find: [arXiv:2610.05776](https://arxiv.org/abs/2610.05776) (Oct 2026) proves Kimberling's three A128440/A358359 conjectures, so do not pick those.
