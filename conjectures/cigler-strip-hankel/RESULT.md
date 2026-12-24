# cigler-strip-hankel: Cigler, arXiv:1501.04750v6, Conjectures 3.1 and 3.2

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23 (Part 3 in Lean). **Status: settled, Lean-checked.** There is a complete paper proof of the
corrected statement for all k and all r ([PROOF.md](PROOF.md)), and Lean now proves the whole `Statement`
(`CiglerStripHankel.statement : Statement`: Parts 1, 2 and 3, both parities, every k and every 1 ≤ r ≤ k−1), with
no sorry, no native_decide and no new axioms. All five bar items are ticked below.

**What we prove: the corrected statement.** Cigler prints d(n,K,t) = t^⌊(n+1)²/2⌋ for n ≤ k. That is a
misprint: at n = 1 the determinant is a(0)a(2) − a(1)² = (1+t) − 1 = t, not t². The exponent must be
⌊(n+1)²/4⌋, matching the limit formula on his own p. 50. We do not count refuting the misprint. The target is
the corrected statement together with the two gap formulas (3.3) and (3.4), which hold as printed.

## Statement vs source

| Source (v6, pp. 49–52, read from the page images) | Our statement (PROOF.md, Lean `Statement`) |
|---|---|
| a(n,k,t) = Σ_j (−1)^j Σ_{ℓ≥\|j\|} C(⌊(n+(k−2)j)/2⌋, ℓ−j) C(⌊(n+1−(k−2)j)/2⌋, ℓ+j) t^ℓ | same, with C(m,i) = 0 outside 0 ≤ i ≤ m (`cb`). Under this reading his t = 1 values count strip paths; we checked K = 4. Lean sums j ∈ [−n,n] and ℓ ∈ [0,n]; that range is exact, because the two floors add to n |
| d(n,k,t) = det(a(i+j,k,t))_{i,j=0..n} | `d n K` = `hankel (a · K) 0 n` |
| a(n,t) = Σ C(⌊n/2⌋,j) C(⌊(n+1)/2⌋,j) t^j; D(m,n,t) = det(a(i+j+m,t))_{0..n}, D = 1 for n < 0 | `af`, `hankel af m n` (value 1 for n < 0) |
| N_n(t) Narayana polynomial; D_N(m,n,t) = det(N_{i+j+m}(t)), = 1 for n < 0 | `nar` (N_0 = 1, N_n = Σ (1/n)C(n,k)C(n,k−1)t^k, matching his list 1, t, t(1+t), …), `hankel nar m n` |
| Conj 3.1: d(n,2k,t) = t^⌊(n+1)²/2⌋ (n ≤ k), = 0 (n ≥ 2k); for 1 ≤ r ≤ k−1, d(k+r,2k,t) = t^{k+r}(t−1)^{r²} D(2r,k−2−r) (3.3) | same with exponent **⌊(n+1)²/4⌋** |
| Conj 3.2: the same for 2k+1, with (3.4) d(k+r,2k+1,t) = t^{k+r}(t−1)^{r²} D_N(r,⌊(k−2−r)/2⌋) D_N(r+1,⌊(k−3−r)/2⌋) | same with exponent **⌊(n+1)²/4⌋**; Lean `/ 2` on ℤ is floor division |

## Counting bar

- [x] **1. Published as open.** Cigler, arXiv:1501.04750 (latest is v6, 2016-06-23), "Conjecture 3.1" and
  "Conjecture 3.2", pp. 51–52. On p. 50 he proves only the t = 1 case and asks "But what can be said for
  the gaps n ∈ [k+1, 2k−1]?"
- [x] **2. Still open today (2026-12-23). Every search returned nothing that proves it:**
  - trureturing mirror, fetched at the dev tip of 2026-12-24 06:54 +0800. Grep for 1501.04750 and
    "strips along": 0 hits. Its Cigler problems (cigler-narayana-strip-expansion, -product,
    signed-strip-cycle-walks, motzkin-column-hankel) are about arXiv:2608.03363 and other papers, not this one.
  - `gh api search/issues?q=1501.04750`: one hit, trureturing #12527, which concerns 2608.03363.
    "Cigler strip Hankel": nothing relevant. `gh search code "1501.04750"`: only OEIS crawls that list the
    paper as a reference. `gh search prs` and `gh search repos`: nothing. Left to Solve
    (lefttosolve2/open-math-agents, issues and PRs, "1501.04750" and "Cigler strip"): 0. formal-conjectures
    "Cigler": 0.
  - All 64 solver repos in `scout-round4c/peers_list.txt`, cloned with --depth 1 into my scratch and grepped
    for 1501.04750, "lattice paths in strips", "strips along the x" and "Cigler". The only hits were
    reference lists (joaquimmj crawls of A000045-type entries) and other Cigler problems
    (blakestone-x Catalan-power and binomial Hankel, vexpaer q-binomial, kolinhuang notes). Two clones came out
    empty: augusto-rehfeldt/seqforge-results is empty upstream (size 0). My copy of
    google-deepmind/formal-papers-2026 was killed mid-clone, so I re-did that check on the complete shared copy
    (`schroeder-morphism-records/clones/google-deepmind_formal-papers-2026`, commit f9d1bd9, 73,006 files):
    0 hits for 1501.04750, "cigler" and "strips along". cdev9/oeis-proof-notes no longer exists.
  - Cigler's later work. I read the full text of his preprint list (homepage prepr.html). These preprints
    neither mention the strip conjectures nor contain the result: lattice-paths3/4.pdf (homepage versions of
    the same paper), 2111.14492, 1803.05164, 2601.08366, 2603.04137, 2604.24207 and 2608.03363. The last one
    cites 1501.04750 only as a reference and has no Hankel determinants.
  - **arXiv:2608.03363 re-read 2026-12-23** (orchestrator priority check; PDF v2 of 2026-09-02, 21 pp.,
    full text extracted). J. Cigler, "Some sequences and number triangles which are related to Narayana
    polynomials and to q-Narayana polynomials for q=−1". It studies Narayana-type weights of Dyck paths
    bounded in a strip 0 ≤ y ≤ m. It cites 1501.04750 as [2] in one passage only: "In [2] we studied the
    numbers …, which can be interpreted as the number of all up-down paths from (0,0) to (n,0) which are
    contained in the strip 0 ≤ y ≤ k". It uses [2]'s formulas (1.25)/(1.26) to get its Theorem 4 (t = 1 path
    counts, m ≡ 2 mod 4). The words "Hankel" and "determinant" do not occur in the text. Its Conjectures 1–3
    concern other objects (a 0/1 matrix u_{i,j} for m = 4k+2, Pascal-triangle analogues). **It does not settle,
    restate or extend Conjectures 3.1/3.2; it cites 1501.04750 only for the t = 1 counts.**
  - FlareZ123/sniper (added to the openness checks by the orchestrator): no 1501.04750 hit in `problems/`.
    Its one "Cigler" hit, `problems/hoggatt-moment-classification/resources/source-and-priority.md`, cites
    Cigler's *Pascal triangle, Hoggatt matrices, and analogous constructions* (arXiv:2103.01652) for Hoggatt
    row-sum moments. It is unrelated to these conjectures.
  - Cigler–Krattenthaler 0911.1737, 1802.05990 and 2003.01676: none cites 1501.04750, and none covers these
    sequences.
  - Two more citing papers, found and read by the Gemini referee (REFEREE.md §4, 2026-12-23): Cigler–Krattenthaler
    arXiv:2012.03878 (Eur. J. Combin. 121 (2024) 103840) cites 1501.04750 only for the t = 1 generating function
    of a(n,k,1), and Cigler arXiv:2212.02118 cites it only for t = 1 recurrences. Neither treats the Hankel
    determinants of a(n,K,t). (The referee read these; we have not re-read them.)
  - Semantic Scholar citations of 1501.04750: 2608.03363, 2511.03082, 2004.00684, 2205.15554 and others.
    The scout and I checked them: no Hankel result about a(n,K,t). Sun, arXiv:2611.27755 (also on Zenodo) is
    about a different Cigler conjecture (Motzkin paths, proved by T. Yu).
  - Zenodo API, "Cigler strip Hankel" and "Cigler lattice paths strips": only 2611.27755 is relevant, and it
    is a different problem. The quoted "1501.04750" query returned an error, so I fell back to WebSearch
    site:zenodo.org: nothing.
  - OEIS: A124428 is the triangle of a(n,t), and its entry has no Hankel conjecture. The text search
    "1501.04750" lists A001045, A001850, A061554 and A023431 only as references.
  - Plain-words web searches (3 queries: Hankel determinants of strip path sequences, Narayana Hankel with
    (t−1) factors, Cigler–Krattenthaler strip): nothing proves it. Full log: `checks/openness-*.log`.
- [x] **3. Whole statement.** PROOF.md proves all three parts for every k and every 1 ≤ r ≤ k−1, in both
  parities. The route has five steps:
  1. A residue computation gives the g.f. of a(n,K,t) in closed form through the root σ of
     zσ² − (1+(1−t)z²)σ + z = 0.
  2. That g.f. equals P_K/Q_K, with Q_K monic of degree 2k built from a 3-term recurrence E_m.
  3. A classical duality gives H_n(μ) = H_M(μ)·H_{M−n}(ν), where ν is the moment sequence of P^{−1} mod Q.
     PROOF.md proves it in full, via a bilinear form and Jacobi minors.
  4. The key congruence P·xQ_{2k−1} ≡ t x^{2k−2} (mod Q_K) shows that the ν-entries the gap formula uses are
     the Taylor coefficients at x = 0 of σ_0/t (odd K: Narayana polynomials, interleaved with zeros) or of
     σ_0/(t(1+σ_0)) (even K: a(n,t)). The scale factor is t(t−1)^i.
  5. Exponent bookkeeping gives t^{k+r}(t−1)^{r²}.
- [x] **4. Lean: the full statement (2026-12-23).** `CiglerStripHankel.lean` states the
  corrected conjecture as `Statement` (a `def`) and proves, with no sorry, no native_decide and no new axioms:
  - `part1`: d(n,K,t) = t^⌊(n+1)²/4⌋ for n ≤ k and every K ≥ 2k, so Part 1 for both parities and all k. The proof
    takes three steps. `heilermann` is general: the Hankel determinant of J-fraction moments is ∏_{k≤n} λ_1⋯λ_k, via
    an L·D·Lᵀ factorization of the Stieltjes table. `closed`/`evenToOdd` give an explicit closed form of the
    Stieltjes table for b_0 = 1, b_i = 0, λ = t,1,t,1,… as F(α,β,d) = Σ_j C(α,j)C(β,j+d)t^j, checked by three Pascal
    identities, so its moments are a(n,t). `a_eq_af`: the j ≠ 0 reflection terms vanish for n ≤ K.
  - **`part2` (new, 2026-12-23): d(n,K,t) = 0 for n ≥ 2k, K ∈ {2k, 2k+1}, all k ≥ 1 (K = 2 included).** The Lean
    proof does not use the residue computation of Step 1. It is algebraic, in the Laurent series ring
    ℤ[t]((y)) (Mathlib `HahnSeries ℤ ℤ[X]`), with p = 1 + 1/y, q = 1 + ty, L = pq:
    1. `bridge`, `a_eq_ct`: each j-summand of Cigler's sum is (−1)^j t^|j| CT[q^A p^B y^{2|j|}] with
       A = ⌊(n+(K−2)|j|+[j<0])/2⌋, B = n − A. So a(n,K,t) = CT[Γ_n] for a finite sum Γ_n, and Γ_{n+2} = L·Γ_n.
    2. `qmp_evL`: (q − p)E_m(L) = t q^m y − p^m/y, where E_m is the E-sequence of Step 2 (in X = x²).
    3. `tele_odd`, `tele_even`: multiplied by the unit q − p, the recurrence operator of Q_K (Step 2's
       denominator) applied to Γ telescopes in j. Term j cancels term j ± 1. What survives is (q − p)·W with
       W = L^m(p^κ/y − t y q^κ), plus terms of y-order ≥ 1 after dividing by q − p.
    4. `ct_Wf`: CT[W] = 0, a binomial reflection. Hence Σ_i [x^i]Q_K · a(n+i,K,t) = 0 for every n ≥ 0.
    5. `hankel_det_zero`: a Hankel matrix of size > 2k = deg Q_K then has the kernel vector ([x^i]Q_K)_i, and Q_K
       is monic.
    This is a second, independent proof of Lemma 2's recurrence, so Part 2 no longer rests on Step 1's
    analytic argument.
  - `casoratian`, `congr_odd`, `congr_even`, `E_at_zero`: the polynomial core of Lemma 3, as before.
  - `statement_of_parts : Part2 → Part3 → Statement`, and now `statement_of_part3 : Part3 → Statement`.

  - **`Part3Proof.part3 : Part3` (new, 2026-12-23), and `statement : Statement`.** Section `Part3Proof`, about 1,320
    lines, works over 𝕂 = Frac(ℤ[t]) and avoids Step 1's residue computation, as Part 2 does:
    1. `ell`, `mom`: ℓ_Q(g) = [x^{M−1}](g mod Q) and μ_n = ℓ_Q(P xⁿ), a purely polynomial stand-in for [x^{−1}](g/Q).
       `mom_compare`: if P Q′ − P′ Q = c x^e then the two moment sequences agree for n + e + 1 < deg Q + deg Q′.
    2. `mom_od`, `mom_ev`: a(n,K,t) = μ_n(P_K/Q_K) for all n, by induction on k. Below 2k both sides are a(n,t)
       (Part 1's `a_eq_af` and Lemma 3 against the previous odd strip, via `mom_compare`); above it both satisfy
       Q_K's recurrence (Part 2's `rec_odd`/`rec_even` and `mom_rec`), and `rec_unique` closes it.
    3. `duality` (Step 3): H_n(μ) = H_M(μ)·H_{M−n}(ν), where ν are the moments of R = P⁻¹ mod Q. No Jacobi theorem:
       `dual_det` multiplies the Gram matrix by a block upper-triangular matrix [[1, Y₁],[0, Y₂]] whose last
       columns are the coefficient vectors of R xʲ mod Q, uses `det_fromBlocks_zero₂₁/₁₂`, and an anti-triangular
       block with unit anti-diagonal (`det_antitri_sq`, determinant ±1, squared away).
    4. `nu_formula`, `ell_zero_side`, `ratio_od`, `ratio_ev` (Step 4): R = t⁻¹ x Q′ · B from a Bézout identity with
       x^{2k−2}, and ℓ_Q(V) = −[x^{m−1}](U/Q) in 𝕂[[x]] when xᵐ V ≡ U. The ratio Q′/Q at x = 0 is read off by a
       "W-trick" instead of σ_0: with g = (1−t)⁻¹·m(x/(1−t)), V_m = g E_{m+1} − E_m satisfies V_{m+1} = x² g V_m, so
       Q′/Q_K agrees with g (odd K) or g/(1+xg) (even K) to order 2k−3. Here m is the power-series root of
       m = 1 + x² m (m − (1−t)) (`root`, by fixed-point iteration).
    5. `table_colN`, `coeff_mN`, `coeff_mN_div`: the columns m·qʲ, x·m·m′·qʲ solve the Stieltjes table with
       λ = t,1,t,1,… and b₀ ∈ {0, −1}, so [xⁿ]m and [xⁿ] m/(1+xm) are the table entries; `S_sign` turns b₀ = −1 into
       (−1)ⁿ a(n,t) (Part 1's table), and `S0_nar` + `Od_all` give the b ≡ 0 table in closed form, its even moments
       being the Narayana polynomials (`choose_identity`).
    6. `assemble`: reverse the dual Hankel matrix (`nu_det`), pull out t⁻¹(1−t)^{−…}, and eliminate H_M(μ) with
       Part 1 at r = 0 (D(0,k−2) via `hankel_af`, odd case via `heilermann`). `det_parity` splits the odd-K
       determinant into the two Narayana Hankels; `hankel_P` matches Lean's ℤ floor division.
  **Fixed 2026-12-23 (referee item 5):** `nar` summed over `range (n+1)`, and in ℕ, 0 − 1 = 0, so `nar 1 = 1 + X`,
  which made `Statement` false for odd K ≥ 7. It now sums over `Icc 1 n`. `checks/mirror_fast.py` mirrors the
  Lean definitions literally, including floor division and `hankel … (n<0) = 1`, and checks all three parts
  exactly at t = 2, 3, −5 for k = 1..8: 576 checks, 0 failures.
- [x] **5. Side by side:** the table above.

`#print axioms` (log: `checks/lean.log`; `cd /Users/aadi/code/conjectures-lean && slot.sh lean lake env lean
Conj/CiglerStripHankel.lean`, exit 0, 0 errors, 2026-12-23; file is 2,737 lines, copy in this folder):
```
'CiglerStripHankel.casoratian' depends on axioms: [propext, Quot.sound]
'CiglerStripHankel.congr_odd' depends on axioms: [propext, Quot.sound]
'CiglerStripHankel.congr_even' depends on axioms: [propext, Quot.sound]
'CiglerStripHankel.E_at_zero' depends on axioms: [propext, Quot.sound]
'CiglerStripHankel.heilermann' depends on axioms: [propext, Classical.choice, Quot.sound]
'CiglerStripHankel.part1' depends on axioms: [propext, Classical.choice, Quot.sound]
'CiglerStripHankel.part2' depends on axioms: [propext, Classical.choice, Quot.sound]
'CiglerStripHankel.statement_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
'CiglerStripHankel.statement_of_part3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CiglerStripHankel.Part3Proof.part3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CiglerStripHankel.statement' depends on axioms: [propext, Classical.choice, Quot.sound]
```
The definitions `cb`, `a`, `hankel`, `d`, `Statement`, `Part2` and `Part3` are byte-identical to the
pre-Part-2 and pre-Part-3 files (checked by diff against both backups; only the header comment changed).

## Numerical checks

- `checks/verify.py 26`: all three parts for K = 4..26 at two random t mod 2⁶¹−1, with part 2 at
  n = 2k..2k+3. 0 failures (`checks/verify.log`). The scout had gone to K = 15.
- `checks/chk1.py`: the closed-form g.f. of Step 1 equals Cigler's sum to order z³⁶ for K = 3..13, at
  t = 3/7 and −5/2, exactly.

## How light is the proof

It is medium-weight, not a one-line trick. The mechanism is two facts:
- the strip g.f. is a rational function whose numerator, inverted mod the denominator, is x^{M−2}·(the
  next-smaller strip's denominator), by a Casoratian identity;
- complementary Hankel minors of P/Q and P^{−1}/Q are proportional.

Read at x = 0, the dual sequence is the full (unrestricted) sequence, scaled by (t−1)^i. That explains both
the (t−1)^{r²} and why the formula holds exactly on the gap range. The only analytic step is the residue
computation in Step 1. The Lean proof does not use it (Parts 2 and 3 go through the recurrence and Lemma 3),
so the analytic step is no longer load-bearing.
