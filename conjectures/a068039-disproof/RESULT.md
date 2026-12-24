# a068039-disproof — RESULT (2026-12-21)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

> **Correction, 2026-12-24:** the disproof is right but not a new fact. Kuszmaul, arXiv:1402.3839 (2014), Theorem 4.5 (linked from A068009), gives the exact count for every m and n ≥ m, so it already implied that this g.f. is false. The openness check below missed it.

**Status: settled (disproved).** OEIS A068039's "Empirical G.f." (Colin Barker, Dec 23 2012) is false:
it matches the 36 listed terms (n = 0..35) and first fails at n = 36, where a(36) = 3,817,749,168
but the g.f. gives 3,817,749,148 (difference 20). Lean-checked.

Files: PROOF.md, A068039Disproof.lean (also /Users/aadi/code/conjectures-lean/Conj/A068039Disproof.lean),
recount.py + recount.out.

## Checks
- [x] 1. **Published as conjectural.** https://oeis.org/A068039, live text fetched 2026-12-21:
  `%N Number of subsets of {1,2,3,...,n} that sum to 0 mod 18.`
  `%F Empirical G.f.: -(12*x^35 +2*x^34 -16*x^33 ... -x^2 -x +1) / ((2*x -1)*(2*x^3 -1)*(2*x^6 -1)*(2*x^9 -1)*(2*x^18 -1)). [_Colin Barker_, Dec 23 2012]`
  "Empirical" is OEIS's label for a fitted, unproved formula. Entry #6, last edited Sep 08 2022; no b-file; no correction note.
- [x] 2. **Still open (searches 2026-12-21):** trureturing mirror (HEAD ffdae8735, 2026-12-22 +0800; the brief's `git pull` failed with
  "unrelated histories", grep run on the existing checkout) `grep -rIlw A068039` → 0 hits (only sibling A068012, mod 6, a different
  Corneth recurrence); `gh search code --repo the-omega-institute/trureturing A068039` → 0; `gh search code A068039` → only
  joeis (a HolonomicRecurrence fitted to the data, not checked) and gfis/joeis-lite data lines; `gh search prs/issues/repos A068039` → 0
  relevant; LtS `gh search issues --repo lefttosolve2/open-math-agents A068039|A068009 --include-prs` → 0;
  google-deepmind/formal-conjectures issues+code → 0; formal-papers-2026 code → 0; cdev9/oeis-proof-notes → 0;
  OEIS search "A068039" → only A068039 and A068009; web search → no page discussing this g.f.
  Note: the correct a(36) already sits in Heinz's A068009 b-file (T(18,36), index 1448), but no one recorded that it refutes the g.f.
- [x] 3. **Whole statement settled:** the claim "G.f. of A068039 = P/Q" is refuted by one coefficient (n = 36).
- [x] 4. **Lean**, no sorry / native_decide; kernel `decide` on a residue DP proved equal to the literal powerset count.
  `#print axioms`: `A068039.main` and `A068039.gf_false` depend on [propext, Classical.choice, Quot.sound].
- [x] 5. **Statement match** (P and Q in the Lean file were diffed mechanically against the live OEIS %F text after x→X: identical).

| OEIS | Lean |
|---|---|
| a(n) = number of subsets of {1,...,n} summing to 0 mod 18 | `a n = ((Icc 1 n).powerset.filter (fun s => (∑ i ∈ s, i) % 18 = 0)).card` |
| Empirical G.f. = -(12x³⁵+…+1)/((2x-1)(2x³-1)(2x⁶-1)(2x⁹-1)(2x¹⁸-1)) | `G = (P : ℚ⟦X⟧) * (Q : ℚ⟦X⟧)⁻¹`, P, Q verbatim |
| (claim) G is the g.f. of a | `gf_false : G ≠ PowerSeries.mk (fun n => (a n : ℚ))` |
| first failure | `main : (∀ n < 36, coeff n G = a n) ∧ coeff 36 G = 3817749148 ∧ a 36 = 3817749168` |

## Value caveat
This refutes a computer-fitted formula, not a human conjecture with a proof attempt behind it. Ledger wording: "disproved".
