# mod3-triangle-symmetry: A361818, A361833, A371636 (Sigrist)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23

**Verdict: two of three were already settled by others; the third (A361833) is proved here and Lean-checked.**

| Entry | Claim | Status |
|---|---|---|
| A361818 | 2·3^⌊(w−1)/3⌋ positive terms with w ternary digits | Already settled: corollary of Barbé–von Haeseler 2001, Thm 3.4 |
| A371636 | A127975(w−1) terms with w balanced ternary digits | Already settled: same theorem |
| A361833 | A117855(w) positive terms with w ternary digits | Proved here; no prior proof found |

A361833 is elementary (half a page). Decide whether it meets the bar for a counted conjecture before adding it to the ledger.

## What settles A361818 and A371636
- A. Barbé, F. von Haeseler, "Cellular automata, quasigroups and symmetries", Aequationes Math. 62 (2001) 211–248,
  [doi:10.1007/PL00000149](https://doi.org/10.1007/PL00000149). Paywalled: I read the abstract ("We present explicit formulas for the
  number of distinct symmetric ▽-configurations"), not the full text.
- Its Theorem 3.4 is quoted in full as Theorem 8.2 of [arXiv:1910.05936v1](https://arxiv.org/abs/1910.05936v1), section 8.2 "Symmetric
  triangles in Z/mZ", which I read. That section names our exact rule, x⋆y = −(x+y) on Z/mZ. **It was cut from v2**, so
  reading only the latest version misses it.
- Independent full proof: YCor, [MathOverflow answer 359380](https://mathoverflow.net/a/359380) (May 2020), for any abelian group A and the rule
  "each small triangle sums to 0": P³ is A^n, A^(n+1), A_3 ⊕ A^n for sizes 3n, 3n+1, 3n+2. That question is linked from A334556,
  the base-2 sibling cited in A361818. With A = Z/3 this gives 3^⌈w/3⌉.
- The step from there to the OEIS counts is one line (PROOF.md).

## The five checks, for A361833
- [x] **1. Published by someone else as open.** [A361833](https://oeis.org/A361833): "Empirically, for any w > 0, there are A117855(w) positive terms
  with w ternary digits." (Rémy Sigrist, Mar 26 2023)
- [x] **2. Open today, as far as I could check** (log below). Main risk: the 2001 paper's full text is unread, and its
  abstract also mentions "certain symmetries" beyond the rotational and dihedral ones.
- [x] **3. Whole statement settled**, for every w > 0.
- [x] **4. Lean 4**: no `sorry`, no `native_decide`, no new axioms; axioms are propext, Classical.choice, Quot.sound.
- [x] **5. Statement matches** (below).

## Side by side
| OEIS | Lean |
|---|---|
| A361832: "T_k be the triangle whose base corresponds to the ternary expansion of k (without leading zeros)" | `ternary k = (Nat.digits 3 k).reverse` |
| "t above u and v, satisfy t = (-u-v) mod 3" | `rowAbove`: `((-(u : ℤ) - (v : ℤ)) % 3).toNat` on neighbours |
| "the ternary expansion of a(n) corresponds to the left border of T_n (the most significant digit being at the bottom left corner)" | `leftBorder` lists first entries from the base up; `A361832 k = Nat.ofDigits 3 (leftBorder (ternary k)).reverse` |
| A361833: "Fixed points of A361832" | `A361833 = {k \| A361832 k = k}` |
| A117855: "Number of nonzero palindromes of length n (in base 3)" | `A117855 w`: `ncard` of `0 < k`, `w` digits, digits a palindrome |
| "for any w > 0, there are A117855(w) positive terms with w ternary digits" | `A361833_count (w) (hw : 0 < w) : {k \| 0 < k ∧ k ∈ A361833 ∧ (Nat.digits 3 k).length = w}.ncard = A117855 w` |

`card_terms` also gives the closed form 2·3^((w−1)/2). An `example` checks that the definitions reproduce the first 21 OEIS terms.

## Lean status
`Conj/Mod3TriangleSymmetry.lean` in conjectures-lean, copied here. Checked with
`slot.sh lean lake env lean Conj/Mod3TriangleSymmetry.lean`: exit 0, no warnings. Full log: `lean-check.log`.

## Numerical check
`python3 check_counts.py` enumerates every word for w = 1..10; all three formulas match.

## Openness log (2026-12-23)
- OEIS: read the text, links and cross-references of all three entries, plus A361832, A371635, A334556, A334727, A117855, A127975.
  A361833 is at revision #6 (Mar 28 2023). The PNG images on A361818 and A371636 were not opened.
- Brunat–Maureso, Integers 11 (2011) A1, read section 6: treats the rules u+v and u−v over abelian groups, where rotational
  symmetry forces entries of order 2. It does not cover −(u+v).
- Chappelon 1910.05936 v1 and v2 (above); 1707.06965, 1702.03236 and 2508.05159 searched for "quasigroup"/"semisymmetric": no hits.
- trureturing dev c5c5ec042: only A334595 (an XOR-triangle entry) is related.
- 61 solver repos from peers_list.txt cloned and grepped for A361818, A361833, A371636, A361832, A371635: no hits. One cloned empty.
  cdev9/oeis-proof-notes returns "repository not found", so it is unchecked.
- GitHub code, PR, issue and repo search for the A-numbers: only an auto-generated mirror of A361832's PARI code among relevant hits.
  formal-conjectures and Left to Solve: none.
- Zenodo API, A-numbers: 0 records; "Steinhaus triangle": one unrelated record. arXiv API, A-numbers: 0.
  arXiv 2607.24832 and 2410.07237 (OEIS-conjecture proof papers): none of the A-numbers.
- Not done: Google Scholar, and the full text of the three Barbé–von Haeseler papers (2001, 2004, 2009).
