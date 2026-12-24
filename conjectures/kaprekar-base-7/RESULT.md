# kaprekar-base-7: Myers's 2009 conjecture in A008722 is true

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Status: **settled (proved)**, 2026-12-23, Lean-checked. **The proof is light**: known method, finite case check.
Existence was already known (Kay and Downes-Ward 2022). The new part is completeness.

**Result.** The positive base-7 Kaprekar fixed points are exactly the numbers built from digit counts
(k_0..k_6) = (a+1, 2c+2, b+c+1, 2c+2, b+c+1, 2c+2, a+c+2) with a, b, c ≥ 0. They have 2a+2b+9c+11 digits, so the
number with n+11 digits is [x^n] 1/((1-x^2)^2(1-x^9)) = A008722(n).

## The five checks
- [x] **1. Published as open.** [A008722](https://oeis.org/A008722), comment by Joseph Myers, Sep 04 2009: "It appears that
  a(n) is the number of (n+11)-digit fixed points under the base-7 Kaprekar map A165071 (see A165075 for the list of fixed
  points)." [A165125](https://oeis.org/A165125) still cross-references it as "A008722 (base 7, conjecturally)".
- [x] **2. Open as far as found, 2026-12-23.** See the search record. Limits are listed there.
- [x] **3. Whole statement.** Every n ≥ 0, both directions.
- [x] **4. Lean 4.** `KaprekarBase7.lean`, exit 0. No sorry, native_decide or added axiom.
  `#print axioms KaprekarBase7.main`: [propext, Classical.choice, Quot.sound]. Full log: `lean.log` (2 linter warnings).
- [x] **5. Statement match.** Below.

| Source | Lean |
|---|---|
| A165071: "n with digits sorted into descending order) - (n with digits sorted into ascending order)" | `kap x = ofDigits 7 (digits sorted ≤) - ofDigits 7 (digits sorted ≥)`. `Nat.digits` is least significant first, so the ≤ sort is the descending number |
| "(n+11)-digit" | `(Nat.digits 7 x).length = n + 11` |
| "fixed points" | `kap x = x` |
| "number of" | `Set.ncard`, with a separate proof that the set is finite |
| A008722 g.f. 1/((1-x^2)^2*(1-x^9)) | `PowerSeries.coeff n ((1 - X^2)^2 * (1 - X^9))⁻¹` over ℚ |

Leading zeros: A165071 acts on n itself, so n has no leading zeros; zeros that lead the ascending arrangement just drop
out of its value. If the difference has fewer digits than x it is not equal to x, so padding conventions do not affect
fixed points. Check: `kap 11 = 18`, the OEIS example.

## Tests
- `checks/verify.py`: all 76 A008722 terms on the entry match the count of (a,b,c); all 4081 terms of Myers's A165075
  b-file are fixed points, and their number matches at every digit length 1 to 100.
- `checks/scan.py` (z3): of the 21 borrow cases only (u,w) = (6,1) is satisfiable.
- `checks/hand.py`, `checks/hand2.py` (z3): each step written in PROOF.md sections 2 and 3 follows. Rerun with
  `uv run --no-project --with z3-solver python <file>`.

## Search record (2026-12-23)
Closest prior work, all opened:
- [Kay and Downes-Ward, JIS 25 (2022) 22.6.7](https://cs.uwaterloo.ca/journals/JIS/VOL25/Kay/kay5.pdf), sections on b ≡ 3 mod 4 and
  the base-7 lists: formula (28) with r = 3, q = 1 is this family. No completeness statement for base 7 found. The text
  calls only base 3 (Yamagami and Matsui) completely characterised.
- [Kay and Downes-Ward, part 2, even bases](https://arxiv.org/abs/2408.12257): completeness proved for base 4 only (search summary, not
  read in full).
- [Lapenta, Ludington, Prichett, Crelle 310 (1979) 100-110](https://eudml.org/doc/152153): solves smallest difference 1; for other differences says
  "when g is small, all self-producing integers can be completely determined (see [8])"; [8] is the decadic paper. **This is
  the main novelty risk**: the method covers base 7, but I found no place where base 7 was carried out.
- [Prichett, Ludington, Lapenta, Fib. Quart. 19 (1981)](https://www.fq.math.ca/Scanned/19-1/prichett.pdf): general lemmas, then base 10 only (text search).
- [Myers, SeqFan, May 2013](http://list.seqfan.eu/pipermail/seqfan/2013-May/011146.html): finitely many types in any base, described as a method, not run for base 7.
- [Yamagami and Matsui, Symmetry 11 (2019) 885](https://www.mdpi.com/2073-8994/11/7/885): constructs families; no base-7 completeness found (text search).
- `snapss-dev/discoveries` A165075: divisibility by 12 of the fixed points, not their number.
- Left to Solve #285854 does base 8 (A165105) by the same kind of argument; base 9 (A165125) is also done there. No page for
  A008722, A165071 or A165075.

Also searched, nothing on this statement: trureturing mirror (HEAD of 2026-12-23), 64 solver repos cloned and grepped
(including Kazeshima, markprizmic1-source, joaquinkeonimenendez-ops), formal-papers-2026 (code search; only the four-digit
paper), formal-conjectures, `gh api search/issues` and code search for A008722, A165071, A165075, Zenodo, arXiv, Crossref,
OpenAlex, Figshare, OSF, shifted and differenced OEIS data, plain-words web search.

Not opened: Hasse-Prichett 1978 (four digits, by title), Walden 2005 (IJMMS 2005:2999; abstract read: bases 4 and 5 and
non-existence results; the PDF would not download), "Hunting for Kaprekar constants" (AIP Conf. Proc. 2707, 2023; no
abstract available). `cdev9/oeis-proof-notes` returns 404. No paper by "Dolan" turned up.

## Files
`PROOF.md`, `KaprekarBase7.lean` (same as `Conj/KaprekarBase7.lean`), `lean.log`, `checks/`. Nothing committed, pushed or posted.
