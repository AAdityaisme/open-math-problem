# OEIS A001523 / A342528: Chaz Reid's 2026 stacks conjecture

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Status: proved (Lean-checked, 2026-12-09).** Not announced anywhere.

## Statement

A001523 counts stacks (weakly unimodal compositions) of n. A342528 counts compositions of n whose alternating parts are weakly decreasing: the parts in odd positions weakly decrease, and so do the parts in even positions. The Formula section of A001523 says, verbatim (fetched 2026-12-09 from https://oeis.org/A001523/internal, revision #142 of Nov 30 2026):

> %F Conjecture: a(n) - a(n-1) = A342528(n-1) for n >= 2. - _Chaz Reid_, Nov 26 2026

The edit history (`oeis.org/history?seq=A001523`) shows Reid's edits approved on Nov 26–27 2026. No later revision touches the conjecture. A342528 (revision #25, Jan 17 2025) does not mention it.

## Result

A bijective proof in five steps (`PROOF.md`):
1. Stacks of n are pairs of partitions (a, b) of total n with max a < max b.
2. Those are, by a shift, pairs (λ, μ) of total n−1 with max λ ≤ max μ + 1.
3. Subtracting the n−1 count leaves the pairs with max μ ≤ max λ ≤ max μ + 1.
4. Conjugation turns this into length μ ≤ length λ ≤ length μ + 1.
5. Interleaving the two partitions gives exactly A342528(n−1).

## Lean statement

`A001523.lean` (copy of `~/code/conjectures-lean/Conj/A001523.lean`), main theorems:

```lean
def Unimodal (l : List ℕ) : Prop :=
  ∃ k ≤ l.length, (l.take k).Pairwise (· ≤ ·) ∧ (l.drop k).Pairwise (· ≥ ·)
def AltDec (l : List ℕ) : Prop :=
  ∀ i (h : i < l.length - 2), l[i + 2] ≤ l[i]
def a001523 (n : ℕ) : ℕ := (Finset.univ.filter fun c : Composition n => Unimodal c.blocks).card
def a342528 (n : ℕ) : ℕ := (Finset.univ.filter fun c : Composition n => AltDec c.blocks).card

theorem reid (n : ℕ) (hn : 2 ≤ n) : a001523 n = a001523 (n - 1) + a342528 (n - 1)
theorem reid' (n : ℕ) (hn : 2 ≤ n) : a001523 n - a001523 (n - 1) = a342528 (n - 1)
```

`Composition n` is Mathlib's type of compositions of n. The file also checks `a001523 9 = 130` and `a342528 9 = 79` by `decide +kernel`, matching the OEIS terms. That is a sanity check that the definitions are the OEIS sequences. Axioms: `propext, Classical.choice, Quot.sound` (`check.log`). No `sorry`, no `native_decide`.

## Openness checks (2026-12-09)

- **OEIS:** the A001523 entry (rev #142) and its history still label the line "Conjecture". A342528 has no proof, and its only bijective remark (Howroyd, 2021) is about the strict case.
- **Web search** "unimodal compositions stacks difference alternating parts weakly decreasing A342528 A001523 bijection": no proof. Hits were the OEIS pages, Flórez–Ramírez–Villamizar on bargraphs, and Dyson-crank papers on other identities.
- **Web search** `"A001523" "A342528" conjecture Reid proof`: nothing relevant. Hits were general OEIS-conjecture papers (arXiv 2410.07237, 2607.24832, 2608.11941), none mentioning A001523.
- **GitHub code search** "A342528": only the loda-lang program for the sequence.
- **Scout note** (scout-oeis.md item 10): flagged open.

## Files

- `PROOF.md`: the paper proof.
- `A001523.lean`: the checked Lean file.
- `check.log`: output of the final check.
- `check_bij.py`: brute-force check of Steps 1–2 and the identity for n ≤ 13.

## Not checked

- I did not read the full text of arXiv 2608.11941 ("OEIS Open") or 2607.24832 for this identity. Their dates (Aug and Jul 2026) are before Reid's Nov 26 2026 conjecture, so they cannot contain it as a stated conjecture, but they might contain the identity incidentally.
- I did not check whether the intermediate formula U(n) = #{(λ, μ) : |λ| + |μ| = n − 1, max λ ≤ max μ + 1} is in the literature.
