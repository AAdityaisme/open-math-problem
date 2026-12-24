# OEIS A006068: Kurkov's 2023 recurrence

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Status: proved (Lean-checked, 2026-12-09).** Not announced anywhere.

## Statement

A006068 ("a(n) is Gray-coded into n", the inverse Gray code). The entry's Formula section says, verbatim (fetched 2026-12-09 from https://oeis.org/A006068):

> Conjecture: a(n) = a(A053645(A063946(n))) + A053644(n) for n > 0 with a(0) = 0. - _Mikhail Kurkov_, Sep 09 2023

- A053644(n): largest power of 2 ≤ n.
- A053645(n): n minus that power.
- A063946(n): complement the second bit of n from the left; a(0)=0, a(1)=1.

## Lean statement

`Conj/A006068.lean`, main theorem:

```lean
theorem kurkov (f : ℕ → ℕ) (hf : ∀ n, A003188 (f n) = n) (n : ℕ) (hn : 0 < n) :
    f n = f (A053645 (A063946 n)) + A053644 n
```

`A003188 n = n ^^^ n / 2` is the Gray code, so `hf` says "f(n) is Gray-coded into n", the entry's own definition. The file also proves such an `f` exists (`A003188_invGray`) and is unique (`eq_invGray`), so the theorem is about A006068 and not about a vacuous hypothesis. `decide` checks: the first 70 listed terms of A006068 Gray-code to their index; the helper definitions reproduce the first 60 listed terms of A053644, A053645 (offset 1) and A063946.

## Openness checks (2026-12-09)

- OEIS entry and history (`oeis.org/history?seq=A006068`): the line is still labeled "Conjecture"; no later edit proves it.
- Web search "A006068 inverse Gray code Kurkov conjecture A053645 A063946 proof": nothing beyond OEIS pages (A003188, A268717, A066194) that list Kurkov formulas without proof.
- Scout check (scout-oeis.md item 1): no proof found; numerically true for n ≤ 10000.

## Files

- `PROOF.md`: paper proof.
- `A006068.lean`: copy of `~/code/conjectures-lean/Conj/A006068.lean`.
- `check.log`: output of the final check.
