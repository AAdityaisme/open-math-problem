# OEIS A325496: every difference of A077477 is in {1, 2, 3, 4}

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Status: proved (Lean-checked, 2026-12-09).** Not announced anywhere.

## Statement

[A325496](https://oeis.org/A325496) (Clark Kimberling, May 2019): "Difference sequence of A077477."

[A077477](https://oeis.org/A077477): "Least positive integers not excluded by the rule that if n is present then 2n+1 and 3n+1 are not allowed."

Conjecture line in A325496, verbatim from the OEIS data file (oeisdata clone of 2026-12-09):

> See A325417 for a guide to related sequences. Conjecture: every term is in {1,2,3,4}.

## Lean statement

`A325496.lean` (checked as `~/code/conjectures-lean/Conj/A325496.lean`), main theorem:

```lean
theorem main : ∀ n, 1 ≤ n → A325496 n ∈ ({1, 2, 3, 4} : Set ℕ)
```

- `A077477 n = seq f g (n - 1)` with `f y = 2 * y + 1`, `g y = 3 * y + 1`, where `seq` is the greedy sequence of the shared framework (the least positive integer that is not an earlier term and not `f` or `g` of an earlier term).

- `A325496 n = A077477 (n + 1) - A077477 n` (offset 1).
- Data checks by `decide +kernel`: the first 40 terms of A077477 and of A325496.

## Openness checks (2026-12-09)

- OEIS entry (data file of 2026-12-09): the line is still "Conjecture"; no proof, comment or reference after it.
- Left to Solve: `gh search issues --repo lefttosolve2/open-math-agents "a325496" --include-prs` returned 0 results; the sibling search for a077477 also 0. The only entries of this guide family on Left to Solve are A325498, A325499 and A325525 (different sequences).
- arXiv (Ashburn 2610.04842, 2610.05776, 2611.36931, 2611.36940; Fokkink–Joshi 2506.13337; Dekking; Shallit 2025–26): none cites A325496 or A077477.
- Web search 2026-12-09 for the guide entries: only OEIS pages.
- github.com/cdev9/oeis-proof-notes no longer exists (404); cdev9's only public repo is a fork of open-math-agents.
Full log: `../PRIOR-ART.md`.

## Status

Proved. Shared method: `../SUMMARY.md` ("free residues"). Numerically the conjectured set is also exact for n ≤ 3·10⁶ (every listed difference occurs).
