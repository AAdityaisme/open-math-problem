# OEIS A325444: every difference of A325417 is in {1, 2, 3, 4}

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Status: proved (Lean-checked, 2026-12-09).** Not announced anywhere.

## Statement

[A325444](https://oeis.org/A325444) (Clark Kimberling, May 2019): "Difference sequence of A325417."

[A325417](https://oeis.org/A325417): "a(n) is the least number not 2*a(m) or 3*a(m)+1 for any m < n."

Conjecture line in A325444, verbatim from the OEIS data file (oeisdata clone of 2026-12-09):

> See A325417 for a guide to related sequences. Conjecture: all the differences are in {1,2,3,4}; a count of differences d(n) = a(n)-a(n-1) for n=2..10000 follows: 4755 occurrences of d(n) = 1; 4332 of 2; 744 of 3; and 169 of 4.

## Lean statement

`A325444.lean` (checked as `~/code/conjectures-lean/Conj/A325444.lean`), main theorem:

```lean
theorem main : ∀ n, 1 ≤ n → A325444 n ∈ ({1, 2, 3, 4} : Set ℕ)
```

- `A325417 n = seq f g (n - 1)` with `f y = 2 * y`, `g y = 3 * y + 1`, where `seq` is the greedy sequence of the shared framework (the least positive integer that is not an earlier term and not `f` or `g` of an earlier term).

- `A325444 n = A325417 (n + 1) - A325417 n` (offset 1).
- Data checks by `decide +kernel`: the first 40 terms of A325417 and of A325444.

## Openness checks (2026-12-09)

- OEIS entry (data file of 2026-12-09): the line is still "Conjecture"; no proof, comment or reference after it.
- Left to Solve: `gh search issues --repo lefttosolve2/open-math-agents "a325444" --include-prs` returned 0 results; the sibling search for a325417 also 0. The only entries of this guide family on Left to Solve are A325498, A325499 and A325525 (different sequences).
- arXiv (Ashburn 2610.04842, 2610.05776, 2611.36931, 2611.36940; Fokkink–Joshi 2506.13337; Dekking; Shallit 2025–26): none cites A325444 or A325417.
- Web search 2026-12-09 for the guide entries: only OEIS pages.
- github.com/cdev9/oeis-proof-notes no longer exists (404); cdev9's only public repo is a fork of open-math-agents.
Full log: `../PRIOR-ART.md`.

## Status

Proved. Shared method: `../SUMMARY.md` ("free residues"). Numerically the conjectured set is also exact for n ≤ 3·10⁶ (every listed difference occurs).
