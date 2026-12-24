# fib-digraph-lucas-cycle: SETTLED (proved), full Lean proof

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23. Target: scout-round4g #1, OEIS A359997 (Pontus von Brömssen, 2023). Nothing committed, pushed or posted.

**Result.** For every `n ≥ 1`, the longest directed cycle in the 2-Fibonacci digraph of order `n` has length A080023(n). That is 2 for `n = 1` and the Lucas number `L(n)` for `n ≥ 2`.

**Is the proof light? Yes.** It is about one page. The lower bound follows from Moreno's Theorem 10. The upper bound is a five-line injection. The scout put the chance of "light" at 0.25; I would put it well above half. A referee could fairly call this an exercise that nobody had written down.

## The five checks

- [x] **1. Published as open.** OEIS A359997, comment: "Apparently, the number of terms in the n-th row (i.e., the length of the longest cycle in the 2-Fibonacci digraph of order n) is A080023(n)." A359998 repeats it: "The longest cycles appear to have length A080023(n)." <https://oeis.org/A359997>, <https://oeis.org/A359998>
- [x] **2. Open today, as far as searched.** No proof found; see the log and its gaps.
- [x] **3. Whole statement.** All `n ≥ 1`, both bounds.
- [x] **4. Lean 4.** `FibDigraphLucasCycle.lean`; no `sorry`, `native_decide` or new axioms. Log in `lean.log`, exit 0, no warnings.
- [x] **5. Statement matches the source.** Table below.

```
'FibDigraphLucasCycle.longest_cycle_eq_A080023' depends on axioms: [propext, Classical.choice, Quot.sound]
'FibDigraphLucasCycle.longest_cycle_lucas' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Side by side

| Source | Lean |
|---|---|
| Dalfó–Fiol Def. 2.1: vertices `x₁…x_k` over `[0,d−1]`; the next letter is anything after 0, and `x_i + 1 (mod d)` otherwise | `Step a b := a ≠ 0 → b = a + 1` over `ZMod d`; `IsVertex` |
| Def. 2.1: `x₁…x_k` is adjacent to `x₂…x_k x_{k+1}` under the same rule | `IsArc`, `fibDigraph d n : Digraph _` |
| "2-Fibonacci digraph of order n" | `fibDigraph 2 n` |
| directed cycle of length k (row `k = 1` counts the loop) | `HasCycle G k`: `0 < k` and an injective `c : ZMod k → V` with `c i → c (i+1)` |
| "the length of the longest cycle" | `IsGreatest {k \| HasCycle (fibDigraph 2 n) k} _` |
| A080023: "the sequence of Lucas numbers (A000032) without the term 1", offset 1 | `A080023 n := Nat.nth (fun m => m ≠ 1 ∧ ∃ k, lucas k = m) (n - 1)` |
| the claim, `n ≥ 1` | `longest_cycle_eq_A080023 (n) (hn : 1 ≤ n)` |

Two points on the match:

- The arXiv text of Def. 2.1, as extracted from the PDF, prints the vertex condition as "if x_{i−1} = 0". That is an index slip for `x_i`; the arc rule, Lemma 2.2 and the figures all use `x_i`.
- A080023 is *named* by a different property (how close log_φ(n) is to an integer). I use its comment, which states that it is the Lucas numbers without 1. I did not prove that identity.

## Numerical checks

- `check.py`: exhaustive longest cycle for `n ≤ 6` gives 2, 3, 4, 7, 11, 18. The construction gives a cycle of length `L(n)` for `2 ≤ n ≤ 16`.
- The b-file of A359997 covers rows 1–10 in 320 terms, and 2+3+4+7+11+18+29+47+76+123 = 320.

## Openness log (2026-12-23)

| Where | What I did | Result |
|---|---|---|
| OEIS A359997, A359998, A359999, A360000, A344018, A080023 | opened the entries | claim still "apparently"; no proof noted |
| OEIS history pages for A359997, A359998 | opened the newest page only | no proof or discussion seen |
| Dalfó–Fiol, arXiv 1909.06766 and EJGTA 9(2), 2021 | read the definition in the arXiv text; searched both texts for cycle results | only Prop. 3.1: cycles of every length up to 2k−2 or 2k−1. Nothing on the maximum |
| Moreno, preprint and Chile thesis | read Theorem 10, Theorem 11 and the golden-mean examples; searched the rest | **gives the lower bound**; I found no maximality statement |
| Paper citing Dalfó–Fiol (Semantic Scholar lists one: 10.1007/s00009-026-03147-7) | read the abstract | unrelated: independent sets in path powers |
| `peers-shared/` (64 solver repos and more) | grep for the four A-numbers, the arXiv id and "Fibonacci digraph" | no hit |
| trureturing mirror, HEAD 6de3873d2 | same grep plus A080023 | two hits in quantum data files with unrelated names; not opened |
| GitHub issues and PRs | A359997, A359998, A359999, A360000, A344018, A080023, arXiv id, "Fibonacci digraph" | only A344018 (a different conjecture) has solver work |
| GitHub code | A359997, A360000, "Fibonacci digraph" | nothing relevant |
| Left to Solve | issue, PR and code search | nothing on this claim |
| cdev9/oeis-proof-notes | code search for A359997, A359998, A360000 | no hit |
| Zenodo API (HTTP 200) | A359997; "Fibonacci digraph"; de Bruijn with Lucas | first two: 0 records; third: nothing relevant in the first 10 |
| arXiv API | "Fibonacci digraph"; de Bruijn with Lucas; "longest cycle" with de Bruijn | only the source paper and unrelated ones |
| Web, plain words | 7 searches | no proof found |

**Gaps:**

- GitHub's rate limit stopped the GitHub-wide code search for A359998 and the last "Fibonacci digraph" search inside Left to Solve.
- I could not refresh the trureturing mirror (its lock file was held), so I used the copy already pulled that day.
- Lucas data shifted or differenced gives Lucas or Fibonacci numbers again, so the shifted-data search says nothing here. I did not run it.
- The upper bound is easy enough that it may sit unlabelled in the shift-register literature. I found no instance.

## Files

`PROOF.md`, `FibDigraphLucasCycle.lean` (same file as `/Users/aadi/code/conjectures-lean/Conj/FibDigraphLucasCycle.lean`), `lean.log`, `check.py`. Scratch: `/Users/aadi/code/conjectures-scratch/fib-digraph-lucas-cycle/`, left in place.
