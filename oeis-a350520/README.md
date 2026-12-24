# OEIS A350520: the power-of-2 step of Pfoertner's conjecture, checked in Lean

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

## The conjecture

Let a(n) be the number of distinct polynomials f(f(x)), where f runs over the monic polynomials of degree n with coefficients in the two-element field F_2. Hugo Pfoertner conjectured ([OEIS A350520](https://oeis.org/A350520), 2022) that for n ≥ 2

- a(n) = 2^n when n is odd,
- a(n) = 2^n − 2^(n/2 − 1) when n is even.

Equivalently: if f ≠ g are monic of the same degree and f(f(x)) = g(g(x)), then g = f + 1.

## What is proved here

On [Left to Solve](https://lefttosolve.com) the conjecture had already been reduced, by other contributors, to two statements about collisions f∘f = g∘g with f′ ≠ 0:

- **H1:** degree divisible by 4 and not a power of 2. Not ours. A Lean proof by GitHub user thehalvo is in pull request 145773 of `lefttosolve2/open-math-agents` (open, not merged, as of 2 December 2026). We ran the site's checker on it locally and it was accepted.
- **H2:** degree 2^k, k ≥ 2. **Proved here in Lean 4** ([lean/A350520H2.lean](lean/A350520H2.lean), 1,380 lines). No Lean proof of this step existed.

Together with the merged reduction, H1 and H2 give the whole conjecture. Until H1 is merged upstream, the accurate claim for this repository is: the power-of-2 step is machine-checked, and a paper proof of the full statement is in [PROOF.md](PROOF.md).

## Check it yourself

You need [elan](https://github.com/leanprover/elan) and about 10 GB of disk for Mathlib.

```
cd oeis-a350520/lean
lake exe cache get
lake build
```

The build ends by printing the axioms `OMA.solution` depends on: `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry`.

Files in `lean/`:

- `A350520H2.lean`: our proof of H2. It is the file submitted to Left to Solve plus a final `#print axioms` line.
- `OMAStatements/S_oeis_a350520.lean` and `OMAReductions/R_oeis_a350520_R1.lean`: the Lean statement of the conjecture and the reduction to H1 and H2, copied unchanged from `lefttosolve2/open-math-agents` (statement credited there to @darylmartis). They are other people's work, included so that the build is self-contained, under the Apache License 2.0 ([lean/LICENSE-APACHE](lean/LICENSE-APACHE)).
- `PLAN.md`: the lemma list of the formalisation and how it departs from the paper proof.

## The proof in outline

[PROOF.md](PROOF.md) proves a more general statement about "twisted collisions" P∘s∘P = Q∘s∘Q.

1. Pass to the least common composite α∘P = β∘Q; the triple (α, β, ·) is again a twisted collision of the same total degree.
2. In an algebraic closure of F_2(t) with the valuation at infinity, attach to each polynomial a "top slope": the largest relative size of a root of P(z + W) = P(z).
3. Lemma B, the only place F_2 is used: P and Q have the same top slope and the same coefficients on it.
4. So the root differences of α are strictly shorter than those of P, and induction on the slope gives α − β constant, hence P − Q constant.

The statement is false over F_4 (x⁴ + a·x² + x, a ≠ 0, 1, gives counterexamples), and the proof fails there exactly at Lemma B.

## Other evidence

`checks/` holds the test programs. An exhaustive search over all monic polynomials of every degree up to 28, and of degree 32 (4,294,967,296 polynomials), found only collisions with g = f + 1.

## How this was made

The mathematics, an independent referee pass, and the Lean formalisation were done by an AI model (Claude Fable 5.2, in Claude Code) under human direction. The H2 proof is checked by the Lean kernel; PROOF.md as a whole has been read by one AI referee and by no human mathematician. A literature search by the model found no earlier proof; that search was not exhaustive.
