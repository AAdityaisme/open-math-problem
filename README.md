<img src="assets/icon.svg" width="64" height="64" alt="">

# Erdős Problem #881, order 2: a Lean-checked proof

Created in [T3 Code](https://t3.codes).

## Also in this repository

[oeis-a350520](oeis-a350520/README.md): a Lean-checked proof of the power-of-2 step of Pfoertner's conjecture on self-compositions of polynomials over F_2 (OEIS A350520), with a paper proof of the full conjecture.

## The result

[Erdős Problem #881](https://www.erdosproblems.com/881) asks: if A is an additive basis of order k (every large enough integer is a sum of k elements of A), and A is minimal in the sense that removing any infinite subset destroys that property, must there be an infinite B ⊆ A such that A ∖ B is a basis of order k + 1?

**Proved here, and checked by the Lean 4 kernel: the answer is yes for k = 2.** In fact minimality is not needed:

> For every set A of natural numbers such that all but finitely many n are a sum of two elements of A, there is an infinite B ⊆ A such that all but finitely many n are a sum of three elements of A ∖ B.

**Not proved: k ≥ 3.** The problem as a whole is still open. This repository does not claim to solve #881.

## Check it yourself

You need [elan](https://github.com/leanprover/elan) and about 10 GB of disk for Mathlib.

```
cd erdos-881/lean
lake exe cache get
lake build
```

The build prints the axioms the proof depends on: `propext`, `Classical.choice` and `Quot.sound`, the three standard ones. There is no `sorry`.

- [erdos-881/lean/Erdos881Order2.lean](erdos-881/lean/Erdos881Order2.lean) is the proof (about 400 lines). The last theorem, `erdos_881_order_two`, is stated with the definitions of the [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) statement of #881 (commit `9097e2f`), specialised to k = 2.
- [erdos-881/lean/lefttosolve](erdos-881/lean/lefttosolve) holds the same proof in the file format of [Left to Solve](https://lefttosolve.com), where #881 currently has orders 0 and 1 proved and everything from order 2 up listed as one open step.

## How the proof goes

Either some difference u ≥ 1 occurs between infinitely many pairs of elements of A, or none does.

- If one does, B is chosen sparsely among the elements a with a + u ∈ A. A large n that could not be written with three elements of A ∖ B would force too many elements into a small set, by swapping a pair (t, b) for (t − u, b + u).
- If none does, the gaps of A tend to infinity, any sparse enough B works, and two pigeonhole steps rule out a bad n.

The written proof is section 0 of [erdos-881/REPORT.md](erdos-881/REPORT.md).

## What else is in the report

[erdos-881/REPORT.md](erdos-881/REPORT.md) is the full working notebook, including what failed. For k ≥ 3 it proves "yes" under several sufficient conditions (a recurring three-term progression, Theorems R3 and U at order 3, and others), describes the exact shape a counterexample would need (section 6g), and records complete computer searches of finite analogues. None of that settles k ≥ 3. Only section 0 is machine-checked.

## How this was made

The mathematics was found by an AI model (Claude Fable 5.2, in Claude Code) working without reading the #881 forum thread or any posted attempt, and the Lean formalisation was written by the same model. The proof is checked by Lean, not by a referee.

Prior work: #881 is listed as open in the public erdosproblems data file as of 1 December 2026. The order-2 case has not yet been compared against the forum thread for the problem, so it may already be known.
