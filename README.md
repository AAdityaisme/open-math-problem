<img src="assets/icon.svg" width="64" height="64" alt="">

# Erdős Problem #881: Lean-checked results at order 2 and at every order from 6 up

Created in [T3 Code](https://t3.codes).

## New, 7 December 2026: the answer is no at every order k ≥ 6

```lean
theorem Erdos881Low.erdos_881_counterexample_ge_six :
    ∀ k : ℕ, 6 ≤ k →
      ∃ A : Set ℕ, 0 ∈ A ∧ IsMinimalAsymptoticAddBasisOfOrder k A ∧
        ∀ B ⊆ A, B.Infinite → ¬ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1)
```

Checked by the Lean 4 kernel, standard axioms only, no `sorry`: [erdos-881/lean-lower](erdos-881/lean-lower/README.md). Paper proof: [erdos-881/lower-orders-proof.tex](erdos-881/lower-orders-proof.tex).

Where this sits. Guillabert and Camelo disproved #881 at order 17 with a Lean proof on 4 December ([crx-erdos-881](https://github.com/max-otc/crx-erdos-881), [arXiv 2612.07791](https://arxiv.org/abs/2612.07791)); on 7 December they added every order from 17 up by a dilation argument on paper. Their paper says the counts of their method do not close below order 12. The proof here uses their method with a weaker invariant and reaches order 6. It is built on their code. Orders 3, 4 and 5 are still open; order 2 is "yes" (below).

Not reviewed by a mathematician yet. It was found and formalised by AI models (Claude, Gemini and GPT) in a process directed by Aadi.

## Also in this repository

[oeis-a350520](oeis-a350520/README.md): a Lean-checked proof of the power-of-2 step of Pfoertner's conjecture on self-compositions of polynomials over F_2 (OEIS A350520), with a paper proof of the full conjecture.

## The result

[Erdős Problem #881](https://www.erdosproblems.com/881) asks: if A is an additive basis of order k (every large enough integer is a sum of k elements of A), and A is minimal in the sense that removing any infinite subset destroys that property, must there be an infinite B ⊆ A such that A ∖ B is a basis of order k + 1?

**Proved here, and checked by the Lean 4 kernel: the answer is yes for k = 2.** In fact minimality is not needed:

> For every set A of natural numbers such that all but finitely many n are a sum of two elements of A, there is an infinite B ⊆ A such that all but finitely many n are a sum of three elements of A ∖ B.

**Not proved here: k ≥ 3.** This repository does not claim to solve #881.

**Update, 6 December 2026.** #881 as a whole now has a negative answer. Max Guillabert and C. Camelo give a counterexample of order 17 with a Lean proof ([crx-erdos-881](https://github.com/max-otc/crx-erdos-881)), and formal-conjectures marked the problem as disproved on 4 December ([PR #9223](https://github.com/google-deepmind/formal-conjectures/pull/9223)). Their proof was rebuilt for this repository at commit `67e128c`: it builds, and both theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. Neither result settles orders 3 to 16. This line used to say the problem as a whole was still open.

**Update, 7 December 2026.** Orders 6 to 16 are settled by the result at the top of this page, and orders from 17 up by the dilation corollary in the Guillabert and Camelo paper. Orders 3, 4 and 5 are open.

## Check it yourself

You need [elan](https://github.com/leanprover/elan) and about 10 GB of disk for Mathlib.

```
cd erdos-881/lean
lake exe cache get
lake build
```

The build prints the axioms the proof depends on: `propext`, `Classical.choice` and `Quot.sound`, the three standard ones. There is no `sorry`.

- [erdos-881/lean/Erdos881Order2.lean](erdos-881/lean/Erdos881Order2.lean) is the proof (about 400 lines). The last theorem, `erdos_881_order_two`, is stated with the definitions of the [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) statement of #881 (commit `9097e2f`), specialised to k = 2.
- [erdos-881/lean/lefttosolve](erdos-881/lean/lefttosolve) holds the same proof in the file format of [Left to Solve](https://lefttosolve.com), where, as of 2 December 2026, #881 had orders 0 and 1 proved and everything from order 2 up listed as one open step.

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

**Update, 6 December 2026.** It was already known. Bruce Lee (GitHub: BruceLoveLee000) opened [formal-conjectures PR #7858](https://github.com/google-deepmind/formal-conjectures/pull/7858) on 8 November 2026 with a Lean proof of the same statement, also without minimality and with the same split on whether a difference recurs. The proof in this repository was found without knowledge of it, about three weeks later. Priority for the order-2 case is theirs.
