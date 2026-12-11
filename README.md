<img src="assets/icon.svg" width="64" height="64" alt="">

# Open math problems, Lean-checked: Kimberling's 21 OEIS gap conjectures, and Erdős Problem #881 at order 2 and every order from 5 up

Created in [T3 Code](https://t3.codes).

## 9 December 2026: all 21 of Kimberling's OEIS gap conjectures, proved in Lean

In May 2019 Clark Kimberling added 21 conjectures to the OEIS, indexed by the guide entry [A325417](https://oeis.org/A325417). Each concerns a set built greedily ("a(n) is the least number not f(a(m)) or g(a(m)) for any m < n") and says that the gaps of the set, or of its complement, take only a short list of values. All 21 are proved here, each as one Lean 4 file ending in `theorem main`, checked by the Lean kernel with the standard axioms only and no `sorry`.

| Set | Avoids | Gaps of the set | Gaps of the complement |
|---|---|---|---|
| [A325417](https://oeis.org/A325417) | 2y, 3y+1 | [A325444](https://oeis.org/A325444) · [Lean](conjectures/route2/A325444/A325444.lean) | [A325445](https://oeis.org/A325445) · [Lean](frontier/lean/A325445.lean) |
| [A325419](https://oeis.org/A325419) | 3y, 2y+1 | [A325494](https://oeis.org/A325494) · [Lean](conjectures/kimberling/lean/A325494.lean) | [A325495](https://oeis.org/A325495) · [Lean](conjectures/kimberling/lean/A325495.lean) |
| [A077477](https://oeis.org/A077477) | 2y+1, 3y+1 | [A325496](https://oeis.org/A325496) · [Lean](conjectures/route2/A325496/A325496.lean) | [A325497](https://oeis.org/A325497) · [Lean](frontier/lean/A325497.lean) |
| [A325425](https://oeis.org/A325425) | 2y, floor(3y/2) | [A325518](https://oeis.org/A325518) · [Lean](conjectures/route2/A325518/A325518.lean) | [A325519](https://oeis.org/A325519) · [Lean](conjectures/kimberling/lean/A325519.lean) |
| [A325427](https://oeis.org/A325427) | 2y+1, floor(3y/2) | [A325520](https://oeis.org/A325520) · [Lean](conjectures/route2/A325520/A325520.lean) | not in the list |
| [A325429](https://oeis.org/A325429) | 3y, floor(3y/2) | [A325522](https://oeis.org/A325522) · [Lean](conjectures/route2/A325522/A325522.lean) | [A325523](https://oeis.org/A325523) · [Lean](conjectures/route2/A325523/A325523.lean) |
| [A325462](https://oeis.org/A325462) | 2y, 3y-1 | [A325526](https://oeis.org/A325526) · [Lean](conjectures/route2/A325526/A325526.lean) | [A325527](https://oeis.org/A325527) · [Lean](frontier/lean/A325527.lean) |
| [A325464](https://oeis.org/A325464) | 2y, 3y-2 | [A325528](https://oeis.org/A325528) · [Lean](conjectures/route2/A325528/A325528.lean) | [A325529](https://oeis.org/A325529) · [Lean](frontier/lean/A325529.lean) |
| [A325440](https://oeis.org/A325440) | 2y-1, 3y-1 | [A325530](https://oeis.org/A325530) · [Lean](conjectures/route2/A325530/A325530.lean) | [A325531](https://oeis.org/A325531) · [Lean](frontier/lean/A325531.lean) |
| [A325442](https://oeis.org/A325442) | 2y-1, 3y | [A325532](https://oeis.org/A325532) · [Lean](conjectures/kimberling/lean/A325532.lean) | [A325533](https://oeis.org/A325533) · [Lean](conjectures/kimberling/lean/A325533.lean) |
| [A325539](https://oeis.org/A325539) | 2y+1, 3y+2 | [A325541](https://oeis.org/A325541) · [Lean](conjectures/route2/A325541/A325541.lean) | [A325542](https://oeis.org/A325542) · [Lean](conjectures/route2/A325542/A325542.lean) |

- **Write-up:** [conjectures/kimberling/all-21-gap-conjectures.md](conjectures/kimberling/all-21-gap-conjectures.md). Paper proofs of the last five: [last-five-proofs.md](conjectures/kimberling/last-five-proofs.md), with a referee report by a different model ([REFEREE.md](conjectures/kimberling/REFEREE.md)).
- **Dates.** Sixteen were proved and made public here on 9 December 2026 at 11:30 PST (commit `54ad63b`). The last five (A325494, A325495, A325532, A325533, A325519) were proved and made public that evening.
- **Prior work, checked 9 December 2026.** The live OEIS page of each of the 21 still reads "Conjecture", with no proof or later comment. Searches of arXiv (by A-number and by description), GitHub code and Left to Solve found no proof of any of them. If you know of one, please open an issue.
- **Size.** These are light results: bounded-gap statements proved by case splits and short inductions, the longest about two pages on paper.
- **Proposed OEIS comments**, not yet submitted: [conjectures/kimberling/oeis-comments.md](conjectures/kimberling/oeis-comments.md).

Also proved in Lean the same day: three of R. H. Hardin's "Empirical" formulas for 3-step tour counts on an n × n board, [A187028](https://oeis.org/A187028), [A187047](https://oeis.org/A187047) and [A187508](https://oeis.org/A187508), as instances of one box-counting theorem ([frontier/lean/Tours3.lean](frontier/lean/Tours3.lean), [BoxCount.lean](frontier/lean/BoxCount.lean)).

Credit: Aaditya (Aadi) Sharma (GitHub [AAdityaisme](https://github.com/AAdityaisme)) directed the work; the proofs were found, formalised and cross-checked by AI models (Claude Fable 5.2, Claude Opus 5.5, Gemini 4 Hydrogen). Not reviewed by a mathematician yet.

## New, 9 December 2026: the answer is no at every order k ≥ 5

**Read this first (added 9 December, evening).** Yan's preprint [arXiv 2612.11282](https://arxiv.org/abs/2612.11282), submitted 7 December, proves on paper that the answer is no at every order k ≥ 3. What is here is a Lean-checked proof for k ≥ 5 by a different construction, found independently. Details in the correction further down.

```lean
theorem Erdos881Low.erdos_881_counterexample_ge_five :
    ∀ k : ℕ, 5 ≤ k →
      ∃ A : Set ℕ, 0 ∈ A ∧ IsMinimalAsymptoticAddBasisOfOrder k A ∧
        ∀ B ⊆ A, B.Infinite → ¬ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1)
```

Checked by the Lean 4 kernel, standard axioms only, no `sorry`: [erdos-881/lean-five](erdos-881/lean-five/README.md). Paper proof: [erdos-881/order5-proof.tex](erdos-881/order5-proof.tex). Order 5 is the new case; orders 6 and up are the 7 December result below, which the order-5 code imports. A one-minute film of the construction: [erdos-881/film/erdos881.mp4](erdos-881/film/erdos881.mp4).

Where this sits. Guillabert and Camelo disproved #881 at order 17 with a Lean proof on 4 December ([crx-erdos-881](https://github.com/max-otc/crx-erdos-881), [arXiv 2612.07791](https://arxiv.org/abs/2612.07791)); on 7 December they added every order from 17 up by a dilation argument on paper. Their paper says the counts of their method do not close below order 12. The proofs here use their method with a weaker invariant (no repeated sums of 2 instead of 5), which reaches order 6, and then discard the few label values that collide, which reaches order 5. They are built on their code. Orders 3 and 4 are still open; order 2 is "yes" (below).

Not reviewed by a mathematician yet. It was found and formalised by AI models (Claude, Gemini and GPT) in a process directed by Aadi.

## 7 December 2026: every order k ≥ 6

```lean
theorem Erdos881Low.erdos_881_counterexample_ge_six :
    ∀ k : ℕ, 6 ≤ k →
      ∃ A : Set ℕ, 0 ∈ A ∧ IsMinimalAsymptoticAddBasisOfOrder k A ∧
        ∀ B ⊆ A, B.Infinite → ¬ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1)
```

Lean: [erdos-881/lean-lower](erdos-881/lean-lower/README.md). Paper proof: [erdos-881/lower-orders-proof.tex](erdos-881/lower-orders-proof.tex).

## Also in this repository

- [conjectures](conjectures/README.md): the ledger for the results above (all 21 Kimberling gap conjectures and three Hardin tour counts), with what was checked for each and by which model. Eleven of the Kimberling proofs are in [conjectures/route2](conjectures/route2/SUMMARY.md), five in [frontier/lean](frontier/lean), five in [conjectures/kimberling/lean](conjectures/kimberling/lean).
- [frontier](frontier): two research notes. [PROGRAMME.md](frontier/PROGRAMME.md) asks when a statement about a recursively defined set of integers can be proved by a finite case split, and gives a certificate ("ghost") that it cannot; one such certificate is Lean-checked, the general equivalence is a paper proof. [CORPUS.md](frontier/CORPUS.md) measures what the tens of thousands of machine-checked proofs on [Left to Solve](https://lefttosolve.com) have in common. Both are unreviewed.
- [oeis-a350520](oeis-a350520/README.md): a Lean-checked proof of the power-of-2 step of Pfoertner's conjecture on self-compositions of polynomials over F_2 (OEIS A350520), with a paper proof of the full conjecture.

## The result

[Erdős Problem #881](https://www.erdosproblems.com/881) asks: if A is an additive basis of order k (every large enough integer is a sum of k elements of A), and A is minimal in the sense that removing any infinite subset destroys that property, must there be an infinite B ⊆ A such that A ∖ B is a basis of order k + 1?

**Proved here, and checked by the Lean 4 kernel: the answer is yes for k = 2.** In fact minimality is not needed:

> For every set A of natural numbers such that all but finitely many n are a sum of two elements of A, there is an infinite B ⊆ A such that all but finitely many n are a sum of three elements of A ∖ B.

**Not proved here: k ≥ 3.** This repository does not claim to solve #881.

**Update, 6 December 2026.** #881 as a whole now has a negative answer. Max Guillabert and C. Camelo give a counterexample of order 17 with a Lean proof ([crx-erdos-881](https://github.com/max-otc/crx-erdos-881)), and formal-conjectures marked the problem as disproved on 4 December ([PR #9223](https://github.com/google-deepmind/formal-conjectures/pull/9223)). Their proof was rebuilt for this repository at commit `67e128c`: it builds, and both theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. Neither result settles orders 3 to 16. This line used to say the problem as a whole was still open.

**Update, 7 December 2026.** Orders 6 to 16 are settled by the order-6 result above, and orders from 17 up by the dilation corollary in the Guillabert and Camelo paper. Orders 3, 4 and 5 are open.

**Update, 9 December 2026.** Order 5 is settled by the result at the top of this page. Orders 3 and 4 are open.

**Correction, 9 December 2026 (evening).** Orders 3 and 4 are not open, and the two lines above were wrong when written. Xiao-Hui Yan's preprint "Infinite deletions from asymptotic bases" ([arXiv 2612.11282](https://arxiv.org/abs/2612.11282), submitted 7 December 2026, 15:18 UTC) gives a negative answer on paper at every order k ≥ 3, by a different construction (the unreachable target belongs to a triple of deleted elements, not to one). It was submitted about three hours before the order-6 commit here. So the results on this page are independent, Lean-checked proofs for k ≥ 5, not first proofs; with Lee's order-2 result, 3 is the least order where the answer is no. The preprint is not peer reviewed and not machine-checked; an AI referee pass here found no gap ([conjectures/erdos-881-order-4](conjectures/erdos-881-order-4/RESULT.md)).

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
