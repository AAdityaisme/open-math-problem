# Erdős Problem #881 is false at every order k ≥ 6 (Lean 4)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Status, 7 December 2026: machine-checked here; not yet reviewed by a mathematician.

```lean
theorem Erdos881Low.erdos_881_counterexample_ge_six :
    ∀ k : ℕ, 6 ≤ k →
      ∃ A : Set ℕ, 0 ∈ A ∧ IsMinimalAsymptoticAddBasisOfOrder k A ∧
        ∀ B ⊆ A, B.Infinite → ¬ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1)
```

The definitions are those of [max-otc/crx-erdos-881](https://github.com/max-otc/crx-erdos-881), which match `Erdos881.erdos_881` in Formal Conjectures. `MyCheck.lean` restates the theorem over Mathlib alone, with no project definitions, and derives it from the one above.

## Where this sits

| Order k | Answer | Source |
|---|---|---|
| 1 | yes | known |
| 2 | yes | Bruce Lee, [formal-conjectures PR #7858](https://github.com/google-deepmind/formal-conjectures/pull/7858) (Lean, 8 November 2026); also `../lean` here |
| 3, 4, 5 | open | |
| 6 to 16 | **no** | this folder (Lean) |
| 17 | no | Guillabert and Camelo, [crx-erdos-881](https://github.com/max-otc/crx-erdos-881) (Lean, 4 December 2026), [arXiv 2612.07791](https://arxiv.org/abs/2612.07791) |
| 18 and up | no | their Corollary 1.3 (dilation, on paper, 7 December 2026), which they credit to the preprint *Infinite deletions from asymptotic bases* (Anhui University); also this folder (Lean) |

Searched on 7 December 2026 for an earlier result below order 17: GitHub, arXiv, the web and the erdosproblems.com thread for #881. Found none that is checked. The thread has one post from May 2026 claiming "no" for every k ≥ 2; a reviewer reported major gaps the same day, and at k = 2 it contradicts the Lean-checked "yes". A separate group's agents began work on order 12 on 7 December (FlareZ123/sniper). The Anhui preprint is on ResearchGate, which could not be opened from here; it is described above as the Guillabert and Camelo paper describes it.

## Credit

The method is Guillabert and Camelo's: stages, the residue trap, phases with filtering, planting. Their paper says the counts of the method do not close below order 12. This folder is built on their code (Apache-2.0, see `LICENSE`) and imports their general modules unchanged.

What is new: the invariant "no repeated sums of up to 5 elements" is replaced by "no repeated sums of 2 elements" plus a shifted-relation condition on translator pairs; a batch of widely spaced helper elements chosen by the Chinese remainder theorem supplies what the stronger invariant gave; and planting uses groups of two sizes. With these the counts close for every order from 6 up. The method needs k ≥ 6, so orders 3, 4 and 5 need another idea. (Correction, 2026-12-09: order 5 is in `../lean-five`. Orders 3 and 4, and every higher order, are proved on paper in Xiao-Hui Yan's preprint [arXiv 2612.11282](https://arxiv.org/abs/2612.11282), submitted 2026-12-07 about three hours before this folder was committed; it uses triples of deleted elements. This folder is an independent Lean-checked proof, not a first proof.)

The argument, the paper proof (`../lower-orders-proof.tex`) and the Lean code were produced by AI models (Claude, Gemini and GPT) in a process directed by Aadi. Two AI referee reports are in `../lower-orders-referee.md` and `../lower-orders-referee-2.md`; the first refereed the sketch in `../lower-orders-notes.md` and found five errors, all repaired in the proof.

## Check it

```
git clone https://github.com/max-otc/crx-erdos-881 && cd crx-erdos-881
git checkout 67e128c4b1e5a76d56a3d59e3d599451f6d07fd6
cp -r <this folder>/Erdos881Low . && git apply <this folder>/lakefile.patch
lake exe cache get && lake build Erdos881Low
lake env lean <this folder>/MyCheck.lean
```

Result of that sequence on 7 December 2026, after deleting the build outputs of every `Erdos881Low` module and rebuilding them: build succeeds, no `sorry` in `Erdos881Low/`, and

```
'my_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos881Low.erdos_881_counterexample_ge_six' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Not done: an independent check through Palomar's comparator, which Formal Conjectures requires before it links a proof. A run of `leanchecker` over the 16 modules was stopped after 41 minutes at 9.4 GB on a 15 GB machine without a result; it needs a larger one.

## Files

16 modules, 8,273 lines. `Tools` (B₂ sets, lacunary cancellation, shifted relations, translators), `Params`, `Params2` (constants and every numerical inequality, for all w = k − 1 ≥ 5), `Phase`, `Level`, `Run` (covering levels), `Plant` (planting), `StagePrep`, `StageHeads`, `StagePre`, `StageR4`, `StageCover`, `StagePlant`, `Stage` (one stage), `Assembly`, `Statement` (the theorem).
