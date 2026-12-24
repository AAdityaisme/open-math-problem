# Erdős Problem #881 is false at every order k ≥ 5 (Lean 4)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Status, 9 December 2026: machine-checked here; refereed by one AI model; not yet reviewed by a mathematician.

```lean
theorem Erdos881Low.erdos_881_counterexample_ge_five :
    ∀ k : ℕ, 5 ≤ k →
      ∃ A : Set ℕ, 0 ∈ A ∧ IsMinimalAsymptoticAddBasisOfOrder k A ∧
        ∀ B ⊆ A, B.Infinite → ¬ IsAsymptoticAddBasisOfOrder (A \ B) (k + 1)
```

Order 5 is new here. Orders 6 and up are the result in [`../lean-lower`](../lean-lower/README.md), which this folder imports. Orders 3 and 4 remain open; order 2 is "yes".

**Correction, 2026-12-09 (evening).** Orders 3 and 4 are not open, and order 5 was not new as an existence result: Xiao-Hui Yan's preprint [arXiv 2612.11282](https://arxiv.org/abs/2612.11282) (submitted 2026-12-07) proves a negative answer on paper at every order k ≥ 3. This folder is an independent, Lean-checked proof for k ≥ 5. The preprint is not peer reviewed or machine-checked.

## What changed to reach order 5

The order-6 proof uses w = k − 1 and needs w ≥ 5 at three steps. At w = 4:

1. **Random phase.** The count that avoided every repeated-sum relation no longer closes. The phase now discards any label value that appears in such a relation (`Erdos881Low/Filter.lean`, `defect_filter`), and a new event bounds how many targets lose coverage that way. Exponents become (β, θ, γ) = (10, 11, 38).
2. **Planting, constant multiplicities.** Two planted groups together already exceed the target, so the old inequality 2(w − 2) > w is not needed.
3. **Planting, groups of size 2.** A new hypothesis (R5) covers the remaining case, and the stage proves it.

Paper proof: [`../order5-proof.tex`](../order5-proof.tex). Referee report (Gemini, no fatal or major finding, three wording slips since fixed): [`../order5-referee.md`](../order5-referee.md). Exact check of the numerical inequalities: [`../order5-check-ineq.py`](../order5-check-ineq.py). Lean found no error in the paper proof.

## Credit

The method is Guillabert and Camelo's ([crx-erdos-881](https://github.com/max-otc/crx-erdos-881), Apache-2.0, order 17). The argument, paper proof and Lean code here were produced by AI models (Claude wrote them, Gemini refereed) in a process directed by Aadi.

## Check it

```
git clone https://github.com/max-otc/crx-erdos-881 && cd crx-erdos-881
git checkout 67e128c4b1e5a76d56a3d59e3d599451f6d07fd6
cp -r <repo>/erdos-881/lean-lower/Erdos881Low . && git apply <repo>/erdos-881/lean-lower/lakefile.patch
cp <this folder>/Erdos881Low/Filter.lean Erdos881Low/ && cp -r <this folder>/Erdos881Five .
git apply <this folder>/lakefile-five.patch
lake exe cache get && lake build Erdos881Five
lake env lean <this folder>/MyCheck5.lean
```

Result on 9 December 2026, after deleting every build output of `Erdos881Five` and rebuilding: build succeeds (8,967 jobs), no `sorry` in `Erdos881Five/` or `Filter.lean`, and

```
'my_check5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos881Low.erdos_881_counterexample_ge_five' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`MyCheck5.lean` restates the theorem over Mathlib alone, with no project definitions, and derives it from the one above. The original authors' files and the 16 order-6 modules are unchanged.

Not done: `leanchecker`, Palomar's independent comparator, review by a mathematician.

## Files

15 modules, 7,374 lines, in namespace `Erdos881Low.Five`: the 14 parameter-dependent modules of the order-6 proof restated at w = 4 (`Params`, `Params2`, `Phase`, `Level`, `Run`, `Plant`, `StagePrep`, `StageHeads`, `StagePre`, `StageR4`, `StageCover`, `StagePlant`, `Stage`, `Assembly`) and `Statement`. `PROGRESS.md` lists every change against the order-6 code.
