**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

settled (order k = 5 only, on paper): Erdős #881 has a negative answer at k = 5. Every step is written out in `order5-proof.tex`; one new lemma (the defect filter) is Lean-checked, the rest is not machine-checked, and no second model has refereed it. Orders 4 and 3: no progress, only obstructions.

Updated: 2026-12-09

## Statement

Erdős Problem #881 at order k = 5: is there a set A ⊆ ℕ with 0 ∈ A that is a minimal asymptotic additive basis of order 5 such that for every infinite B ⊆ A, A ∖ B is not an asymptotic basis of order 6? (Erdős asked whether every minimal basis has such a B; a set like this answers "no".)

**Claim (proved here, full argument written):** such a set exists, in both the exact-sum and the at-most-sum conventions. More precisely (Theorem 1.2 of `order5-proof.tex`): there is A ⊆ ℕ with 0 ∈ A, 5A ⊇ [t₀, ∞), and for every nonzero a ∈ A a private target n_a ∉ 6(A ∖ {a}), with the n_a pairwise distinct. Corollary 1.3 turns this into the #881 statement.

Together with our earlier k ≥ 6 result (`erdos-881/lower-orders-proof.tex`, Lean-checked in `erdos-881/lean-lower/`), the negative answer now holds on paper for every k ≥ 5.

## Prior art (checked 2026-12-09)

- formal-conjectures: PR #9223 (merged 2026-12-03) marks #881 disproved via k = 17. PR #7858 (open) is k = 2. Nothing on k = 3, 4, 5.
- Left to Solve: Erdos881 PRs #173921, #29485, #37839 and review issue #197502. Nothing on k = 3, 4, 5.
- arXiv:2612.07791 (Guillabert, Camelo, v1 2026-12-04): k = 17; their repo adds every k ≥ 17 by dilation (commit 654824c, 2026-12-07).
- github.com/LainVs/conjecture-obstructions lists 3 ≤ k ≤ 16 as open. zenodo.org/records/24659606 (Correia) treats only a binary-digit family.
- erdosproblems.com/881 and its forum returned HTTP 403 to automated fetches; not read.

## What the proof is

`order5-proof.tex` (compiles; 0 undefined references) is the refereed and Lean-checked k ≥ 6 proof with w = k − 1 = 4 and the three w ≥ 5 steps replaced:

1. **Phase (Proposition 4.1): filter instead of first moment.** At w = 4, K⁴ > hi(i), so a random phase cannot avoid every B₂ relation. New Lemma 3.8 (defect filter): if Old is B₂ and B₂^sh(Old, 𝒫) holds, then removing from Y every element lying in the support of a B₂ defect or a shifted defect of Old ∪ Y leaves Old ∪ Y° B₂ with B₂^sh. The phase discards those label values; a target u loses its representation only if some label of a representation of u is discarded, which is the new event P_c. P_c is a joint event of two linear equations: the representation sum (coefficient vector 1_R on the w = 4 labels) and the defect equation (coefficients multiples of Q, positive mass ≤ 2Q). The vectors are never proportional because a multiple t·1_R with t a nonzero multiple of Q has mass |4t| ≥ 4Q > 2Q. So P(P_c(u)) ≤ 5wK^w(|Old| + wK)³(1 + σ)/E². New exponents (β, θ, γ) = (10, 11, 38), i₀ = 100.
2. **Planting event P₃: size instead of 2(w − 2) > w.** Two whole planted groups sum to at least 2(D − ½)QL ≥ Q(D + 1)L > n.
3. **Planting event P₂ with groups of size 2.** If a B₂ relation contains a whole Type 1′ group (size w − 2 = 2) on one side, the other side is either a whole size-2 group with the same κ (impossible: groups are distinct) or a sum of two elements of O ∪ QX_s. New hypothesis (R5) excludes the latter, and Lemma 6.5 proves (R5) in the stage: Qκ = s + s′ forces κ minus one or two quotients into T_stage, which the stage avoids with sums of fewer than w = 4 quotients.

Everything else (residue trap, heads, filters H, T_stage, F, (R4), coverage, translators, assembly) is unchanged apart from constants (256 → 1024, 512 → 2048, D_E = 32, M_Q = 16, D = 64).

## Lean (checked)

- `lean/Erdos881Order5Filter.lean` (copy of `~/code/conjectures-lean/Conj/Erdos881Order5Filter.lean`): Lemma 3.8, the defect filter, as `defect_filter`, against Mathlib alone, with the B₂ and B₂^sh definitions copied verbatim from the k ≥ 6 Lean proof. Check: `cd ~/code/conjectures-lean && lake env lean Conj/Erdos881Order5Filter.lean` prints `'Erdos881Order5Filter.defect_filter' depends on axioms: [propext, Classical.choice, Quot.sound]`. No `sorry`, no `native_decide`.
- `lean/Filter-in-Erdos881Low.lean`: the same lemma inside a private copy of the k ≥ 6 project (`~/code/conjectures-scratch/erdos-881-order-5/lean/`, builds, same axioms), ready for a port.
- Audit of the k ≥ 6 Lean proof: 69 declarations take `5 ≤ w`. Outside the numeric inequality lemmas, it is used only in the phase (first-moment test), in `plant_bad2` (deterministic case, via `3 ≤ g`), in `plant_no_sum` (event P₃), and for `1, 2 < w` in (R4). These are exactly the places the paper changes; no hidden use turned up.

## Computations

`python3 check_ineq_w4.py` (copy in this folder) checks the appendix inequalities (N1)–(N8), (St1), (b), (c), the planted ranges and the P₃ size bound with exact integers at i ∈ {100, 101, 107, 300}: 76 checks, all pass. This only samples; the appendix proves each inequality for all i ≥ i₀.

## What failed or is blocked, so nobody repeats it

- **Why the design is Sidon-shaped (unproved observation, not a theorem).** In this design every k-fold representation forced for n_b − c (Type 1) uses b exactly once, so b + c ∉ 2(A ∖ {b}); over all stages this makes A nearly a Sidon set while wX covers each level. At w = 4 that is a Sidon-type basis of order 4, which the probabilistic method gives (Kiss, Rozgonyi and Sándor; Cilleruelo, arXiv:1304.5749). At w = 3 it would need a Sidon-type basis of order 3, which is the Erdős–Sárközy–Sós problem that Pilatte solved with non-probabilistic methods (arXiv:2303.09659, Compositio 2024). At w = 2 a Sidon set X has |X ∩ [1, N]| ≲ √N, so 2X misses a positive share of [N, 2N]: this design cannot reach k = 3 at all.
- **k = 4 (w = 3) with the same design.** Each target has K³ representations, so K³ ≫ ν·hi(i) = νΛ·lo(i); a fixed label value lies in a B₂ defect with probability about |Old|³/lo(i) ≥ K³/lo(i) ≫ Λ, so the filter would discard almost everything. Type 1′ groups would have size w − 2 = 1: the planted value is the fixed integer κ, with no free label for P₁–P₃. A different design is needed.

## Smallest open gap

- k = 5: none known on paper. Missing: a Lean check (port `erdos-881/lean-lower` to w = 4: new filter lemma and event P_c in `Phase.lean`, P₂/P₃ changes and (R5) in `Plant.lean`, Lemma R5 in `StageR4.lean`, constants in `Params*.lean`) and an independent referee.
- k = 4, k = 3: open. A k = 4 attempt would need a Pilatte-type order-3 covering with the residue trap, avoidance sets and planting on top, plus a new Type 1′ repair (groups of size 1 have no free label). k = 3 needs a design that is not Sidon-shaped.

## My probability that the claimed proof is correct

About 80% that `order5-proof.tex` is correct as written (a fixable slip would not change the result; I put about 90% on the theorem being true by this method). The unchanged parts are refereed and Lean-checked for k ≥ 6; the risk sits in the three new pieces (Lemma 3.8, event P_c and its use in step (vi), the P₂ deterministic case with (R5)), which I checked line by line twice but which no one else has read.
