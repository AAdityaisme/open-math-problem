# Erdős #881 at k = 5 (w = 4): Lean port progress

Updated: 2026-12-09

**Status: DONE.** `Erdos881Low.erdos_881_counterexample_ge_five` is proved with no `sorry`, no
`native_decide`, no new axioms; it depends only on `[propext, Classical.choice, Quot.sound]`.

Checks (Lean at ~/.elan/bin):
- `lake build Erdos881Five` → `Build completed successfully`
- `grep -rn sorry Erdos881Five/` → empty
- `lake env lean CheckFiveAxioms.lean` → both `erdos_881_counterexample_ge_five` and
  `Erdos881Low.Five.residueTrap_five` print `[propext, Classical.choice, Quot.sound]`

## Layout
New library `Erdos881Five/` (a `[[lean_lib]]` with globs appended to lakefile.toml), namespace
`Erdos881Low.Five`; the final theorem is `Erdos881Low.erdos_881_counterexample_ge_five` in
`Erdos881Five/Statement.lean`. `Erdos881Low/` and `Erdos881/` are untouched, and the definitions
of `IsAsymptoticAddBasisOfOrder`, `IsMinimalAsymptoticAddBasisOfOrder` and `ResidueTrap` are
unchanged. `Tools`, `Filter` (`defect_filter`, Lemma `lem:filter`) and the k ≥ 6 `Statement` come
from `Erdos881Low` as imports. The 14 parameter-dependent modules are copies with
`hw : 5 ≤ w` → `hw : w = 4`, `(β, θ, γ) = (10, 11, 10w − 2 = 38)`, 256 → 1024, 512 → 2048.

## What changed relative to Erdos881Low (the three paper changes plus constants)
- Params / Params2: every numeric lemma is re-proved at w = 4 by powers of 2 (`K = 2^(10i)`,
  `E = 2^(38i − 5)`, `C1 = 2^100`, `D_E = 32`, `M_Q = 16`). New `ineq_Nc` (P_c count), `ineq_N4`
  carries 64 instead of 32 (four bad sub-events at 1/(32ν) each), and (N7) is the planted-label count.
- Phase: first-moment event B₁ removed. New event `Pd` (= P_c) with code type `PcCode`
  (representation, one of its labels, and either kind (c1) `Q z_o ∈ Old`, or kinds (c2)/(c3) as a
  `Fin 4` slot for `o` + 3 other atoms + optional pair of `Pc`). Per-code bound `phase_pc_code`
  via `phase_pc_two` (determinant ≠ 0 because the defect coefficients sum to at most 2 in absolute
  value, while a multiple t·1_R would sum to w·t with |w·t| ≥ 3). The Claim is `pc_lift` + `pc_encode`;
  the filter step is `Erdos881Low.defect_filter`.
- Plant: `plant_bad2` counts only codes with a planted label (`Fin 4` slot × label × 3 atoms);
  its deterministic case is `pl_full_group` + `pl_det_case` (groups of size 2, distinct groups, (R5)).
  `plant_no_sum` (P₃) uses size: two whole groups exceed `n < Q(D + 1)L`. `prop_plant` gains
  hypotheses `0 ∈ O`, `n < Q((D + 1)L)` and (R5).
- StagePre: `StagePreData` gains field `hTs_mem` (exports what `stage_T_exists` already proved).
- StagePlant: proves (R5) (`hR5`, Lemma `lem:R5`): both summands in O_ext fail by size
  (48·hmax ≤ L); one summand Qz puts z in T_stage via 5 elements of O_ext; two summands put z + z'
  in T_stage via 4; each contradicts `FF` for a multiset of 1 or 2 < w quotients. Also `hnb_lt`.
- Assembly: `residueTrap_five : ResidueTrap 5`. Statement: k = 5 from it, k ≥ 6 from
  `erdos_881_counterexample_ge_six`.

## Paper corrections found
None. Lean exposed no error in `order5-proof.tex`. Formalisation choices that differ from the text,
none of which changes the argument: (R5) is proved directly as `z ∈ T_stage` / `z + z' ∈ T_stage`
(the referee's minor note on Lemma R5's wording); the four B₄ sub-events are each bounded by
1/(32ν), which needs (N4) with 64 in place of the paper's split; the P_c code count is
`w K^w (|Old| + 4(|Old| + wK + 1)^3 (1 + |Pc|))`, bounded by `ineq_Nc` with `|Pc| ≤ σ`.
