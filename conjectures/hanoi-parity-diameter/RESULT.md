# hanoi-parity-diameter: diam(H̃_4^n) = A_n = a_n

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23. Target: scout-round4g #8. Nothing here has been committed, pushed or posted.

**Status: settled. `diameter_conjecture` is Lean-checked end to end with no hypothesis, using F. Norris's Conjecture 2 theorem for the lower bound.**

- **New here:** diam(H̃_4^n) ≤ a_n for every n, and "the conjecture ⇔ A_n = a_n for all n ≥ 1". Lean-checked with no hypothesis.
- **Used from someone else:** A_n ≥ a_n (Conjecture 2(a) of the same paper), proved in Lean by F. Norris,
  github.com/12fn/mehiri-parity-hanoi, commit 7dbba48d, Apache-2.0. **Any public claim must credit this.** It is the harder half.

## Statement vs source
Source: E.-M. Mehiri, arXiv:2510.22361v2, label `conj:diameter_equals_a_n` (TeX read in full for the parts below).

| Paper | Lean (`Conj/HanoiParityDiameter.lean`) |
|---|---|
| "For every integer n ≥ 1, the diameter of the state graph H̃_4^n is equal to the optimal number of moves for the full-tower transfer objective: diam(H̃_4^n) = A_n = a_n." | `∀ n, 1 ≤ n → (graph n).diam = A n ∧ A n = a n` |
| V: s ∈ {0,1,2,3}^n, d even ⇒ s_d ≠ 2 (O), d odd ⇒ s_d ≠ 1 (E) | `State n`; disc d is index d−1 |
| E: differ in exactly one disc d, i ≠ j, no k < d on peg i or j | `Adj`, `graph n : SimpleGraph` |
| A_n: least number of moves from all-N₁ to all-N₂ | `A n := (graph n).dist (tower1 n) (tower2 n)` |
| a_n = 2b_{n−1}+1, the system (b),(c),(d), initial values 0 and 1 | `a`, `b`, `c`, `d`, `h3` |

`SimpleGraph.diam` is 0 for infinite diameter; `ediam_ne_top` and `graph_connected` rule that out.

## Counting bar
1. Published as a conjecture by someone else: **yes** (above; also restated as open in the paper's conclusion).
2. Still open: **yes as far as checked** (log below).
3. Whole statement: **yes, using Norris's theorem for A_n ≥ a_n**. Our own work alone gives the upper half.
4. Lean, no `sorry`/`native_decide`/new axioms: **yes**, three standard axioms only.
5. Statement matches the source: yes, table above.

## Openness log (all 2026-12-23)
- **12fn/mehiri-parity-hanoi** (re-checked first; head 7dbba48d, 2026-12-23). README: "Mehiri's Conjecture 5 (diameter of the state
  graph) is not addressed", and it is listed under "What remains open". No branch, issue or Lean file mentions the diameter.
- **12fn/open-math-progress** (pushed today): its copy of that folder has no diameter claim. Its `cyclic-hanoi-diameter` page is a
  different graph (one-way ring; Berend–Sapir 2006). This author works on Hanoi diameters, so this is the most likely rival.
- **FlareZ123/sniper** (shared copy 45f5eec7c, 2026-12-19, 2,290 problem folders): 0 hits for 2510.22361, "mehiri", "tower(s) of hanoi",
  "four-peg", "4-peg". "Hanoi" hits are zero-forcing reconfiguration, plus one base64 blob. "parity-constrained" hits are in
  unrelated problem folders (judged by folder name).
- **trureturing mirror** and the **65 shared peer repos**: no hit for the id, "mehiri" or "parity-constrained" on this problem.
  Not refreshed by me (orchestrator's rule).
- **GitHub issues/PRs/repos/code**: Left to Solve #317312 and #317314 cover Conjectures 1 and 3 only (both open). Nothing on Conjecture 5.
  formal-conjectures: only Frame–Stewart (#10373, #10374).
- **Zenodo** API (4 queries), **web search** (2 queries), **OpenAlex**: no solution. Semantic Scholar and arXiv author listings gave nothing usable.
- **OEIS**, a_n and shifted or first-difference-style variants (5 queries): no matching entry.

## Numerics
All-pairs BFS: n = 5..9 gives 15, 23, 35, 53, 77 (mine); scout n ≤ 10, ending 113. Paper: n ≤ 8.

## Is it light?
The upper bound is a moderate argument: an induction in steps of 3 with 81 machine-found plans, and one real case (largest disc
moving to its parity peg). It is not deep. The lower bound is hard and is not ours.

## Lean
1. `Conj/HanoiParityDiameter.lean` (copy here, log `lean.log`): `dist_le_a`, `diam_le_a`, `conjecture_iff`,
   `conjecture_of_optimality`. 0 errors; axioms [propext, Classical.choice, Quot.sound]. The last one takes "A_n = a_n" as an
   explicit hypothesis, so this file alone does not prove the conjecture.
2. `full-build/Bridge_Hanoi.lean`: `conjecture_of_mehiri : Mehiri.Conjecture2 → DiameterConjecture`. Checked, same three axioms.
3. `full-build/Split_Full.lean`: `diameter_conjecture`, no hypothesis. Needs Norris's `Mehiri.conjecture2` rebuilt under our
   Mathlib. His 19 kernel runs need about 25-28 GB each at the large levels; this box has 15 GB. `Split_Basic.lean` proves that his
   `checkStep` follows from 77 small checks (`checkStep_of_split`), so each piece fits. Changes to his files are in
   `norris-7dbba48d.patch`; the 16 split certificate statements are textually identical to his.
   - **Done 2026-12-23 22:26.** All 16 split certificates (I4-I13, S0-S5), `Mehiri.conjecture2` and `diameter_conjecture`
     compile with 0 errors (`full-build/build.log`). The only `error`/STOP entries in that log are earlier failed attempts at `Forms`.
   - `full-build/final-axioms.log`:
     `'HanoiParityDiameter.diameter_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]`
     `'Mehiri.conjecture2' depends on axioms: [propext, Classical.choice, Quot.sound]`
   - Not in `Conj/`: the full theorem lives in the scratch folder, because it needs Norris's modules on the path. To rebuild: his
     repo at 7dbba48d, apply the patch, copy `lean2/Mehiri2/Run/I1..I3.lean` to `Mehiri2/RunI1..3.lean`, run `gen.py` and
     `finish.sh`. About 5.5 hours of wall time here, at most about 9 GB per file. The rebuild from a clean clone was not tested.
