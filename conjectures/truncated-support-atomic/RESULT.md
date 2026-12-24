# truncated-support-atomic: SETTLED (false as printed; exact correction proved)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23. Source: Ankita Dargad, Urban Larsson, *Partizan Subtraction with Full and Truncated Support*,
[arXiv:2607.27989v1](https://arxiv.org/abs/2607.27989) (only version), Open Problems, `con: AW of TS for all k<b-a`.

**Result.** The printed formula is right **unless a = 1 and (b−1−τ) divides b−1**. In that case the atomic weight is
exactly one less, for every heap n ≥ R. So the conjecture is false, and it is true for all a ≥ 2.
Smallest counterexample: TS₁(6; 1, 3) = {`*` | 0} = ↓. The formula gives 0; the atomic weight is −1.

Proof: [PROOF.md](PROOF.md). Lean: [TruncatedSupportAtomic.lean](TruncatedSupportAtomic.lean), log [lean.log](lean.log).

**Correction to the scout note.** It said the formula fails at a = 1. It fails only when (b−1−τ) | (b−1). For example it
holds at a = 1, b = 6, τ = 3. The scout's a = 1 failure is real, not an artifact.

## The five checks

- [x] **1. Published as open.** Quote (`main.tex`, section Open Problems):
  > Let $G=\ts_\tau(n;a,b)$ where $a<b$. If $\tau< (b-a)$, then for all $n\ge R_{\hbeta}$
  > $\aw(G)=-\left\lfloor \frac{n-R_{\hbeta}}{a}\right\rfloor$.

  The paper proves τ < (b−a)/2 and says "we conjecture that the formula remains valid for (b−a)/2 ≤ τ < b−a".
- [x] **2. Open as of 2026-12-23**, as far as the searches below show.
- [x] **3. Whole statement:** all a, b, τ, n in the conjecture's range, with an exact criterion (`formula_iff`).
- [x] **4. Lean 4**, no `sorry`, `native_decide` or new axioms. `#print axioms`: propext, Classical.choice, Quot.sound.
- [x] **5. Lean statement matches the source** (next table).

## Side by side

| Source | Lean |
|---|---|
| Heap of n; S_L = {1..a}, S_R = {τ+1..b}; a, b, τ positive | `ts a b t n`; `isL_ts`, `isR_ts` state the options exactly |
| Normal play, outcome classes | `wins g p` (a player who cannot move loses), `outcome g` |
| Disjunctive sum; `*n`; ↑ = {0 \| `*`}; ↓ = {`*` \| 0}; n·↑ | `add`, `star`, `up`, `down`, `mulUp` |
| Birthday: height of the literal game tree | `birthday` |
| G =☆ H: o(G+X+☆) = o(H+X+☆) for every X, ☆ a nimber of birthday larger than that of the games added to it | `FarEq G H`, with that birthday condition for both `G+X` and `H+X` |
| aw(G) = w if G =☆ w·↑ | `HasAtomicWeight G w` for integers w |
| R = ⌊(b−a)/(b−a−τ)⌋(a+τ+1) | `R a b t` |
| The conjecture | `AtomicWeightConjecture`; `not_conjecture : ¬ AtomicWeightConjecture` |

Main theorems: `formula_iff`, `conjecture_of_two_le`, `atomicWeight_ts_exceptional`, `counterexample`, `not_conjecture`.

- "Every X" ranges over finite games.
- The paper allows w to be a game. Lean covers integers only, which is all the conjecture claims.
- The conjecture does not write τ ≥ 1, but the definition of TS requires it, so Lean assumes it.

## Is the proof light?

**The disproof is light:** it is one six-token heap, checkable by hand. **The theorem is moderate:** it needs an explicit
strategy for both players over all blocks, and a separate treatment of the case where a block has no L-heaps. It uses only
elementary induction, and the overall plan (two inequalities, induction on n) follows the paper's own proof for small τ.

## Openness log (2026-12-23)

| Where | Query | Found |
|---|---|---|
| arXiv | abstract page; v2 returns 404; API for "partizan subtraction", "atomic weight" + subtraction | only v1; no follow-up |
| trureturing mirror, all 69 folders of peers-shared (sniper and DeepMind included) | id, "partizan subtraction", "Ankita Dargad" (ripgrep, files up to 20 MB) | none |
| lean4human list | partizan, atomic weight, truncated support, Dargad | none |
| GitHub issues and PRs | id and three key-word queries | none |
| GitHub code | id | AlexenderSokolov/cross-theory-formal-database: opened; it reproduces the paper's own outcome lemma, not this conjecture |
| GitHub repositories | "partizan subtraction" | sen-ltd/partizan-subtraction: README has no mention of truncation, atomic weight or this paper |
| google-deepmind/formal-conjectures, Left to Solve | id, partizan | none |
| DataCite | id, title, key words | only the arXiv record |
| Zenodo | three queries | nothing relevant |
| Web | plain words plus authors | only the paper |

**Not completed today:** OpenAlex (daily budget used up) and Semantic Scholar (rate limited). The scout's earlier OpenAlex
search found no citing papers. cdev9/oeis-proof-notes could not be searched. Google Scholar and MathSciNet not checked.

## Numerical checks

- `crit.cpp` searches the literal game sums: 12,600 checks (a ≤ 8, three nimbers each), 0 failures of the criterion.
- `probe.py` computes canonical forms, with no code shared with the scout. It gives G(6) = {`*` | 0} for TS₁(6; 1, 3).

## Not done

No second-model referee. Nothing committed, pushed or posted. The authors have not been contacted.
