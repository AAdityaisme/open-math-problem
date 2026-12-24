# Inverse Treblecross: the paper's other open statements

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23. Not committed, pushed or posted. No outside referee has read this yet.

**Verdict.** `conj:cover` is proved in full. The splitting rule, which the paper leaves open, is proved for every i and
all segments. One of the paper's four observed rules is false. `conj:preperiod` is only partly proved.

Source: Kai Liang and Muxi Li, *A Weak Solution of Inverse Treblecross*, [arXiv:2604.16759v2](https://arxiv.org/abs/2604.16759),
file `openprob_new.tex`. v2 (2026-10-16) is the latest version; v3 returns 404.
Proof: [PROOF.md](PROOF.md). Lean: [InverseKcrossRest.lean](InverseKcrossRest.lean), log [lean.log](lean.log).

## Every open statement in the paper

| # | Statement | Status here | Lean theorem |
|---|---|---|---|
| 1 | `conj:cover`: which `[aXb]` have G ≤ 1 | **Proved, all a, b** | `conj_cover`, `conj_cover_two` |
| 2 | Splitting rule, all i ("remains open") | **Proved** | `splitting_rule` |
| 3 | `G([8Xu]) = G([2Xu])` | Proved | `absorb_eight` |
| 4 | `G([X7Xu]) = G([2Xu]) ⊕ 1` | Proved | `absorb_seven` |
| 5 | `G([10u]) = G([5u]) ⊕ 1` | **False** | `ten_five_false` |
| 6 | `conj:preperiod` | **Partial**: a mod 10 not in {1, 4, 6, 9} | `preperiod_partial` |
| 7 | `conj:k_odd` | Proved earlier, `../inverse-kcross-odd/` | `inverse_kcross_odd` |
| 8 | Even k > 2: is the empty-board sequence eventually periodic? ("unknown") | Not attempted. It is a question, not a conjecture | – |
| 9 | "A unified algebraic framework" for the prefix rules; circular boards with l ≡ 1, 9 (mod 10) | Not attempted, no precise claim to settle | – |

## Side by side

**1. `conj:cover`**

> For all single-piece boards [aXb] with a,b ≥ 2, the regular set R contains every state with G ≤ 1, except the
> isolated states [1X1], [1X4], and [4X4] (up to left–right reflection), which have value 1 and lie outside R.

```lean
theorem conj_cover :
    (∀ a b, sg 3 (a + b + 1) {a} ≤ 1 ↔
      InR a b ∨ (a, b) ∈ ({(1, 1), (1, 4), (4, 1), (4, 4)} : Set (ℕ × ℕ))) ∧
    ∀ a b, (a, b) ∈ ({(1, 1), (1, 4), (4, 1), (4, 4)} : Set (ℕ × ℕ)) →
      sg 3 (a + b + 1) {a} = 1 ∧ ¬ InR a b
```

- The source says a, b ≥ 2 but lists exceptions with a = 1. We prove it for all a, b ≥ 0, which covers every reading;
  `conj_cover_two` is the a, b ≥ 2 case, where only `[4X4]` is left.
- `sg 3 n S` is the value from the accepted `InverseKcrossOdd.lean`: n cells, occupied set S, no 3 in a row.
- `InR a b` copies `def:regular_states`: `χ₂(a)χ₂(b) = ±1`, or `[X6̄]`, `[6̄X]`, `[X1̄]`, `[1̄X]`.
- DeepMind's `ConjCover` also quantifies over empty boards. These are all regular, so nothing is added.

**2–5. The four rules**

> computational data supports the following structural simplifications for arbitrary segments u and v: [the four rules]
> We have proved the base case i=0 of the central splitting rule […]; proving the general cases and finding a unified
> algebraic framework for these prefix reductions remains open.

```lean
theorem splitting_rule (i : ℕ) (u v : Board)
    (h : Legal (u ++ true :: (e (5 * i + 4) ++ true :: v))) :
    G (u ++ true :: (e (5 * i + 4) ++ true :: v)) =
      G (u ++ true :: e 2) ^^^ G (e 2 ++ true :: v) ^^^ (i % 2)
theorem ten_five_false :
    Legal ceU ∧ G (e 10 ++ ceU) = 0 ∧ G (e 5 ++ ceU) = 0 ∧
      ¬ ∀ u : Board, Legal u → G (e 10 ++ u) = G (e 5 ++ u) ^^^ 1
```

- `true` is a piece, `e n` is n empty cells, `G L = sg 3 L.length (occ L)`, and `Legal` means no three pieces in a row.
- Counterexample: `u = .X...X........X`, where both boards have value 0. The shortest has 14 cells: `....X........X`,
  values 6 and 5. The rule does hold if u starts with c empties then X, c ≡ 0, 2, 3 (mod 5) (`half_period_end`).

**6. `conj:preperiod`**: `G([aX(b+5)]) = G([aXb]) ⊕ 1` for b > b_a, with b_a = 5 for a in {1, 4} and 0 otherwise.
We prove it with b_a = 0 for a mod 10 in {0, 2, 3, 5, 7, 8}. The other rows match by computation up to 43 cells.
DeepMind already showed that the literal "minimal b_1 = 5" fails (4 also works).

## Counting bar

- [x] **1. Published as open.** Quotes above. #1 is a named conjecture; #2 is described as open in the text.
- [x] **2. Still open on 2026-12-23**, as far as the searches below show.
- [x] **3. Whole statement settled** for #1–#5. **Not** for #6.
- [x] **4. Lean.** Exit 0; no `sorry`, no `native_decide`. `#print axioms`: propext, Classical.choice, Quot.sound.
  The two finite tables use `decide +kernel`, which the kernel evaluates and which adds no axiom.
- [x] **5. Statements match**, as shown above.

## How much is it worth?

- **#1 `conj:cover`: not light.** It needed the seven gap laws, proved by a joint induction. Suggested count: one.
- **#2 splitting rule: not light, but it shares its proof with #1.** Whether it is a second count or part of the same
  one is a judgement call, since the paper calls it an observed pattern and never labels it a conjecture.
- **#3, #4: light.** They are the cases n = 8 and n = 7 of the laws.
- **#5: light.** A small computed counterexample to an observation.
- **#6: partial, does not count.**

## Openness log (2026-12-23)

| Where | Query or file | Found |
|---|---|---|
| arXiv | v1, v2, v3 pages; API `all:treblecross` | v2 is latest; the only paper returned |
| Citing papers (OpenAlex) | 2608.13273, `article_en.tex:239-240` | opened: only quotes the empty-board result |
| Papers citing that one | 2611.29198, 2612.33204 | searched the source for "treblecross" and 2604.16759: no hit |
| google-deepmind/formal-papers-2026 | `arxiv/2604.16759`, last commit 2026-12-07 | opened `OpenProblems.lean`: `ConjCover` and `ConjPreperiod` are only stated. The rules are not covered beyond i = 0 |
| google-deepmind/formal-conjectures | "treblecross", code and issues | nothing |
| trureturing mirror | HEAD 6de3873d2: id, "treblecross", both authors | nothing |
| Left to Solve | "treblecross", "2604.16759", issues and PRs | nothing |
| All of GitHub | code, PRs, repos: "treblecross", "inverse treblecross", id | hobby games, an RSS dump and the DeepMind folder; repos judged by title and description |
| Six solver repos | "treblecross" code search | nothing |
| Zenodo | "treblecross", id, "inverse treblecross" | 0 hits for the first two; the last matches unrelated words |
| Web | two searches | only the paper itself |

Not checked: Google Scholar, and cdev9/oeis-proof-notes and the other OEIS-only repos (no OEIS entry is involved here).

## Checks anyone can rerun

- `python3 checks/verify.py` (~15 s): plain search with no gap laws. Confirms the counterexample and the exact
  exception list on all 406 boards `[aXb]` with at most 28 cells.
- `checks/check_replies.py`: 7,682 cases of the written strategy against exact values (build line in the file).
- `python3 checks/gen_tables.py`: regenerates the two Lean tables.
- `cd /Users/aadi/code/conjectures-lean && lake build Conj.InverseKcrossOdd && lake env lean Conj/InverseKcrossRest.lean` (~1 min).

## What blocks the rest of `conj:preperiod`

Rows a ≡ 1, 6 (mod 10) look reachable: up to 38 cells their proof needs about 120 types of board, and that number had
almost stopped growing. The block a, b ≡ 4, 9 has values 4 and 5. Its proof needed over 1,300 types with up to 8 gaps,
and the number was still jumping at 34 cells. It needs a new idea or a much larger certificate.
