# inverse-kcross-odd: SETTLED (proved, all odd k ≥ 3)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23. Source: Kai Liang, Muxi Li, *A Weak Solution of Inverse Treblecross*,
[arXiv:2604.16759v2](https://arxiv.org/abs/2604.16759) (v2 is the latest version), Section 5.3, `conj:k_odd`.

**Result.** For k = 2m+1 the empty strip of a cells has value (a − d(a)) mod 2, where a = q(3m+2) + r and
d(a) = 2q (r ≤ 2m) or 2q+1 (r ≥ 2m+1). Either player can force exactly d(a) empty cells at the end. The conjecture
follows. Proof: [PROOF.md](PROOF.md). Lean: [InverseKcrossOdd.lean](InverseKcrossOdd.lean), log [lean.log](lean.log).

## The five checks

- [x] **1. Published as open.** Quote (`openprob_new.tex`):
  > For Inverse $k$-cross with $k=2m+1$ ($m\ge 1$), the SG value of the empty board $[a]$ satisfies
  > $\mathcal{G}([a])\le 1$. Furthermore, $\mathcal{G}([2+3m+a]) = \mathcal{G}([a]) \oplus (m \bmod 2)$,
  > $\mathcal{G}([2+5m-a]) = \mathcal{G}([a]) \oplus (m \bmod 2)$.

  "Our main theorem establishes this conjecture for $m=1$ ($k=3$). If proven globally, …"
- [x] **2. Open as of 2026-12-23**, as far as the searches below show.
- [x] **3. Whole statement**, every m ≥ 1 and every a.
- [x] **4. Lean 4**, no `sorry`, `native_decide` or new axioms. `#print axioms`: propext, Classical.choice, Quot.sound.
- [x] **5. Lean statement matches the source** (next table).

## Side by side

| Source | Lean |
|---|---|
| Strip of a cells; a position is the set of X's | `S : Finset ℕ`, cells `range a` |
| A move is legal if it does not create k consecutive X's | `c ∈ moves k a S ↔ c < a ∧ c ∉ S ∧ NoRun k (insert c S)`; `NoRun k S := ∀ t, ∃ i < k, t + i ∉ S` |
| Sprague–Grundy value, normal play | `sg k a S = mex {sg k a (insert c S) : c a legal move}` |
| k = 2m+1, m ≥ 1 | `2 * m + 1`, `1 ≤ m` |
| G([a]) ≤ 1 | `∀ a, sg (2*m+1) a ∅ ≤ 1` |
| G([2+3m+a]) = G([a]) ⊕ (m mod 2) | `∀ a, sg (2*m+1) (2+3*m+a) ∅ = sg (2*m+1) a ∅ ^^^ (m % 2)` |
| G([2+5m−a]) = G([a]) ⊕ (m mod 2) | same, for `a ≤ 2+5*m` (the board length must be ≥ 0) |

DeepMind's formalization states the conjecture (`ConjKOdd`) with the same three clauses and the same bound on a, on
its own list-of-booleans board. I did not prove that my `sg` equals their `kCrossSgValue`.
`sg_empty` is the explicit formula, which is stronger than the conjecture.

## Openness log (2026-12-23)

| Where | Query | Found |
|---|---|---|
| arXiv abstract page | versions | v2 is the latest; its TeX still states the conjecture |
| google-deepmind/formal-papers-2026, `arxiv/2604.16759` | opened `OpenProblems.lean`, README | **States `ConjKOdd`; proves only m = 1 and a < k.** The scout missed this folder. OpenAlex dates it 2026-12-02 |
| Citing papers (OpenAlex; Semantic Scholar shows 0) | 1 found: Liang, [arXiv:2608.13273](https://arxiv.org/abs/2608.13273) | searched its TeX: cites only the k = 3 theorem, nothing on general k |
| arXiv API | `all:treblecross` | only the source paper |
| trureturing (fetched today) | id, "treblecross" | none |
| Left to Solve, google-deepmind/formal-conjectures | "treblecross" (also the id at Left to Solve), issues and PRs | none |
| GitHub-wide | code, issues, PRs, repositories | only the DeepMind folder is relevant |
| 64 solver repos (`peers_list.txt`) | file names and READMEs through the API, not full clones | none beyond DeepMind; `augusto-rehfeldt/seqforge-results` could not be read, and the DeepMind listing was cut off by the API |
| Zenodo | "Inverse k-cross", "Treblecross", id | none |
| OEIS | "treblecross"; the k = 5 sequence | no matching entry with a theorem seen |
| Web, plain words | misère Treblecross, 1D Notakto, avoiding k in a row on a strip | nothing on this game |

Not checked: Google Scholar, MathSciNet.

## Numerical checks

- Exact values by full search: k = 3 to a = 25; k = 5, 7, 9 to a = 26. All match the formula (`exact_table.cpp`).
- All 156 odd-k entries (k ≤ 13) of the paper's table match.
- The strategy was played against every opponent line, with one optional pass, for k = 3 (a ≤ 20), 5 (a ≤ 18) and
  7, 9, 11 (a ≤ 17). The final number of empty cells was d(a) every time (`check_strategy.cpp`).

## How light is it?

The proof is short (about a page) and elementary: a pairing-style strategy plus a count. The work was in finding the
right quantity, the number of empty cells at the end, in place of the paper's sign tables, which do not extend past
k = 3 because positions with unboundedly many separate runs appear. It also reproves the paper's main theorem.
It says nothing about even k, partly filled boards, or the paper's other two conjectures.
No human referee has read it.
