**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Status: SETTLED (proved, Lean-checked), 2026-12-23. The proof is light.** For the greedy sequence A377980, |a(n) − n| is a Jacobsthal number for every n ≥ 0. Nothing has been committed, posted or published.

# naf-jacobsthal: OEIS A377980 (Rémy Sigrist, 28 Dec 2024)

**Mechanism.** The sequence is a row of fixed points and swaps. If the next free index s has no −1 in its nonadjacent form (NAF), then a(s) = s. Otherwise, let k be the place of its highest −1. Then a swaps the next J numbers with the J after them, where J = A001045(k+1). The first J all share the −1 at place k, so none can be matched inside that block. Shifting by J removes every −1 at or below place k. Full proof: `PROOF.md`.

## The five checks

- [x] **1. Published as open by someone else.** [A377980](https://oeis.org/A377980), comment by the author: "Empirically, for any n >= 0, abs(a(n) - n) belongs to A001045."
- [x] **2. Still open on 2026-12-23**, as far as the log below reaches. Nothing found that settles it.
- [x] **3. Whole statement settled.** All n ≥ 0, no exceptions.
- [x] **4. Lean 4 proof** of the full statement: no `sorry`, no `native_decide`, no new axioms (`lean.log`).
- [x] **5. Lean statement matches the source.** Side by side below.

## Side by side

| Source | Lean (`NafJacobsthal.lean`) |
|---|---|
| A184616: "Negated negative parts of the nonadjacent forms" | `neg`, a recursion on n mod 4. `neg_spec` proves `(∃ p, IsNAF p q n) ↔ q = neg n`. `IsNAF` is literal: p − q = n, no place is both +1 and −1, no two adjacent places are nonzero |
| "sequence of distinct nonnegative integers such that for any n >= 0, the binary expansions of A184616(n) and A184616(a(n)) have no common 1's" | `Admissible b := Function.Injective b ∧ ∀ n, neg n &&& neg (b n) = 0` |
| "Lexicographically earliest" | `LexEarliest b := Admissible b ∧ ∀ c, Admissible c → c = b ∨ ∃ n, (∀ i < n, b i = c i) ∧ b n < c n` |
| the greedy rule (Sigrist's PARI program) | `a n := sInf {m \| (∀ i : Fin n, a i ≠ m) ∧ neg n &&& neg m = 0}`. `lexEarliest_iff` proves `LexEarliest b ↔ b = a` |
| A001045: Jacobsthal numbers | `jacobsthal`: 0, 1, then J(n+2) = J(n+1) + 2J(n) |
| "for any n >= 0, abs(a(n) - n) belongs to A001045" | `theorem sigrist_A377980 (b) (hb : LexEarliest b) (n) : ∃ k, \|(b n : ℤ) - n\| = jacobsthal k` |
| "A self-inverse permutation of the nonnegative integers" (stated as fact, no proof given) | `theorem a_involutive : Function.Involutive a` |

The entry's formula "a(n) <= 2^k iff n <= 2^k" is not needed and is **not** proved here.

## Lean status

`lake env lean Conj/NafJacobsthal.lean` exits 0 (`lean.log`). The file is copied here from `/Users/aadi/code/conjectures-lean/Conj/`. An earlier rerun was killed by its own 100 s limit on the busy box; the logged rerun, with a 500 s limit, took 75 s.

```
'NafJacobsthal.neg_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'NafJacobsthal.lexEarliest_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'NafJacobsthal.a_involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
'NafJacobsthal.sigrist_A377980' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Numerical check

`python3 check.py b377980.txt b184616.txt` (the two OEIS b-files) passes:
- `neg` equals all 8,193 terms of A184616's b-file.
- The greedy sequence equals all 8,193 terms of A377980's b-file.
- The block rule equals the greedy sequence for n ≤ 16,384.

## Openness log (2026-12-23)

| Where | Query | Result |
|---|---|---|
| OEIS A377980, history | live entry; revision history | Still "Empirically". Last published edit is #12, 30 Dec 2024 |
| OEIS A184616, A184615, A184617, A377477, A380122 | comments, links and formulas | No statement about A377980. Reitwiesner 1960, linked from A184615, was **not opened** |
| Arndt, *Matters Computational*, pp. 61–62 | read | Defines the NAF and gives the conversion code. No greedy sequence |
| trureturing mirror, dev `ed770513` | A377980, A184616 | No match |
| Solver repos, `peers-2026-12-23.log` | cloned, grepped both A-numbers | No hits, including `wj2007123/oeis-walnut-proofs`, both `oeis-conjecture-proofs` and `joaquimmj/oeis-conjectures` |
| `cdev9/oeis-proof-notes` | clone, GitHub API | 404, **not checked** |
| `google-deepmind/formal-papers-2026` | GitHub code search only; the clone timed out | No match (weaker check) |
| GitHub code, PRs, issues, repos | A377980; A184616; "nonadjacent form" with greedy or Jacobsthal | Only definitions of A184616 and hash collisions |
| Left to Solve; formal-conjectures | A377980; "nonadjacent" (Left to Solve only) | Nothing related |
| arXiv API | "nonadjacent form" + permutation; Jacobsthal + greedy; "greedy permutation" + Shallit | Nothing related |
| Shallit [2308.06544](https://arxiv.org/abs/2308.06544), [2309.02765](https://arxiv.org/abs/2309.02765) | text search: nonadjacent, Jacobsthal, Sigrist, the A-numbers | No hits |
| [Walnut papers list](https://cs.uwaterloo.ca/~shallit/walnut-papers.html) | permutation, nonadjacent, Jacobsthal, Sigrist | One unrelated title (Fibonacci-like partitions) |
| Zenodo API | A377980; A184616; NAF + permutation, greedy, Jacobsthal | 0 hits on the A-numbers; top titles for the rest unrelated |
| Web search | three queries, one aimed at Zenodo | Only the OEIS entry itself |

Google Scholar was not searched; it rejected every query in the 4c literature screen.

## How much is this worth

**Light.** The proof is about a page: three short lemmas on residues modulo powers of 2, then an induction over blocks. No new method. The set where a digit is −1 is an interval modulo a power of 2, which is an easy fact about the NAF. The claim probably could also be checked in Walnut, since the block rule looks automatic; I did not try. What is new, as far as I found, is the exact block-swap description, which gives both the conjecture and the self-inverse property.
