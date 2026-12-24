# xor-pfaffian: A359335 (Andrei Zabolotskii, 2022)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23
**Status: settled (proved for every n > 1, Lean-checked).** Not yet read by a second referee.

**How light is it?** Elementary, but not a one-liner. It is linear algebra only, about a page and a half. The one idea is
to put the matrix in a one-parameter family that halves exactly; after that it is induction and three explicit linear
solves. No deep theorem is used. A specialist in determinants could plausibly find it in an afternoon.

## The five checks

- [x] **1. Published as open by someone else.** [A359335](https://oeis.org/A359335), FORMULA: "It appears that for n > 1,
  a(n) / a(n-1) = 2 * (4*e(n)-1) / (2*e(n)-1), where e(n) = A006519(n)." Entry author: Andrei Zabolotskii, Dec 26 2022.
  The formula line is unsigned.
- [x] **2. Open on 2026-12-23**, as far as the searches below reach.
- [x] **3. Whole statement.** Every n > 1, plus the closed product and the positivity of a(n).
- [x] **4. Lean 4**, no `sorry`, `native_decide` or new axioms (`XorPfaffian.lean`, full log `lean-check.log`, exit 0).
- [x] **5. Statement match**, side by side below.

## Result

For n ≥ 1, a(n) = 3 · ∏_{j=2..n} 2(4e(j)−1)/(2e(j)−1), which is the conjectured ratio. Proof in [PROOF.md](PROOF.md).
Also proved: the same matrix with indices 0..2n−1 has determinant (∏_{j<n} g(j))², with g(0) = 1 and
g(j) = 2(4e(j)−1)/(2e(j)−1).

## Statement versus Lean

| OEIS | Lean |
|---|---|
| skew-symmetric 2n × 2n matrix, entries i XOR j for i < j, i, j = 1..2n | `M n : Matrix (Fin (2*n)) (Fin (2*n)) ℤ`: `(i+1) ^^^ (j+1)` if `i < j`, its negative if `j < i`, else 0 |
| a(n) = square root of the determinant | `a n = Real.sqrt ((M n).det : ℝ)` |
| e(n) = A006519(n), highest power of 2 dividing n | `e n = 2 ^ padicValNat 2 n` |
| for n > 1, a(n)/a(n−1) = 2(4e(n)−1)/(2e(n)−1) | `a359335 (n) (hn : 1 < n) : a n / a (n - 1) = 2 * (4 * (e n : ℝ) - 1) / (2 * (e n : ℝ) - 1)` |

- Indices are 1-based in OEIS. `Fin (2n)` starts at 0, hence the `+ 1`.
- `Real.sqrt` of a negative number and division by 0 are both 0 in Lean. `a_sq` rules both out: for all n, `0 < a n` and
  `a n ^ 2 = det (M n)`.
- `a_values` proves a(0..3) = 1, 3, 14, 84, matching the published data.
- The entry's programs use sign(i−j), the transpose of the matrix in the name. The determinant is the same.

```
'XorPfaffian.a359335' depends on axioms: [propext, Classical.choice, Quot.sound]
'XorPfaffian.a_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'XorPfaffian.a_values' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Numerics, exact arithmetic: ratio from elimination for 2 ≤ n ≤ 70 (`probe.py`); each lemma of the proof for small sizes and
u = 1, 2, 3, 4, 8 (`lemmas.py`); the closed product equals Robert Israel's whole b-file, n = 1..400.

## Openness checks (all 2026-12-23)

| Where | Query | Found |
|---|---|---|
| OEIS entry, revision #19 (2026-04-01) | full text; newest page of the history | formula still "It appears"; no proof. Only link is the b-file, only cross-reference A006519. Latest edits: b-file, author name |
| OEIS siblings | names file and search: determinant/permanent/Pfaffian with XOR, bitwise, nim, AND | A359335 is the only XOR-table determinant found |
| trureturing mirror (dev, fetched today) | A359335; XOR with determinant or Pfaffian | no A-number hit; the other hits are quantum, Cayley–Dickson and Lucas files, not opened |
| 66 peer solver repos (`peer-repos.log`) | exact A-number in file text and file names | 65 cloned today, 0 hits, including the entry author's `oeis-lean`, `Kazeshima/solved-problems`, both `oeis-conjecture-proofs`, `formal-conjectures`, `formal-papers-2026` |
| cdev9/oeis-proof-notes | clone and API | **not checked: 404, gone or private** |
| GitHub-wide | code, issues/PRs, repos, commits: A359335; xor pfaffian; xor determinant | only a PARI copy of the OEIS program |
| Left to Solve | A359335, skew-symmetric XOR, Pfaffian XOR | none on this sequence |
| Zenodo API | "A359335"; XOR+determinant+OEIS; Pfaffian+OEIS; nim-sum; Zabolotskii | nothing on this. 24916776 cites Zabolotskii; its A-numbers do not include this one |
| arXiv API | A359335; XOR matrix; bitwise+Pfaffian; nim-sum+determinant; OEIS determinant conjectures | nothing relevant by title. Fried, 2606.09913 (OEIS determinant conjectures) read for A-numbers and XOR: not covered |
| Web search | three phrasings | only the OEIS entry |

**Known tools.** The full 2^k × 2^k *symmetric* XOR table is diagonalised by Walsh–Hadamard. That does not apply directly
here, because the sign sgn(j−i) breaks the translation symmetry. Google Scholar was not searched.

## Files

`PROOF.md`, `XorPfaffian.lean` (same as `/Users/aadi/code/conjectures-lean/Conj/XorPfaffian.lean`), `lean-check.log`,
`probe.py`, `lemmas.py`, `peer-repos.log`.
