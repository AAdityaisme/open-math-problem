# A245920, A245922, A245977, A245979 (limit-reversing the Fibonacci word)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23. Status: **all four claims proved in Lean, but two of them already follow from a 2014 theorem.**
Not published, not posted, not committed.

| Claim | Who | Verdict |
|---|---|---|
| A245922, A245979: every gap is a Fibonacci number | Kimberling, 2014 | **Already settled** by the brief's "a general theorem that implies the claim" rule. See "Prior work". |
| A245977 = A082389(n+2) = A059426(n+1) | Mathar, 2014 | **Settled here.** No earlier proof found. |
| A245920 = first differences of floor(φn + c), c ≈ 0.4215 | Zabolotskii, Jul 2026 | **Settled here, mostly classical.** Known theory gives "floor or ceiling"; the new step excludes the ceiling-only case. |

**Counting advice:** at most one family, resting on Mathar's A245977 and the floor formula. Do not announce the Fibonacci-gap part as new.

## Statement against source

| Source (OEIS, opened 2026-12-23) | Lean |
|---|---|
| A014675: `a(n) = floor((n+2)*phi) - floor((n+1)*phi)`, offset 0 (its %F line) | `fibWord` |
| A245920: `m(1)` is the least `i > m` with `(s(i-k),...,s(i)) = B(m,k)`; then the block grows one term to the left, and so on | `IsIndexSeq S m₀ k m` |
| "the limit of B'(n) is defined; we call it the limit-reverse" | `IsLimitReverse S k m L`: every reversed block is a prefix of `L` |
| (implicit) these exist | `existsUnique_indexSeq`, `existsUnique_limitReverse`, every start block |
| A245922: "It appears that every term is a Fibonacci number (A000045)." | `A245922_fibonacci` (`m₀ = 0, k = 0`) |
| A245979: "It appears that every term is a Fibonacci number, as in A000045." | `A245979_fibonacci` (`m₀ = 3, k = 1`) |
| the same, every start block | `gaps_are_fibonacci` |
| A245920: "It seems that the sequence is Sturmian, being the first differences of floor(phi*n + c), where c is approximately 0.4215." | `A245920_sturmian` (exists `c`); every start block: `limitReverse_sturmian` |
| A245977: "Apparently a(n) = A082389(n+2) = A059426(n+1)." | `limitReverse_two_three : L n = fibWord (n + 2)` |

Three points the Lean file does not cover:
- **The value of c.** Lean proves that `c` exists. The bracket `0.421458 ≤ c < 0.421499` comes from 30,000 steps in 400-digit integer
  arithmetic (`checks/bracket.py`). It uses Theorem A to test only Fibonacci shifts. No closed form for `c` was found.
- **A014675 as a morphic word.** The file starts from the floor formula in the entry, not from `1→2, 2→21`.
- **A059426.** `A082389(n+2) = fibWord(n+2)` by A082389's own definition. The A059426 half also needs Dekking's 2018 comment in A026273,
  which shows A059426 is A014675 shifted by one.

## The five checks

- [x] **1. Published as open.** Quoted above. These are "it appears / seems / apparently" remarks, not named conjectures.
- [ ] **2. Open today.** A245977 and A245920: nothing found. **A245922 and A245979: no**, see below.
- [x] **3. Whole statement.** Yes, apart from the numerical value of `c`, which is computed and not in Lean.
- [x] **4. Lean.** No `sorry`, `native_decide` or new axioms. All 8 printed theorems use `propext, Classical.choice, Quot.sound`.
- [x] **5. Statement matches.** Table above.

## Prior work

- **Huang and Wen, "Gap Sequence of Factors of Fibonacci Sequence", arXiv:1404.4269 (text opened).** Theorem 2.1 ties the occurrences of any
  factor (four short ones aside) to those of its singular kernel `s_k`, at a fixed offset. Proposition 1.7, from Wen and Wen, says consecutive
  `s_k` are separated by `s_{k+1}` or `s_{k−1}`. As `|s_k|` is a Fibonacci number `f_k`, the return distance is `f_k + f_{k±1}`, again a
  Fibonacci number. The paper does not state this corollary or mention the OEIS entries. The inference is mine, one line long.
- **Mechanical words.** arXiv:1801.09203, section 2.2 (opened) recalls that every Sturmian word is a lower or upper mechanical word (floor or
  ceiling). It does not say which one occurs here.

## Lean

`/Users/aadi/code/conjectures-lean/Conj/LimitReverseFibonacci.lean` (1,125 lines), copied here with the full log `lean.log`: exit 0.
sha256 `e701f2720b78f571d53c1ebff45b4e8bbfcacc186e2d8a0b7ef0bfaf57af09f8`.

## Numerical checks (`checks/`)

- `explore.py`: straight from the definition by string search, 10 start blocks, 499 gaps each, all Fibonacci.
- `check2.py`: the exact run reproduces all OEIS data for A245920, A245921, A245922, A245977, A245978 and A245979, and Mathar's two sequences.
- `mathar.py`: `m(F_q − 5) + 5 = F_{2q−4}` for `q = 5..20`.

## Openness log (2026-12-23)

| Where | Query | Result |
|---|---|---|
| OEIS | live text of the 6 entries plus A241422, A246127, A082389, A059426, A014675, A026273; revision lists of A245920, A245922, A245977, A245979 | remarks still "appears / seems / apparently"; no proof or paper linked |
| arXiv | "limit-reverse" + Fibonacci; "Fibonacci word" + Kimberling; "return words" + Fibonacci; 2610.04842 full text searched | 2610.04842 covers other Kimberling entries; Huang and Wen found by web search |
| Web | 5 searches, one in extended mode, incl. a plain-words description and Zenodo | no proof |
| Zenodo API | the 6 A-numbers; "limit-reverse"; "Fibonacci word"; "Sturmian" + OEIS; "return words"; Kimberling + OEIS; OEIS proofs (newest 25) | 0 hits on the A-numbers. Text of 23112421 (306 conjectures), 23124804, 25365148, 24916891 and 25468480 searched: no hit |
| GitHub issues and PRs | the A-numbers, "limit-reverse", "limit-reversing"; formal-conjectures, Left to Solve, trureturing | none relevant |
| GitHub code | A245920, A245922, A245977, A245979, "limit-reversing" | program and data mirrors only |
| ai4reason/oeis-atp-benchmark | A245920, A245977 | equalities of two machine-found programs, not these claims |
| facebookresearch/atlas-lean | PR 36432 (reversed Fibonacci substitution) | different statement: limits of `a→ba, b→a` |
| trureturing mirror (a80e893e7), 65 shared peer repos | A-numbers, "limit-reverse" | none |

**Not covered:** Google Scholar was not queried directly. Zenodo record 21995453 was judged by its title (A100434, A108211, A114362, A114831).
The other Zenodo and arXiv hits were screened by title.

## How hard is it

**Light to moderate.** The Fibonacci-gap part is light and known. Mathar's identity is a clean induction once `m(F_q − 5) = F_{2q−4} − 5` is spotted.
The one step with real content is excluding the ceiling case in Theorem B, which needs a norm argument in `ℤ[φ]`.
