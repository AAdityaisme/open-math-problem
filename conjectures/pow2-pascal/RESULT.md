# A307433 (Rémy Sigrist, 2019): SETTLED, true for all k > 0

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.
Updated: 2026-12-23

**Result.** For every k > 0, the first row of the triangle containing 2^k is row A206332(k). Proved on paper and in Lean.
Paper proof: [PROOF.md](PROOF.md). Lean: [Pow2Pascal.lean](Pow2Pascal.lean), log [lean.log](lean.log). Not posted anywhere.

**How deep is it? Light.** It is a one-page induction. If row N−1 is all ones, rows N … 2N−1 are two copies of rows 0 … N−1
with constant powers of 2 between them. The rest is bookkeeping about A206332. Schott's comment on the same entry already
draws this picture for m = 3, so the mechanism was visible; what was missing is a proof for all k. Present it as a small
settled OEIS remark, nothing more.

## The five checks
- [x] **1. Published as unproved by someone else.** https://oeis.org/A307433, %C line, Rémy Sigrist (author, May 05 2019):
  "Apparently, for any k > 0, the value 2^k first occurs on row A206332(k)." (His word is "Apparently", not "Conjecture".)
- [x] **2. Open today, as far as searched (2026-12-23).** No proof found; see the log and its gaps.
- [x] **3. Whole statement.** Every k > 0: 2^k occurs on that row and on no earlier row.
- [x] **4. Lean 4 / Mathlib, no sorry, no native_decide, no added axioms.** All four printed theorems depend only on
  `[propext, Classical.choice, Quot.sound]`.
- [x] **5. Statement matches.** Side-by-side below.

| OEIS | Lean |
|---|---|
| A307433: Pascal's triangle; "If the sum of the two numbers above in the triangular array is not a power of 2 (A000079), then a 1 is put in its place." | `T`: `T 0 _ = 1`, `T (n+1) 0 = 1`, `T (n+1) (n+1) = 1`; else `T n k + T n (k+1)` if `∃ e, … = 2 ^ e`, otherwise `1` |
| Rows numbered from 0 (b-file: "rows n = 0..127") | `T n j` with `j ≤ n`, `n` from 0; `j > n` is junk and excluded in the theorem |
| A092754: "a(1)=1, a(2n)=2a(n)+1, a(2n+1)=2a(n)+2" | `A092754 n = if n ≤ 1 then 1 else 2 * A092754 (n/2) + 1 + n % 2` (value at 0 is a placeholder) |
| A206332: "Complement of A092754", offset 1 | `A206332 k = Nat.nth (fun m => 1 ≤ m ∧ ∀ n, 1 ≤ n → A092754 n ≠ m) (k - 1)` |
| "for any k > 0, the value 2^k first occurs on row A206332(k)" | `conjecture (k) (hk : 0 < k) : IsLeast {n \| ∃ j ≤ n, T n j = 2 ^ k} (A206332 k)` |

The closed form A206332(k) = 2·2^⌊log₂ k⌋ + k − 1 is proved from the literal definition (`A206332_closed`), not assumed.
Row 2^L − 1 all ones is `ones`; the block structure is `block`. Schott's comment is not used.

A206332 also carries a separate Kimberling conjecture (word positions in A076478). Left to Solve disproved it as formalised.
It is a different statement and does not touch this one.

## Openness searches (2026-12-23)
| Where | Query | Result |
|---|---|---|
| OEIS A307433, revision #90 (Jul 19 2019) | entry, history, links | "Apparently" line still there; links are a b-file and two images |
| OEIS A206332, A092754, A004760, A004755, A004754 | %C, %F, %H lines | closed forms only; no mention of this triangle |
| OEIS search | `A307433` | only the entry itself |
| trureturing mirror, fetched today (ed7705139) | `A307433`, `A206332` | none |
| 62 listed solver repos plus oneski/left-to-solve-dossiers, formal-conjectures, formal-papers-2026, cloned and grepped (all named repos in the brief included) | `A307433`, `A206332`, `pow2pascal` | no A307433 proof; hits are OEIS crawl data (joaquimmj) and the A206332 dossier above |
| lefttosolve2/open-math-agents (clone failed; used GitHub search and the wiki API) | `A307433`, `oeis-a307433` | none; wiki returns "not found" |
| All of GitHub: code, PRs, issues | `A307433`; `A206332`; title wording | PRs and issues none. Code: a LODA program and two trizen Perl scripts that draw this kind of triangle; the other listed paths look like chance string matches (judged by path, not opened) |
| Zenodo API | `A307433`; `A206332`; modified Pascal triangle; Sigrist conjecture; Pascal + Lean + OEIS; the five "Low-Hanging Fruit" volumes | 0 for the A-numbers; other records judged by title or abstract, none on this sequence |
| arXiv API | `A307433`; Pascal's triangle + powers of 2 in abstract | nothing on this triangle (abstract-level search only) |
| Web search, 3 queries (one extended) | A-numbers, wording | only the OEIS entry |

**Gaps:** Google Scholar returned 403. cdev9/oeis-proof-notes returns 404. The seqfan archive was not searched.

## Numerics
[check.py](check.py) builds the literal triangle and the literal A206332. The claim holds for k = 1..1023 (all rows below 2048),
and the block structure holds on every one of those rows. The published b-file covers rows 0..127.

## Rerun
`cd /Users/aadi/code/conjectures-lean && /Users/aadi/code/conjectures-scratch/slot.sh lean lake env lean Conj/Pow2Pascal.lean`
