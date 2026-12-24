# fibbinary-reciprocal: SETTLED (proved), full Lean proof, very light

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23. Target: scout-round4g #10, OEIS A300630 (Rémy Sigrist, 2018). Nothing committed, pushed or posted.

**Result.** A Fibbinary number `k` (no `11` in binary) has no `11` in the binary expansion of `1/k` exactly when `k` is a power of 2.

**Is the proof light? Yes, very.** It is three lines: a Fibbinary `k` with top bit `2^m` is below `(4/3)·2^m`, so `2^m/k` lies in `(3/4, 1)` and starts `0.11`. The scout listed "mechanism: none yet" and a 0.35 chance of light; it is an exercise. I would not headline it, and a referee would likely call it an observation nobody had written down.

## The five checks

- [x] **1. Published as open.** OEIS A300630, comment: "Apparently, the only Fibbinary numbers that belong to this sequence are the powers of 2 (A000079)." <https://oeis.org/A300630>. "Apparently" is the source's only marker; it does not say "conjecture".
- [x] **2. Open today, as far as searched.** No proof found; log and gaps below.
- [x] **3. Whole statement.** All `k ≥ 1`, both directions.
- [x] **4. Lean 4.** `FibbinaryReciprocal.lean`; no `sorry`, `native_decide` or new axioms. Exit 0, no warnings (`lean.log`).
- [x] **5. Statement matches the source.** Table below.

```
'FibbinaryReciprocal.fibbinary_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'FibbinaryReciprocal.fibbinary_inter_A300630' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Side by side

| Source | Lean |
|---|---|
| digits of the binary representation of `1/k` | `recipDigit k i := ⌊(2:ℝ)^i * (1/(k:ℝ))⌋₊ % 2`, the digit of weight `2^-i`; `i = 0` is the units digit |
| A300630: "Positive numbers k without two consecutive ones in the binary representation of 1/k" | `InA300630 k := 0 < k ∧ ∀ i, ¬(recipDigit k i = 1 ∧ recipDigit k (i+1) = 1)` |
| Fibbinary numbers A003714: "k has no two consecutive ones in binary" | `Fibbinary k := ∀ i, ¬(k.testBit i = true ∧ k.testBit (i+1) = true)` |
| "the only Fibbinary numbers that belong to this sequence are the powers of 2" | `fibbinary_mem_iff : (Fibbinary k ∧ InA300630 k) ↔ ∃ m, k = 2^m`; as sets, `fibbinary_inter_A300630` |

- **Powers of 2** have two binary expansions. The floor definition picks the terminating one, as the entry does ("0.01(0)" for `k = 4`).
- **The digit across the binary point** (`i = 0`, `i = 1`) is included. It matters only for `k = 1`, where the entry writes `1.(0)`.
- **0** is Fibbinary but not positive, so it is outside A300630 by definition.

## Numerical checks (`check.py`, `check.out`)

- A direct membership test reproduces all 58 terms shown on the entry (`k ≤ 775`).
- For all 46,345 Fibbinary `k < 2^22` that are not powers of 2, the digits at places `m+1` and `m+2` are both 1, as the proof says.

## Openness log (2026-12-23)

| Where | What I did | Result |
|---|---|---|
| OEIS A300630 | read the entry and revision history | claim still "Apparently"; last edit June 2018; its only link is the b-file |
| OEIS relatives A300669 (complement), A300655, A300653, A300654, A359887, A359888 | read names, comments, links (all entries that cite the target) | no proof |
| OEIS shifted data (+1, -1, first differences) | searched | no results |
| 65 shared peer repos | grep `300630`, `fibbinary`, and the three relatives | the `300630` hits I opened (OEIS-Settled) are digits inside other numbers; the rest sit in unrelated files. `fibbinary` hits belong to other A-numbers, judged by file name |
| trureturing mirror (read in place) | same greps | parity results for other entries; one A300653 cross-reference, unrelated |
| Left to Solve, formal-conjectures | issue and PR search for `A300630`; Left to Solve also for `fibbinary` | none for this entry |
| GitHub-wide | `search/issues`, code, repos, PRs for `A300630`; `fibbinary reciprocal` | only a copy of Sigrist's PARI program (gfis/OEIS-prog) and noise |
| Zenodo API (worked today, HTTP 200) | `A300630`: 0 records. `fibbinary`: 4 records | text-searched the PDF of 23676031 and the TeX of 22283764 for reciprocals: nothing. 23520531 and 25450649 judged by title only (generating functions) |
| arXiv API | `fibbinary`: 7 papers | text-searched 2405.18128, 1812.02107, 2406.12455, 2109.12217: nothing on binary digits of reciprocals. The other three judged by title |
| Web, plain words | two searches | only the OEIS entry itself |

**Gaps.** Google Scholar was not searched. The broader Zenodo queries returned too many records to read. The proof is so short that it may well exist as an unindexed remark somewhere.

## Files

`PROOF.md`, `FibbinaryReciprocal.lean` (same file as `/Users/aadi/code/conjectures-lean/Conj/FibbinaryReciprocal.lean`), `lean.log`, `check.py`, `check.out`. Scratch left in `/Users/aadi/code/conjectures-scratch/fibbinary-reciprocal/`.
