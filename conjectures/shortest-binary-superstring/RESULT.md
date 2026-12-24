# A056744 (least number containing 1..n in binary): 3 of 4 conjectures proved

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23 (solver lane, Claude Opus 5.6). Nothing committed, pushed or posted.

**Verdict:** the three conjectures about n near powers of two are proved for all parameters, with a full Lean 4 proof. The fourth (prefix of a(n) for every n > 1) is **not** proved, except at n = 2^k + 1.

| # | Statement (OEIS A056744) | Author, date | Status |
|---|---|---|---|
| C1 | a(2^k − 1) = 2a(2^k − 2) + 2^(k−1) | Davis Smith, May 09 2021 | proved, Lean `smith_pred` |
| C2 | a(2^k + 1) = 2^(k + ⌊log₂ a(2^k)⌋) + a(2^k) | Davis Smith, May 09 2021 | proved, Lean `smith_succ` |
| C3 | a(n) has exactly ⌈n/2⌉ ones iff 2^m − 7 ≤ n ≤ 2^m + 6 for some m ≥ 3 | Jon E. Schoenfield, Jun 03 2021 | proved, Lean `schoenfield_ones` |
| C4 | for n > 1, a(n) begins with the expansion of 2^⌊log₂(n−1)⌋ + 1 | Jon E. Schoenfield, Jun 03 2021 | **open**; only n = 2^k + 1 (`smith_prefix_succ`) |

Correction to the scout: it credits all four quotes to Smith. C3 and C4 are Schoenfield's.

## Counting bar

- [x] **1. Published as open by someone else.** <https://oeis.org/A056744>, comments, and Schoenfield's linked file `a056744_10.txt`.
- [x] **2. Open today**, as far as the searches below reach.
- [x] **3. Whole statement:** yes for C1, C2, C3, each a separate conjecture in the entry. No for C4 (partial).
- [x] **4. Lean:** no `sorry`, `native_decide` or new axioms. `#print axioms` shows propext, Classical.choice, Quot.sound for all four theorems.
- [x] **5. Lean statement matches the source:** below.

How many "conjectures" this counts as (one entry or three) is the orchestrator's call.

## Statement vs source

| Source | Lean |
|---|---|
| "a(n) is the smallest number which when written in binary contains as substrings the binary expansions of 1..n" | `Covers n N := ∀ m, 1 ≤ m → m ≤ n → Nat.digits 2 m <:+: Nat.digits 2 N`; `a n := sInf {N \| Covers n N}` |
| C1 "a(2^k - 1) = 2*a(2^k - 2) + 2^(k - 1)" | `∀ k, 1 ≤ k → a (2^k - 1) = 2 * a (2^k - 2) + 2^(k-1)` |
| C2 "a(2^k + 1) = 2^(k + floor(log_2(a(2^k)))) + a(2^k)" | `∀ k, a (2^k + 1) = 2^(k + Nat.log 2 (a (2^k))) + a (2^k)` |
| C3 "contains exactly ceiling(n/2) 1's iff 2^m - 7 <= n <= 2^m + 6 for some integer m >= 3" | `∀ n, 1 ≤ n → (ones (a n) = (n+1)/2 ↔ ∃ m, 3 ≤ m ∧ (2:ℤ)^m - 7 ≤ n ∧ (n:ℤ) ≤ 2^m + 6)` |

- `Nat.digits` lists bits from the least significant end on both sides, so contiguous containment (`<:+:`) is unchanged.
- The set is nonempty (`exists_covers`), so `sInf` is a real minimum.
- C1 at k = 1 uses a(0) = 0, which is outside the OEIS offset. The source needs k ≥ 2.
- `(n+1)/2` is natural-number division, i.e. ⌈n/2⌉.

## Lean status

- File: `ShortestBinarySuperstring.lean` here, identical to `/Users/aadi/code/conjectures-lean/Conj/ShortestBinarySuperstring.lean`.
- Full run through `slot.sh lean` on 2026-12-23: exit 0, 2 min 24 s, warnings only (`lean-full.log`, with file hash). Lean v4.35.0-rc2.
- n ≤ 22 in C3 uses `decide +kernel` (kernel evaluation, no extra axiom).

## Numerical checks

- `defcheck.py`: all 64 b-file terms satisfy the cover condition, terms 1..16 are confirmed least by brute force, and C1–C4 hold on n ≤ 64.
- `flow.py`: a flow model of shortest covers matches the b-file in length and number of ones for 3 ≤ n ≤ 64. Up to n = 1099 it agrees with C3 and shows no conflict with C4. This is evidence only; the model is not proved optimal for general n.

## Why C4 is still open

C1–C3 live where a cover meets the length bound exactly. C4 is about every n, including those needing spare 1-bits, where there is no exact length formula. What seems to be needed: the greedy flow is optimal and connected for every n, and on the nodes 10^i it always leaves one free entry. I checked this for n ≤ 1099 and did not prove it.

## Is the proof light?

- **C3 "only if"** is light: one pigeonhole count, extending Schoenfield's own n = 23 remark.
- **C3 "if"** is moderate: explicit successor maps plus a cycle-merging argument.
- **C2** is short once C3's machinery exists.
- **C1** is the real work: an exchange argument on a de Bruijn-type walk. The least words are close to the classical lexicographically least de Bruijn sequence, so an expert may find C1 unsurprising.

## Openness log (all 2026-12-23)

| Where | Query | Result |
|---|---|---|
| OEIS A056744, entry, history and all five linked files | opened | C1–C4 still listed as conjectures; the history page's newest dates are Jun 2021. Smith's Jun 05 2021 comment only speculates how proofs might go. His linked proof covers a different claim (a(n) mod 2^(⌊log₂n⌋+1)) |
| OEIS A350510 and Smith's 2022 file | opened entry, searched file | its lemmas on patterns are for base n > 2; no proof of C1–C4 |
| OEIS A175808, A175809 | opened | lengths and counts of shortest superstrings, not the least one |
| OEIS cross-references and shifted data | "A056744"; 44,44,92,184,1208,1256,4792 | 10 entries mention it; the data matches only A056744 |
| Left to Solve | A056744; superstring; issues #323869, #316684 | nothing on A056744. Merged proofs of A175808/A175809 give minimal **lengths** and **counts** near 2^n. I listed the theorems of the A175809 proof and searched both files: neither treats the least word or its ones |
| 65 shared peer repos (`rg`, whole tree) | A056744 as an A-number; superstring | no reference to A056744 (the bare digits 056744 occur only inside longer numbers and hashes). Superstring hits are general approximation results (arXiv 2608.20018, 2601.15814, `rainwangphy_aftd`) and dossiers for A175809 and mo-470198 |
| FlareZ123/sniper, 2,290 folders (45f5eec7c) | 056744, 175808, 175809, superstring, de Bruijn | no folder on this. The de Bruijn hits I opened (`debruijn-path-unique`, `nested-circular-debruijn`) are different problems |
| trureturing mirror (a80e893e7) and its GitHub issues | A056744, A175808, A175809; superstring | no reference; digit runs only |
| GitHub issues, code, repos | A056744; "binary superstring" in Lean | only sequence listings (e.g. jOEIS) |
| formal-conjectures | superstring | no hit |
| arXiv API | superstring + "binary expansions"; "common superstring" + "de Bruijn" | nothing on this sequence |
| Zenodo API | A056744; "binary superstring"; two plain-word queries | 0 hits on the first two; first page of the others irrelevant |
| Web search | two plain-word queries | only the OEIS entries and general superstring papers |

Not searched: Google Scholar, MathOverflow, the SeqFan list, and Zenodo beyond the first page of the broad queries.

## Files

`PROOF.md` (paper proof), `ShortestBinarySuperstring.lean`, `lean-full.log`, `defcheck.py`, `flow.py`, `flow-n3-1099.out`, `succ.py` (tests the successor maps). Scratch: `/Users/aadi/code/conjectures-scratch/shortest-binary-superstring/`, left in place.
