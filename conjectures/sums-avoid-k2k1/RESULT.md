# sums-avoid-k2k1: A202024 (Layman)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23

**Verdict: settled. Layman's description is true for all n; full statement Lean-checked. The proof is light (about one page).**
Whether something this light belongs in the 20 is Aadi's call.

## The five checks
- [x] **1. Published by someone else as open.** [A202024](https://oeis.org/A202024), John W. Layman, Dec 09 2011: "After the first 16 terms, ending with ...,4,2,2,2,6, the sequence appears to consist entirely of 2's and 4's, with the spacing between successive 4's being 1,4,2,4,3,4,4,4,5,4,6,4,7,4,8,4,9,4,10,4,..., one bisection of which is 1,2,3,4,...,n,... This has been verified for the first 1000 terms."
- [x] **2. Open today, as far as I could check** (log below).
- [x] **3. Whole statement settled**, for every n.
- [x] **4. Lean 4**: no `sorry`, no `native_decide`, no new axioms.
- [x] **5. Statement matches** (below).

## Side by side
Lean indexes from 0: `a i` is the OEIS term a(i+1).

| OEIS | Lean |
|---|---|
| "an integer of the form k^2+k+1 for any positive integer k" | `Forbidden s := ∃ k, 1 ≤ k ∧ s = k ^ 2 + k + 1` |
| "positive integer sequence such that no sum of any number of consecutive terms is …" | `Avoids a := (∀ n, 0 < a n) ∧ ∀ i n, i ≤ n → ¬ Forbidden (∑ m ∈ Icc i n, a m)` |
| "Lexicographically earliest" | `IsLexEarliest a := Avoids a ∧ ∀ b, Avoids b → b ≠ a → ∃ n, (∀ m < n, b m = a m) ∧ a n < b n` |
| "the first 16 terms, ending with ...,4,2,2,2,6" | `(List.range 16).map a = [1,1,4,4,1,1,4,4,6,2,2,4,2,2,2,6]` |
| "consist entirely of 2's and 4's" | `∀ i, 16 ≤ i → a i = 2 ∨ a i = 4` |
| "spacing between successive 4's being 1,4,2,4,3,4,…" | the 4s after term 16 are infinite in number; the 0th is at index 19 (term 20); `nth (t+1) = nth t + if t % 2 = 0 then t/2 + 1 else 4` for all t, with `nth = Nat.nth (fun i => 16 ≤ i ∧ a i = 4)` |

- **The "…"**: read as j+1 in odd places and 4 in even places. Layman's "one bisection of which is 1,2,3,4,...,n,..." fixes the first half; the constant 4 is the only reading of the other half, and it matches the data.
- `layman_A202024` holds for any `a` with `IsLexEarliest a`. `existsUnique_isLexEarliest` shows exactly one exists, so it is not vacuous. `isLexEarliest_iff_isGreedy` shows this is the same as the term-by-term greedy sequence.

## Lean status
[SumsAvoidK2k1.lean](SumsAvoidK2k1.lean), also at `/Users/aadi/code/conjectures-lean/Conj/`. Full log: [lean-check.log](lean-check.log), exit 0, no warnings.

```
'SumsAvoidK2k1.layman_A202024' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumsAvoidK2k1.existsUnique_isLexEarliest' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumsAvoidK2k1.isLexEarliest_iff_isGreedy' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Numerical check
[greedy.py](greedy.py) (literal greedy) reproduces all 87 OEIS terms, and all 168 gaps in the first 4,000 terms fit. [check_tail.py](check_tail.py) compares the closed form in [PROOF.md](PROOF.md) with those 4,000 terms: equal.

## Openness log (all 2026-12-23)
| Where | Query | Result |
|---|---|---|
| OEIS A202024 | entry, revision #15 (2018), first page of its history | still "appears"; no Links section, so nothing to open |
| OEIS relatives | A168677 (cross-reference), A171465 (squares) | different forbidden sets; no general theorem linked |
| trureturing mirror (dev, ed7705139) | grep A202024; GitHub issues/PRs | none. It has open issues on the sibling A168677 (#16772, #16786, #16898), powers of 4 only |
| 62 solver repos (peers list and all those named in the brief, plus formal-conjectures) | shallow clone, grep A202024 | none (files over 5 MB skipped) |
| google-deepmind/formal-papers-2026 | clone failed; GitHub code search "A202024", "consecutive terms" | none relevant |
| cdev9/oeis-proof-notes | clone, API | 404, could not be checked |
| All GitHub | code, issues, PRs, repos: "A202024", "A168677", "k^2+k+1 consecutive terms greedy", Layman phrases | none |
| Left to Solve (lefttosolve2/open-math-agents) | issues, PRs and code search "A202024"; case-sensitive grep of the local fork at 3232ab30ec (2026-12-02), limited to files with "oeis" in the name and all md/json/txt/yaml files (clone of upstream timed out; a grep of the whole fork did not finish) | none |
| Zenodo API | A202024; Layman + consecutive terms; k²+k+1 greedy; lexicographically earliest consecutive sums (first 10 hits each) | none relevant by title |
| arXiv API | A202024; "consecutive terms" + Layman; "lexicographically earliest" + "consecutive terms" | none relevant |
| Web search | three phrasings, one limited to Zenodo | only the OEIS entries |

Not checked: Google Scholar directly, and the older pages of the OEIS history.
