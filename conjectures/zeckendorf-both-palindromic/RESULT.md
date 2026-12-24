# A331192: numbers palindromic in both Zeckendorf and dual Zeckendorf form

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23. **Status: settled (proved for all n, checked in Lean 4).** Nothing committed, pushed or posted.

## The five checks
- [x] **1. Published as open.** [OEIS A331192](https://oeis.org/A331192) (Amiram Eldar, Jan 11 2020, revision #4), comment:
  "Apparently union of numbers of the form F(2*k - 1) - 1 (k > 0) and numbers of the form 2 * F(2*k - 1) - 4 (k > 1),
  where F(m) is the m-th Fibonacci number." "Apparently" is the OEIS wording for an unproved observation.
- [x] **2. No earlier proof found, 2026-12-23.** Log and gaps below.
- [x] **3. Whole statement.** Both inclusions, all n. Paper proof: [PROOF.md](PROOF.md).
- [x] **4. Lean 4.** [ZeckendorfBothPalindromic.lean](ZeckendorfBothPalindromic.lean), 678 lines, exit 0, no `sorry`, `native_decide`
  or added axiom. Full output: [lean-check.log](lean-check.log).
- [x] **5. Statement matches the source.** Side by side below.

## Side by side
| OEIS | Lean |
|---|---|
| Zeckendorf representation, A014417: binary word, weights …, 5, 3, 2, 1, no two consecutive 1's | `IsZeckendorf n w`: no leading 0, `IsChain` "not both 1", `fibValue w = n` |
| dual Zeckendorf representation, A104326: same weights, no two consecutive 0's | `IsDualZeckendorf n w`: no leading 0, `IsChain` "not both 0", `fibValue w = n` |
| "the" representation | `existsUnique_zeckendorf`, `existsUnique_dualZeckendorf`: exactly one of each for every n |
| both are palindromic | `A331192`: each has a `w` with `w.reverse = w` |
| F(2k−1) − 1 (k > 0), union 2 F(2k−1) − 4 (k > 1) | `{n \| ∃ k > 0, n = fib (2*k-1) - 1} ∪ {n \| ∃ k > 1, n = 2 * fib (2*k-1) - 4}` |

Convention: 0 is the empty word in Lean and "0" on the OEIS; both are palindromes, and 0 is a term either way.
Natural-number subtraction never truncates here (smallest cases: 1 − 1 and 4 − 4).

```
theorem A331192_eq :
    A331192 = {n | ∃ k > 0, n = fib (2 * k - 1) - 1} ∪ {n | ∃ k > 1, n = 2 * fib (2 * k - 1) - 4}
'ZeckendorfBothPalindromic.A331192_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Proof idea
Write the Zeckendorf word as its list of gaps between 1's. Rewriting 100 → 011 from the right leaves gaps of 1 alone; from the
first gap ≥ 2 on, every gap becomes a fixed block. Comparing the two ends of the result leaves only the gap lists
(1,…,1), (2), (5) and (3,1,…,1,3). The first gives F(2k−1) − 1; the others give 2F(2k−1) − 4 for k = 3, k = 4 and k ≥ 5.

## Numerical checks
- [probe.py](probe.py): every palindromic Zeckendorf word up to 38 digits, so every n < F(40) = 102,334,155. The 37 terms found equal the
  union exactly.
- All 39 terms listed on the OEIS equal the first 39 terms of the union.
- The block formula in PROOF.md §2 was tested on 55,986 gap lists.

## Openness log (all 2026-12-23)
| Where | Query | Result |
|---|---|---|
| OEIS | A331192 and its parents A331191, A094202, A104326: comments and links | no proof; A331192 itself has no links |
| trureturing mirror (dev, fetched today) | A331192, A331191, A094202, Zeckendorf + palindrome | only palindromic-length files on infinite words |
| 61 of the 62 repos in scout-round4c/peers_list.txt, cloned (the 62nd is formal-papers-2026, below) | A331192; also Zeckendorf + palindrome for all but two | 0 hits for A331192; one unrelated Erdős 114 file |
| GitHub code, issues, PRs, repos | A331192, "Zeckendorf palindromic dual", "Zeckendorf palindrome Walnut" | only LODA's program for the sequence and unrelated hash matches |
| Left to Solve; formal-conjectures (issues and PRs) | A331192, "Zeckendorf palindromic", "dual Zeckendorf" | nothing on this claim |
| google-deepmind/formal-papers-2026 | GitHub code search for A331192 and Zeckendorf; closest files opened | nothing on this claim |
| Zenodo API | A331192, Zeckendorf with palindromic / palindrome / OEIS, "dual Zeckendorf", "lazy Fibonacci" | no match; Ashburn 23124897 (PDF and Walnut file) opened, does not mention palindromes or this sequence |
| arXiv API | Zeckendorf + palindrome / palindromic, "dual Zeckendorf", "lazy Fibonacci" | none; the control query "Zeckendorf" works |
| Web search | five queries | none |
| Ron Knott, "Fibonacci bases" (linked from A094202, A104326) | opened | lists palindromic Zeckendorf words only; no statement about both forms |

**Family-level check (Shallit and coauthors), papers opened and searched for "palindrom":**
- [2305.02672](https://arxiv.org/abs/2305.02672) (also Comm. Math. 33) §6: palindromic *base-φ* expansions, symmetric about the radix
  point. A different representation; it says nothing about the dual Zeckendorf word.
- [2509.16150](https://arxiv.org/abs/2509.16150): antipalindromic base-φ expansions.
- "Decision algorithms for Fibonacci-automatic words" I and II, and [2503.04122](https://arxiv.org/abs/2503.04122): palindromes inside infinite words.
- [2309.02765](https://arxiv.org/abs/2309.02765) and Shan's thesis: no mention of palindromes.

None of these implies the claim.

**Not covered:** formal-papers-2026 would not clone (searched through GitHub instead); `cdev9/oeis-proof-notes` returns
"not found"; no Google Scholar search; the 1952 to 1972 papers and "Wythoff Wisdom" linked from the parent entries were not opened.
The proof is short, so an unindexed earlier proof is possible. Say "we found no earlier proof", not "first".
