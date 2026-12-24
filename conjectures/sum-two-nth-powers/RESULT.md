# sum-two-nth-powers (OEIS A366419): (B) proved, companion claim (A) disproved

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-22

**Status: settled**, the assigned claim (B) for all odd n and all m > 1. The comment just above it on the same entry, (A), is false.
Both are checked in Lean. Nothing was posted, pushed or filed.

## Source vs Lean

Source: <https://oeis.org/A366419>, comments by Albert Mukovskiy, Oct 2023; repeated on <https://oeis.org/A366420>.

| | OEIS text | Lean (`SumTwoNthPowers.lean`) |
|---|---|---|
| count | "Number of distinct integers of the form (x^n + y^n) mod n^3" (A366419), "mod n^2" (A121278) | `cnt n m` = card of the image of `(x,y) ↦ (x^n+y^n) % n^m` on `range (n^m) ×ˢ range (n^m)`; `A121278 n := cnt n 2` |
| any integers x, y | implicit | `cnt_eq_ncard`: `cnt n m` = number of values over all integers x, y (n > 0) |
| (B), the target | "It appears that the number of distinct integers of the form x^n + y^n mod n^m for an odd n, m>1 is A121278(n)*n^(m-2)." | `conjectureB (n m : ℕ) (hn : Odd n) (hm : 1 < m) : cnt n m = A121278 n * n ^ (m - 2)` |
| (A), companion | "It appears that the number of distinct integers of the form x^(p^k) + y^(p^k) mod (p^k)^m for a prime p>2 and natural k is A121278(p)*p^(k-1)*p^(k*(m-2)) for m>1." | `not_conjectureA : ¬ ConjectureA`; `conjectureA_fails_at_11_2`: strict failure at p = 11, k = 2 for every m > 1 |

## The five checks

- [x] **1. Published as open.** "It appears that", quoted above from the live entries (last edited 2023-11-16).
- [x] **2. Still open on 2026-12-22**, as far as the searches below show.
- [x] **3. Whole statement.** All odd n (including 1), all m > 1.
- [x] **4. Lean.** Exit 0, no warnings, no `sorry`, no `native_decide`, no new axioms (`lean.log`). `decide +kernel` is used for finite checks in (A) only.
- [x] **5. Statement matches.** Table above.

```
'SumTwoNthPowers.conjectureB' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumTwoNthPowers.cnt_eq_ncard' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumTwoNthPowers.conjectureA_fails_at_11_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'SumTwoNthPowers.not_conjectureA' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Probe (before the proof)

- (B): direct counts for every odd n and m with n^m ≤ 300,000: m = 3 to n = 45, m = 4 to 23, m = 5 to 11, m = 6 to 7, m = 7 to 5.
  43 non-trivial cases (n > 1, m > 2), 0 failures. `probe.py`, `probe.txt`.
- (A): fails at p = 11, k = 2 (671 against 561) and p = 17, k = 2 (2465 against 1921). `probe_prime_power.py`.

## Openness log (all 2026-12-22)

| Place | How | Result |
|---|---|---|
| OEIS A366419, A366420, A121278, A366418, A365100 | live text; A366419 edit history; the .gp attachment on A366418 | no proof, no confirming comment. A366419, A366420 and A121278 show no links or references |
| trureturing mirror | fetched to 9127fc3fb, grep for the A-numbers | none |
| markprizmic1-source/oeis-conjecture-proofs | clone, grep | nothing on these entries. It proves A365104, the count of **single** p-th powers mod p^n for prime p; that does not give sums of two powers or composite n |
| joaquinkeonimenendez-ops/oeis-conjecture-proofs | clone, grep | none |
| lefttosolve2/open-math-agents | issue/PR search; full clone d3693002d, `git grep` over 173,492 files | none |
| google-deepmind/formal-conjectures, formal-papers-2026 | clones, grep | none |
| snapss-dev/discoveries, NOELOO6/lean-conjecture-proofs, IvanGrigin/oeis-lean-proofs, qcheng-cbot/oeis-lean-proofs, wanglu2016/oeis-notes, not-ani/math | clones, grep | none |
| All of GitHub | code, PR, issue and repo search by A-number | only OEIS code mirrors and noise. Weak: a control query for a known A-number also came back empty |
| lean4human | repo names by keyword, code search by A-number | none. Weak: names often omit the A-number, and the repo listing was capped at 1,000 |
| arXiv, web | abstract searches; 4 web searches, one extended | no proof. arXiv 2607.24832 ("Further proofs of conjectures from the OEIS") opened: does not mention these entries |
| Zenodo | API by A-number and phrase, plus a `site:zenodo.org` web search | nothing found |
| cdev9/oeis-proof-notes | tried to clone | **not checked: the repo returns 404** |

Remaining risk: the proof is short and standard (Hensel-type lifting), so an unlabelled general lemma in the literature is possible. I found none.

## Files

`PROOF.md` (both proofs and why (A) fails), `SumTwoNthPowers.lean` (copy of `/Users/aadi/code/conjectures-lean/Conj/SumTwoNthPowers.lean`),
`lean.log`, `probe.py`, `probe.txt`, `probe_prime_power.py`, `mechanism.py`.
