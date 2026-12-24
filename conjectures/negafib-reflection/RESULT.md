**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Status: SETTLED (proved, Lean-checked), 2026-12-23. The proof is light.** Sigrist's reflection symmetry for A356326 holds for every k and m. Nothing has been committed, posted or published.

# negafib-reflection: OEIS A356326 (Rémy Sigrist, Aug 03 2022)

a(n) is the value of the terms common to the negaFibonacci representations of n and −n.

## The five checks

- [x] **1. Published as open by someone else.** [A356326](https://oeis.org/A356326), formula section: "Empirically: - a(A000045(k)+m) = a(A000045(k+1)-m) for k >= 0, m = 0..A000045(k+1)-A000045(k)."
- [x] **2. Still open on 2026-12-23**, as far as the log below reaches. The entry still says "Empirically" (revision #15, Aug 05 2022).
- [x] **3. Whole statement settled.** All k ≥ 0 and all m in the range, endpoints included.
- [x] **4. Lean 4 proof** of the full statement: no `sorry`, no `native_decide`, no new axioms (`lean.log`).
- [x] **5. Lean statement matches the source.** Side by side below.

## Side by side

| Source | Lean (`NegafibReflection.lean`) |
|---|---|
| negaFibonacci representation: a sum of F(−i), i ≥ 1, no two indices consecutive | `IsNegaRep S v`: `(∀ i ∈ S, 1 ≤ i) ∧ (∀ i ∈ S, i + 1 ∉ S) ∧ ∑ i ∈ S, Int.fib (-(i : ℤ)) = v` |
| "the" representation (exists, unique) | `existsUnique_rep (v : ℤ) : ∃! S, IsNegaRep S v`, and `rep v` is that set |
| "The terms in the negaFibonacci representation of a(n) are the terms in common in the negaFibonacci representations of n and -n." | `a n = ∑ i ∈ rep n ∩ rep (-n), Int.fib (-(i : ℤ))`; the name itself is `rep_a : rep (a n) = rep n ∩ rep (-n)` |
| a(F(k)+m) = a(F(k+1)−m) for k ≥ 0, m = 0..F(k+1)−F(k) | `sigrist_A356326 (k m : ℕ) (hm : m ≤ Nat.fib (k + 1) - Nat.fib k) : a (Nat.fib k + m) = a (Nat.fib (k + 1) - m)` |
| Example: 11 = F(−1)+F(−4)+F(−7), −11 = F(−4)+F(−6), a(11) = −3 | checked as an `example` |

`Int.fib` is Mathlib's Fibonacci function on ℤ, so F(−i) is literal. The natural-number subtractions never truncate, because F(k) ≤ F(k+1) and m ≤ F(k+1).

## Lean status

`lake env lean Conj/NegafibReflection.lean` through `slot.sh lean`: exit 0, no warnings. Full output in `lean.log`:

```
'NegafibReflection.existsUnique_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
'NegafibReflection.rep_a' depends on axioms: [propext, Classical.choice, Quot.sound]
'NegafibReflection.sigrist_A356326' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Numerical check

`python3 check.py b356326.txt 27` (the b-file comes from the OEIS entry): all 10,947 b-file terms match; the symmetry holds for k = 0..27 (n up to 317,811, against 10,946 published); the swap lemma holds for K = 1..18.

## Openness log (2026-12-23)

- **OEIS.** Opened A356326, its PARI link and its history (all 15 revisions): no proof mentioned. Read the entries for A356325, A356327, A062877, A215024, A215025. Of their links, opened Karttunen, Fib. Quart. 42.1 (2004) (linked from A062877): ordinary Fibonacci representation, nothing on representing −n. The generic Zeckendorf index page was not followed link by link.
- **Bunder, Fib. Quart. 30.2 (1992)**, read from OCR text: existence, uniqueness and minimality of the representation. Its Lemmas 1–7 bound partial sums, as Lemma 1 here does. No comparison of n with −n.
- **Shallit and Walnut papers.** Opened [2208.06025](https://arxiv.org/abs/2208.06025) (section 9 is on negaFibonacci), [2305.02672](https://arxiv.org/abs/2305.02672), [2309.02765](https://arxiv.org/abs/2309.02765), 2308.06544, 2006.04177, 1603.06017 and searched each for negaFibonacci, Sigrist and A3563xx. They use the system; none states this symmetry. Shallit's Walnut papers page: searched for "nega" and "Sigrist"; the only match is the listing of 2208.06025.
- **trureturing** mirror at `ed770513` (fetched today): no A356326, A356327 or A356325. It does have `D5/S1/Words/NegativeExpansions/NegaFibonacci.lean`, which formalizes negaFibonacci words. Its declarations cover canonical words, their weights and the representation of negatives, not common terms or this symmetry. So our Lean existence/uniqueness part is not the first formalization of the numeration system.
- **Solver repos.** Cloned and searched 62 for A356325–7 and "negaFibonacci" (`peers-2026-12-23.log`), including wj2007123/oeis-walnut-proofs, markprizmic1-source, joaquinkeonimenendez-ops, joaquimmj, kolinhuang0427, dongxuelian2, alphaproof-nexus-results, IvanGrigin and formal-conjectures. The only hits are raw OEIS downloads in joaquimmj, on unrelated entries that mention negaFibonacci numbers.
- **formal-papers-2026.** The full clone timed out. Searched its 72,977 file names and GitHub code search for A356326: nothing relevant. File contents were not searched locally.
- **cdev9/oeis-proof-notes.** Returns 404, so it could not be checked.
- **Left to Solve and formal-conjectures** issues and PRs, "A356326" and "negafibonacci": nothing.
- **All of GitHub.** Code, PRs, issues and repos for "A356326" and "negafibonacci": only hash collisions and code that computes negaFibonacci numbers.
- **arXiv API**, "negafibonacci", "nega-Fibonacci", "negaFibonacci representation", "negative Fibonacci" with "representation", and Shallit with Walnut and Fibonacci: nothing on this.
- **Zenodo API**, A356326, A356327, negafibonacci, "nega-Fibonacci", Walnut with Sigrist, and three wordier queries: nothing on this.
- **Web search**, three queries: only the OEIS entries and the papers above.

## How much is this worth

Light. Once you know which integers have top index K, the proof is one move: replacing the top index K by K+1 turns the representation of n into that of n − F(K+2). It is one page, and the statement is first-order in negaFibonacci arithmetic, so Walnut could probably decide it automatically. Most of the Lean file is the existence and uniqueness of the representation, which is Bunder's 1992 theorem. The claim was open in the sense that nobody had written a proof we could find, not that it resisted attempts.
