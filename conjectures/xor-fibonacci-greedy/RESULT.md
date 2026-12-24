# xor-fibonacci-greedy (OEIS A340447): SETTLED, true, but the proof is light

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.
Updated: 2026-12-23

A340447 is a permutation of the nonnegative integers. The same theorem settles its two siblings, A340406 (primes) and A340446 (cubes),
which carry the same open comment. Proof in [PROOF.md](PROOF.md), Lean in [XorFibonacciGreedy.lean](XorFibonacciGreedy.lean).

**Weight: light.** One induction, about half a page. The scout rated it medium-hard (light 0.30); that was wrong. The feared problem, that Fibonacci bit
patterns change from level to level, never matters: the argument works for any step set S. Cubes need a little extra, because three leading bits have no cube.

**Novelty: a small step from a known fact.** For S = powers of 2 this is the greedy description of the binary reflected Gray code ("flip the rightmost possible bit"),
credited to Williams 2013 in Mütze's survey, [arXiv 2202.01280](https://arxiv.org/abs/2202.01280), Section 10 (section opened; Williams's paper not opened).
The new parts are the change of basis and the point that non-basis steps are never taken. I found no written statement of this version. Do not call it a new method.

**Counting.** One theorem, three OEIS conjectures. The assigned target is one; whether the siblings count separately is the orchestrator's call.

## Five checks
1. [x] Published as open: "This sequence appears to be a permutation of the nonnegative integers." in [A340447](https://oeis.org/A340447), and word for word in
   [A340406](https://oeis.org/A340406) and [A340446](https://oeis.org/A340446) (Rémy Sigrist, January 2021).
2. [x] Open today, as far as the searches below reach. All three entries were last edited 2021-01-10 and carry no proof.
3. [x] Whole statement: all terms, no size limit.
4. [x] Lean 4: exit 0, no `sorry`, `native_decide` or new axioms. Full output in [lean.log](lean.log).
5. [x] Statement match: below.

## Side by side
| OEIS | Lean |
|---|---|
| sequence of nonnegative integers, offset 0 | `a : ℕ → ℕ` |
| starts at 0 (lexicographically earliest; PARI `v=0`) | `a 0 = 0` |
| distinct terms | `∀ i ≤ n, a i ≠ a n ^^^ s` in the rule; injectivity is then proved |
| a(n) XOR a(n+1) is a Fibonacci number, as small as possible | `IsLeast {s ∣ s ∈ S ∧ ∀ i ≤ n, a i ≠ a n ^^^ s} (a n ^^^ a (n+1))`, `S = Set.range Nat.fib` |
| a prime number (A340406) | `S = {p ∣ p.Prime}` |
| a positive cube (A340446) | `S = cubes = {c ∣ ∃ m, 0 < m ∧ c = m ^ 3}` |
| permutation of the nonnegative integers | `Function.Bijective a` |

**One reading choice.** The name says "lexicographically earliest … as small as possible". I read it as the term-by-term greedy rule, which is what the author's PARI
program runs. `Nat.fib 0 = 0` is in the range, but a zero step repeats a(n), so the rule excludes it.

Each main theorem also proves that the sequence exists and is unique, so none is vacuous. Two extras:
- `IsGreedy.bijective_iff`: for any S, the walk is a permutation exactly when S spans ℕ under XOR.
- `A340447_blocks`: the first 2^k terms of A340447 are exactly 0, …, 2^k − 1.

```
'XorFibonacciGreedy.IsGreedy.bijective_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'XorFibonacciGreedy.A340447_permutation' depends on axioms: [propext, Classical.choice, Quot.sound]
'XorFibonacciGreedy.A340447_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'XorFibonacciGreedy.A340406_permutation' depends on axioms: [propext, Classical.choice, Quot.sound]
'XorFibonacciGreedy.A340446_permutation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Numerics
[check.py](check.py), output in [check.out](check.out). For each entry, the greedy rule reproduces all 8,192 b-file terms. The ruler-step formula and the
"first 2^k terms = span" claim hold for the first 65,536 terms. The formula a(n) ⊕ a(n+1) = b(v₂(n+1)) is proved on paper and checked here, not in Lean.

## Openness log (all 2026-12-23)
| Where | Query | Result |
|---|---|---|
| OEIS A340447, A340406, A340446 | entries and history pages opened | comment still "appears to be"; last edit 2021-01-10 |
| OEIS search | A-number citations; "bitwise XOR" + earliest + "as small as possible"; the step sequence 1,2,1,5,1,2,1,8,… | only the three siblings and A343765 (nonprimes, a different question); steps not listed |
| 65 shared solver repos (incl. formal-papers-2026) | three A-numbers as whole words | none |
| trureturing mirror at a80e893e7 | three A-numbers | none |
| Left to Solve, formal-conjectures | three A-numbers in issues, PRs and code | none |
| All GitHub | three A-numbers in issues and code; plain words in PRs and repos | no issues; code matches are binary dumps, hashes and part numbers, plus five circuit-search files in `open-goat/pequalnp-proofs`, opened: the A-numbers sit inside long hex constants |
| Zenodo API (worked this time) | three A-numbers; Fibonacci + XOR + permutation; OEIS + Gray + XOR + greedy | 0 hits for each A-number and for the Gray query; 2 hits for the Fibonacci query, both unrelated by title |
| arXiv API | XOR + Fibonacci + permutation; XOR + greedy + permutation; Gray code + greedy + basis; lexicode + greedy + Gray | 0, 0, 1, 0 hits; the one hit ("Exhaustive Generation of Pattern-Avoiding s-Words") is unrelated by title |
| Web | plain words for the three sequences and for the general theorem | OEIS entries only; nearest are greedy Gray code papers |

**Not checked:** `cdev9/oeis-proof-notes` returns 404. Google Scholar was not searched. Brualdi and Pless, "Greedy codes" (1993), came up as related and was not opened.
