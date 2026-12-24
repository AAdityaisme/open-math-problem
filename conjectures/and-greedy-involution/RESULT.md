# and-greedy-involution (OEIS A238757, A238758): SETTLED, but the proof is light

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.
Updated: 2026-12-23

Both sequences are self-inverse permutations of the positive integers. Proof in [PROOF.md](PROOF.md), Lean in
[AndGreedyInvolution.lean](AndGreedyInvolution.lean).

**Weight: light.** The proof is a half-page minimal-counterexample argument. It uses nothing about AND except that it is commutative.
The same lemma covers any greedy sequence built from a symmetric relation that never gets stuck.

**Novelty: probably folklore.** Sigrist's [A355166](https://oeis.org/A355166) (n and a(n) coprime with no common 1-bits; it says it
"combines features of A065190 and of A238757") states "This sequence is a self-inverse permutation" with no "apparently". A336193, A330984,
A353648 and others do the same for other symmetric relations. I found no written proof or statement of the general lemma, but those authors
probably know it. Do not call this a new method or a hard result.

**The scout's risk note is wrong.** Section 10 of `scout-round4c.md` says the lemma is false for general symmetric relations. It is true
whenever the greedy rule never gets stuck, and Lean checks that (`IsGreedy.involutive`). No dyadic argument is needed.

## Five checks
1. [x] Published as open: "Apparently, a self-inverse permutation." in both [A238757](https://oeis.org/A238757) and
   [A238758](https://oeis.org/A238758) (Paul Tek, March 2014). "This is a permutation of the positive integers" is stated there as fact,
   without proof; only the self-inverse part is open. We prove both.
2. [x] Open today, as far as the searches below reach. The folklore caveat above applies.
3. [x] Whole statement: all n, both entries, bijective and self-inverse.
4. [x] Lean 4: exit 0, no `sorry`, `native_decide` or new axioms. Full output in [lean.log](lean.log).
5. [x] Statement match: below.

## Side by side
| OEIS | Lean |
|---|---|
| sequence of positive integers, n > 0 | `a : ℕ+ → ℕ+` |
| distinct, with the condition at every n | `Valid R a` : `Function.Injective a ∧ ∀ n, R n (a n)` |
| lexicographically earliest | `LexEarliest R a` : valid, and any other valid `b` is larger at the first difference |
| (a(n) AND n) = 0 | `RelZero n m` : `(m : ℕ) &&& (n : ℕ) = 0` |
| a(n) AND n is a power of 2 | `RelPow n m` : `∃ k, (m : ℕ) &&& (n : ℕ) = 2 ^ k` |
| permutation, self-inverse | `Function.Bijective a ∧ ∀ n, a (a n) = n` |

`A238757_self_inverse` and `A238758_self_inverse` also prove that such a sequence exists, so neither is vacuous.

```
'AndGreedyInvolution.A238757_self_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'AndGreedyInvolution.A238758_self_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Numerics
- `bfile.py`: the greedy rule matches all 10,000 b-file terms of each entry. a(a(n)) = n for every n ≤ 20,000 with a(n) ≤ 20,000
  (14,258 and 18,441 cases).
- `generic.py`: 6,000 random symmetric relations on up to 40 points gave 0 violations. The asymmetric control gave 4,350 out of 6,000.

## Openness log (all 2026-12-23)
| Where | Query | Result |
|---|---|---|
| OEIS | both live entries; history page 1 of each | still "Apparently" |
| OEIS search | self-inverse / involution with earliest, greedy, symmetric | sibling entries assert it; no proof of a general lemma seen |
| trureturing mirror, dev at ed7705139 | both A-numbers | none |
| Left to Solve, formal-conjectures (issues, PRs, code) | both A-numbers; self-inverse, involution, greedy | nothing on these entries |
| formal-papers-2026, formal-papers (code) | A238757 | none |
| wj2007123/oeis-walnut-proofs | A-numbers in the paper source, code search | covers 12 other entries, not these |
| All GitHub (code, PRs, issues, repos) | both A-numbers | only sequence generators (joeis, OEIS-Python) and unrelated hash matches |
| Zenodo | both A-numbers; greedy permutation, greedy involution, Paul Tek, self-inverse + OEIS | no relevant hit |
| arXiv API | both A-numbers; greedy or earliest + involution, Walnut + greedy | nothing relevant |
| Papers, keyword scan of the full text | 2308.06544 (Shallit), 2607.00814, 1109.6131, 2001.08915 | neither entry named |
| Web | five searches | no proof found |

**Not checked:** Google Scholar (it refused the scout's queries), the seqfan archive, and older OEIS history pages.
cdev9/oeis-proof-notes returns 404. GitHub code search does not index everything.
