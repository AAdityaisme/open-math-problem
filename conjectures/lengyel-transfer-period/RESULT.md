# Lengyel transfer games: the main conjecture of arXiv:2602.14325 is true

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23. Status: **settled (proved), full Lean 4 proof.** Nothing posted, pushed or filed. No outside referee yet.

**Result.** For every ruleset the conjecture covers, the least eventual horizontal period of the nim-values of
`L(b; x1, 0; x2, y2)` is exactly `2b(x1+x2)/gcd(2b,y2)`. Stronger: the eventual horizontal periods are exactly its positive multiples.

## The five checks

1. **Published as open: yes.** Danai, Ellis, Thanatipanonda, *Two Dimensional Subtraction -- Transfer Games*,
   [arXiv:2602.14325v2](https://arxiv.org/abs/2602.14325v2) (22 May 2026), label `conjecture - main2`, supported there by computer up to 20.
2. **Still open on 2026-12-23: yes, as far as I could find.** Log below.
3. **Proved for all parameters: yes.** [PROOF.md](PROOF.md).
4. **Lean: yes.** `LengyelTransferPeriod.lean`, 1,660 lines, no `sorry`, `native_decide` or new axioms.
5. **Lean statement matches the source: yes.** Table below.

## What is new, and is it light?

The paper's Second Main Theorem already proves that the period is a *factor* of the formula. What was open, and is proved here, is that no
proper factor works. The key step is that value-2 positions never die out except in the paper's own list of exceptions.

- **It is not a finite check.** No periodicity theorem reduces it to one; the four parameters are unbounded and the proof is uniform in them.
- **It is elementary.** The tools are induction, residues mod `2b` and mod `x1+x2`, and one closed form. Moderate, not deep.

## Source against Lean

Source: "Suppose 0<y2<2b, gcd{x1,x2}=1, and gcd{b,y2}=1. Suppose further that none of Corollary [vector elimination] or Propositions
[Sporadic1](i), (iii), [the trivial case generalized], [sporadic2], or [sporadic3] apply. Then the horizontal period of L(b;x1,0;x2,y2)
is given by g(b,x1,0,x2,y2) = 2b(x1+x2)/gcd{2b,y2}."

| Source | Lean |
|---|---|
| Moves (0,-b), (-x1,y1), (-x2,y2) on ℕ² | `Move b x₁ y₁ x₂ y₂`, literal, used with `y₁ = 0` |
| nim-value = mex of the options | `IsNimValue`: `g p = sInf {n | no option of p has value n}`; existence is `exists_isNimValue`, uniqueness `nim_unique` |
| horizontal period, preperiod allowed | `IsHorizontalPeriod g p`: `0 < p`, and `∃ X, ∀ x ≥ X, ∀ y, g (x+p,y) = g (x,y)` |
| "the" period | `IsLeast {p | IsHorizontalPeriod g p} (2*b*(x₁+x₂) / Nat.gcd (2*b) y₂)` |
| Corollary (a), two bullets | `Excluded`, disjuncts 1–2 |
| Corollary (b), two bullets | disjuncts 3–4 |
| Sporadic1 (i), (iii): b odd, x1=x2=1, y2=b∓1 | disjuncts 5–6 |
| Trivial case: x1=x2=1, y2=b | disjunct 7 |
| sporadic2: b=1, x1 odd, x2=x1±1, y2=1 | disjunct 8 |
| sporadic3: L(2;2,0;3,1 or 3), L(3;3,0;2,1 or 5) | disjuncts 9–10 |

One reading to know about: the paper's conjecture says "horizontal period" without the word "eventual". Preperiods are common in the
covered cases (its own Section "Long preperiods"), so the eventual period is the only reading under which the statement can hold.

## Lean status

`lake env lean Conj/LengyelTransferPeriod.lean`: exit 0 in 66 s, two linter warnings. Log: `checks/lean-full.log`.

```
'LengyelTransferPeriod.horizontal_period' depends on axioms: [propext, Classical.choice, Quot.sound]
'LengyelTransferPeriod.isHorizontalPeriod_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LengyelTransferPeriod.exists_isNimValue' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Numerical checks (before the proof)

- `checks/per.c`: 22,824 rulesets, 0 failures, and no smaller period (`b ≤ 6, x ≤ 24`; `b ≤ 10, x ≤ 18`; `b ≤ 13, x ≤ 14`; every admissible `y2`).
  It uses vertical period `2b`, which the paper and the Lean file both prove.
- `checks/key.py`: 873 rulesets, exceptions included. 2s survive exactly outside the exceptions (`x1 = x2 = 1, y2 = b` is skipped in that test).

## Openness log (2026-12-23)

| Where | Found |
|---|---|
| arXiv abstract page and v2 source | v2 is the latest; still a conjecture there. Opened. |
| trureturing (mirror, plus live issues/PRs) | [PR 8954](https://github.com/the-omega-institute/trureturing/pull/8954) (2026-09-20) queued this exact statement, "Conjecture 8.3", as a candidate. No later issue, PR or file on it. **The likeliest rival.** |
| peers-shared, all repos including ArtificialZeng/AI-Has-Taste, sniper, formal-papers-2026 | blakestone-x/math solves Question 5 of the same paper and says it does not resolve "the separate horizontal Conjecture 8.3". Opened README and the theorem. |
| s66lem/conjectures (not in peers-shared) | Settles another paper by the same authors (2605.23213). Opened README. |
| 1337isnot1337/solved-conjectures | Audit of a Larsson–Saha–Yokoo figure; it only lists our paper among those citing them. Opened that passage. |
| arXiv 2611.27343, 2611.31336, 2601.18715 | Late 2026 and related subtraction-game papers. None is about transfer games. Abstracts opened; the TeX of the first two never mentions Lengyel, Danai or transfer games. |
| umaia1234/agentic-conjectures PR 75 | OOOOOOB Version C, unrelated. Opened. |
| lean4human list; Left to Solve; formal-conjectures; GitHub issue, code and repo search | Nothing on this statement. |
| DataCite | Only the paper and an unrelated equal-pile game (zenodo 25123048, abstract opened). |
| Web search, two queries | Nothing. The "Grok proves Lengyel's 2021 conjecture" item is about Delannoy numbers. Opened. |
| Larsson–Saha–Yokoo, arXiv:2307.12458 | Abstract only: outcomes of vector *subtraction* games, not nim-values of transfer games. |

Not covered: direct Zenodo search was unreliable from this box (DataCite used instead); OpenAlex and Semantic Scholar citation lookups failed today
(the scout found no citing papers in OpenAlex); the authors have not been asked.

## Files

- `PROOF.md`: the proof, with Lean lemma names
- `LengyelTransferPeriod.lean`: copy of `/Users/aadi/code/conjectures-lean/Conj/LengyelTransferPeriod.lean`
- `checks/`: `per.c`, `per-output.txt`, `key.py`, `lean-full.log`
- Scratch, left in place: `/Users/aadi/code/conjectures-scratch/lengyel-transfer-period/`
