# A273098 (Robert Israel, 2016): a(2^k − 1) = 2^k for k ≥ 3

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Status: settled, true for every k ≥ 3.** Paper proof in [PROOF.md](PROOF.md). Full Lean 4 proof in
[PascalDiscriminator.lean](PascalDiscriminator.lean). No outside referee has read either. 2026-12-22.

**What is new and what is not.** That 2^k works is known (IMO Shortlist 2008 N4). The new part is that no smaller modulus works.

## Statement, side by side

| OEIS A273098 | Lean |
|---|---|
| "pairwise incongruent, modulo k" for binomial(n,0), …, binomial(n,t), t = floor(n/2) | `def Separates (n m : ℕ) : Prop := ∀ i j, i ≤ n / 2 → j ≤ n / 2 → i ≠ j → ¬ n.choose i ≡ n.choose j [MOD m]` |
| "the least positive integer k such that all of its terms are pairwise incongruent, modulo k" | `def a (n : ℕ) : ℕ := sInf {m : ℕ \| 0 < m ∧ Separates n m}` |
| "It appears that a(2^k-1) = 2^k for k >= 3." | `theorem a273098_conjecture (k : ℕ) (hk : 3 ≤ k) : a (2 ^ k - 1) = 2 ^ k` |

- `n / 2` is floor division on ℕ. `2 ^ k - 1` is natural subtraction, which is exact here because 2^k ≥ 1.
- `sInf ∅ = 0` on ℕ cannot interfere: the proof shows 2^k is in the set.
- k ≥ 3 is needed: a(1) = 1 and a(3) = 3.

## Idea of the proof

Even m < 2^k fail because every entry of row 2^k − 1 is odd. For odd m, choose a divisor D of m. The entries divisible by D
fall into only m/D classes mod m. If more than 2m/D positions in the full row carry a multiple of D, three positions share a class,
and at least two of those are not mirror images. A case split on m against 2^k + 1 finds enough positions every time,
except one family (m = pG with G | p − 1 and p − 1 ≥ 4G), where an explicit pair collides.

## Lean status

Checked with `slot.sh lean lake env lean Conj/PascalDiscriminator.lean` (toolchain v4.35.0-rc2): exit 0, no errors or warnings.
No `sorry`, `native_decide` or added axioms. Full log: [checks/lean.log](checks/lean.log).

```
'PascalDiscriminator.a273098_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'PascalDiscriminator.separates_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'PascalDiscriminator.not_separates_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Numerical checks

- [checks/direct.py](checks/direct.py): the literal definition matches the OEIS b-file for n = 0..300, and a(2^k − 1) = 2^k for k = 3..11.
- [checks/cases.py](checks/cases.py): for every odd m < 2^k, k = 3..11, the case PROOF.md assigns to m produces the promised positions.

## Openness log (all 2026-12-22)

**Opened**
- OEIS A273098, live entry (revision #20, 2019-11-03) and its history page: still "It appears that". The entry's only
  link is the b-file (opened). The entry has no papers or attached PDFs.
- Cross-reference A034868, opened and searched for "discriminator": nothing.
- [Školjka 2287](https://skoljka.org/task/2287/) (IMO Shortlist 2008 N4): it states exactly the known half, nothing about smaller moduli.

**Searched, nothing on this claim**
- Web: 4 searches (A-number, wording, topic, Zenodo).
- arXiv API: 4 queries. The hits are discriminators of other sequences (Lucas, quadratic, exponential, k-regular, Browkin, Salajan),
  judged by title only, not opened.
- Zenodo API: A273098 has 0 hits. Required-word queries discriminator + pascal / binomial / incongruent / OEIS give 1 / 5 / 2 / 2 hits, all unrelated by title.
- GitHub-wide: code, PRs and repos, by A-number and keywords. A-number code hits are hash strings.
- Left to Solve (code, issues, PRs): no A273098. Its discriminator items are other sequences (A263321, A272882).
- google-deepmind/formal-conjectures and formal-papers-2026: nothing.
- the-omega-institute/trureturing (local mirror updated to 9127fc3fb) and snapss-dev/discoveries (fresh clone, 044a89a): no A273098.
- lean4human: repo names by keyword, no match. The code search there was rate-limited.

**Not checked**
- cdev9/oeis-proof-notes: GitHub says the repo does not exist or is private.
- Google Scholar was not searched separately.
