# All-but nim, excluded moves {a, b, a+b, 2a+b}: Conjecture A.10 holds for every m ≥ 1, and fails at m = 0

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-24. Status: **settled, full Lean 4 proof.** Nothing posted, pushed or filed. No outside referee yet.

**In words:** one heap, any removal allowed except `a`, `b`, `a+b`, `2a+b`. When `b` lies strictly between an odd multiple of `a` (at least `3a`) and
the next even multiple, the nim-values repeat, up to adding a constant, with period exactly `f'/gcd(a,b)`.

## Counting bar

1. **Published as open: yes.** K. Suetsugu, appendix to Larsson and Saha, *A brief conversation about subtraction games*, Games of No Chance 6 (2025),
   p. 40, [Conjecture A.10](https://library.slmath.org/books/Book71/files/GONC6-02.pdf) ([arXiv:2405.20054](https://arxiv.org/abs/2405.20054)).
   Original: Suetsugu and Abuku, *All-but Nim with FES sets of size 4*, GPW 2019, p. 39, 予想 3
   ([PDF](https://ipsj.ixsq.nii.ac.jp/record/199969/files/IPSJ-GPWS2019006.pdf)). I opened both.
2. **Still open on 2026-12-24: yes, as far as I found.** Searches are below. The three sibling conjectures A.4, A.7 and A.8 were settled by LuminaBench.
3. **Whole statement: yes, with one correction.** The text says "nonnegative integer m". `m = 0` is false, so the proof covers all `m ≥ 1`.
4. **Lean: yes.** `AllButNimPeriod.lean`, about 1,150 lines, no `sorry`, `native_decide` or new axioms. Log: [lean.log](lean.log).
5. **Statement match:** table below.

## Side by side

| Source | Lean |
|---|---|
| nim-value of a heap when the removals in `S` are excluded | `nimValue S n = sInf {v \| ∀ m : Fin n, n - m ∉ S → nimValue S m ≠ v}` |
| `S = {a, b, a+b, 2a+b}` | `excluded a b := {a, b, a + b, 2 * a + b}` |
| `f' = ⌊(b+2a−1)/2a⌋4a² + 3a(b mod a)` | `fPrime a b := (b + 2*a - 1) / (2*a) * (4 * a^2) + 3 * a * (b % a)` |
| there is `m` with `(2m+1)a < b < (2m+2)a` | `(hm : 1 ≤ m) (h1 : (2*m+1)*a < b) (h2 : b < (2*m+2)*a)` |
| purely arithmetic periodic | `IsPureArithPeriod g p := 0 < p ∧ ∃ s, 0 < s ∧ ∀ n, g (n+p) = g n + s` |
| the period is `f'/gcd(a,b)` | `IsPureArithPeriod … (fPrime a b / Nat.gcd a b) ∧ IsLeast {p \| IsEventualArithPeriod … p} (fPrime a b / Nat.gcd a b)` |

`IsEventualArithPeriod` allows a preperiod and any constant, so the minimality is stronger than the source needs.

**The case m = 0** (`printed_m_zero_false`): for `(2,3)` the formula gives 22, which is not a pure period. All 45 pairs with `a ≤ 10` fail by computer.
The 2019 paper checked only `b ≥ 2a+1`, so `m ≥ 1` is what the authors tested.

## Is it light?

**Not light, but only partly ours.** It is a statement for all `(a,b)` with an exact period, and the Lean proof is long. The hard structural step, the
tiling of the heaps, is the one in LuminaBench's proof of A.8, which I had read. The counting idea for minimality is from their A.4 proof. New here: the
closed form of the blocks, the exact period, minimality for this set, and the `m = 0` counterexample. Any announcement should credit LuminaBench. A
stricter counter could call it a follow-up to A.8.

## Checks

- Period formula against brute-force mex: 752 pairs, 0 failures (`scout-round4k-probes/a10.cpp`, `a10_out.txt`). For each prime `q` dividing the
  period `P`, it also checks that `P/q` is not a period.
- Closed form, saltus and both marker counts against mex: 34 pairs, 0 failures (`a10_structure.py`).
- `m = 0`: 45 pairs, all fail (`a10_m0.py`).

## Openness searches (2026-12-24)

- **Shared clones** (65 peer repos, formal-papers-2026, sniper, trureturing): Suetsugu/Abuku, "FES set", 2405.20054, 1201.3299. Only an unrelated
  nimber-domination problem and a search-lead table.
- **lean4human list:** no hit.
- **LuminaBench/solved-conjectures** (not in the shared set, read through `gh api`): A.4, A.7 and A.8 solved. No A.10 among its 137 solves, and no
  other branch or PR.
- **facebookresearch/atlas-lean PR 32264:** nim-values for one or two excluded removals only.
- **GitHub code, issue and PR search**, Left to Solve, formal-conjectures: no A.10.
- **arXiv API**, newest 30 on subtraction games and all-but nim: none on this conjecture, judged by title and seven abstracts.
- **DataCite** (covers Zenodo): eight queries, nothing on this family. **Web search:** three queries, nothing.
- **Not read:** OpenAlex and Semantic Scholar citations of the survey (rate-limited), Google Scholar, GitHub code search for `2405.20054` (timed out twice).

## Files

- [PROOF.md](PROOF.md): the proof in words, with Lean lemma names.
- [AllButNimPeriod.lean](AllButNimPeriod.lean): copy of `/Users/aadi/code/conjectures-lean/Conj/AllButNimPeriod.lean`.
- Scratch, left in place: `/Users/aadi/code/conjectures-scratch/all-but-nim-period/`, `/Users/aadi/code/conjectures-scratch/scout-round4k/`.
