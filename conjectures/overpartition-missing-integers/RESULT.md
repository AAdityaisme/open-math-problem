# RESULT: overpartition-missing-integers (scout-round4i #1)

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Status: settled (proof), Lean-checked, full statement.** 2026-12-23.

Kalita–Saikia, *On the Parity Bias of Missing Integers in Overpartition k-Tuples*, arXiv:2612.30858 v1
(18 Dec 2026; still the only version per the arXiv API on 2026-12-23). Its final section has Conjecture `conj:four`
(quoted from the paper TeX, `src/revised.tex` l. 654–663 in scratch):

> Let k,N ≥ 1. If k ≡ 1 (mod 4) and N ≡ 3,5 (mod 8), then M_k(4N) ≡ M_k(N) (mod 32).
> If k ≡ 4 (mod 8) and N ≡ 5 (mod 8), then M_k(4N) ≡ M_k(N) (mod 128).

Both parts are proved for all k and N. Paper proof: [PROOF.md](PROOF.md). Lean: [OverpartitionMissingIntegers.lean](OverpartitionMissingIntegers.lean)
(also at `/Users/aadi/code/conjectures-lean/Conj/OverpartitionMissingIntegers.lean`), full log: [lean-check.log](lean-check.log).

## The five checks
- [x] **1. Published as open.** Stated as a conjecture by the authors in the paper above (primary source: arXiv TeX).
- [x] **2. Open today.** Searched 2026-12-23. Nothing settles it (see the log below).
- [x] **3. Whole statement.** Both congruences, for every k and N in the stated classes (k ≥ 1 and N ≥ 1 follow from the congruence conditions).
- [x] **4. Lean.** No `sorry`, no `native_decide`, no new axioms. `lake env lean Conj/OverpartitionMissingIntegers.lean` exits 0 in 53 s:
  ```
  'OverpartitionMissingIntegers.main_32' depends on axioms: [propext, Classical.choice, Quot.sound]
  'OverpartitionMissingIntegers.main_128' depends on axioms: [propext, Classical.choice, Quot.sound]
  'OverpartitionMissingIntegers.M_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- [x] **5. Statement match.** See below.

## Side-by-side
| Source (arXiv:2612.30858) | Lean |
|---|---|
| overpartition: a partition where the first occurrence of each distinct part may be overlined | `structure Overpartition`: `parts : Multiset ℕ` (all > 0) plus `overlined : Finset ℕ ⊆ parts.toFinset` |
| missing integer of π: a positive integer below the largest part that is not a part (overlined and plain parts count as the same size); s(∅) = 0 | `Overpartition.missing π = #{r ∈ range π.parts.sup \| 0 < r ∧ r ∉ π.parts}` (sup of ∅ is 0) |
| M_k(n) = #(k-tuples with total size n and an even total of missing integers) − #(those with an odd total) | `M k n = Nat.card {π : Fin k → Overpartition // Σ size = n ∧ Even (Σ missing)} − Nat.card {… ∧ Odd …}` |
| k ≡ 1 (mod 4), N ≡ 3,5 (mod 8) ⇒ M_k(4N) ≡ M_k(N) (mod 32) | `theorem main_32 (k N : ℕ) (hk : k % 4 = 1) (hN : N % 8 = 3 ∨ N % 8 = 5) : M k (4 * N) ≡ M k N [ZMOD 32]` |
| k ≡ 4 (mod 8), N ≡ 5 (mod 8) ⇒ M_k(4N) ≡ M_k(N) (mod 128) | `theorem main_128 (k N : ℕ) (hk : k % 8 = 4) (hN : N % 8 = 5) : M k (4 * N) ≡ M k N [ZMOD 128]` |

The Lean file starts from the combinatorial definition, not from the generating function: `M_eq` proves
M k n = [qⁿ]F^k, and `F_series`/`K_eq`/`G_eq` derive the product formula from scratch. So the paper's eq. (1.2) is
proved in the file, not assumed.

## Openness log (2026-12-23)
- arXiv API `id_list=2612.30858`: v1 only (18 Dec). arXiv search `all:"missing integers"`: the parent papers 2612.14686, 2611.40580, 2608.00278 and 2604.12557, plus this one. None claims the conjecture.
- DataCite (`dcq.sh`: "missing integers overpartition", "parity bias missing integers", "Kalita missing integers", "overpartition k-tuples parity bias", "Kalita Saikia overpartition"): only the arXiv DOIs, plus He's Zenodo 25121597 (k = 1 colored cancellation, an older topic).
- OpenAlex (3 queries) and Zenodo API (`"missing integers" overpartition`): nothing past the paper itself.
- Web search (plain words: "parity bias missing integers overpartition k-tuples M_k(4N)"): no proof found.
- trureturing mirror (`Problems`, `Blueprint`; read in place, no fetch, per lane rule): hits only on Bhoria–Eyyunni–Santra Question 3 (a threshold identity) and unrelated files. Nothing on 2612.30858.
- FlareZ123/sniper (`peers-shared`, 2,291 problem folders): `overpartition-missing-integer-dyadic` is the k = 1 parent paper (2612.14686, Q1 mod 64). No folder or file mentions 2612.30858, k-tuples or M_k. Issue #4658 is k = 4 of the *parent* Q1 (eventual periodicity mod 64), a different statement.
- All 68 repos in `peers-shared` (incl. formal-papers-2026, alphaproof-nexus-results, left-to-solve-dossiers, jvvk, derekblair): `grep -rIli 2612.30858` and k-tuple phrases found nothing.
- GitHub: `gh api search/issues q=2612.30858`: 0. `gh search code 2612.30858`: only RSS/arXiv-feed dumps. `gh search prs/repos` on the id, "missing integers overpartition" and "Kalita Saikia": the Kalita–Saikia *threshold* repos (Norton-threshold question, a different problem). Left to Solve and formal-conjectures issue searches: 0.
- lean4human `…OverpartitionMissingIntegerParityBias` (2026-12-11): that is Bhoria–Eyyunni–Santra Conj. 3.6 (M_e(n) > M_o(n) for n > 27, k = 1). It is a positivity claim at k = 1, not this congruence.
- cdev9/oeis-proof-notes code search "overpartition", and GitHub code search "M_k(4N)": 0 hits.
- Not separately checked: OEIS (the paper names no A-number, and M_k is not an OEIS family I could find by name). Google Scholar has no API here, so the web search above stands in for it.

## How the proof goes (details in PROOF.md)
The paper's own factorisation gives Σ M_k(n)qⁿ = D^k with D = φ(−q)·Π(1 + 4qʲ/(1−qʲ)) = (1+2A)(1+4B+16V+64R). Binomial
expansion mod 32 / mod 128 (`alg1`, `alg2`) reduces each claim to congruences between coefficients at 4N and at N.
The new arithmetic inputs:
1. a Jacobi-type pairing o₄(4N) = t₁ + 3t₂ + 4t₃ + 2t₄ (N odd), from r₂(2m) = r₂(m) via (u,v) ↦ (u+v, u−v) (`odd_four`);
2. δ(AB) ≡ d(N) (mod 4) for N ≡ 3, 5 (mod 8), from term-by-term divisor counts plus the Zagier and Jackson-type involutions (`dAB`);
3. t₂(N) = 2·#{x² + 4y² = N} for N ≡ 1 (mod 4), and the parities of d, σ, V (`t2_rep4`, `P2_delta`, `dB2`).

**Is it light?** Moderately. The paper already has the reduction, and its authors had the tools (they prove the mod 2^{α+3},
2^{α+4} families the same way). The new parts are the exact four-squares relation and the δ(AB) mod 4 computation, which
needs the windmill-type involutions. These are elementary, but they are not one line. An expert in this area would likely
finish it in a few days. This is a proof of an authors' conjecture, not a deep result.

## Numerical checks
- `checks/main.py`: the claim itself, direct series, k ≤ 60 and N ≤ 250 (4N ≤ 1000). No failures. Mod 64 (resp. 256) fails for 23 of the k, so the moduli cannot be raised in general.
- `checks/steps.py`: each arithmetic step (F5–F11 in PROOF.md) for N < 701.

## Provenance
An earlier lane left Lean parts A–D (`/Users/aadi/code/conjectures-scratch/overpartition-missing-integers/lean/`): the factorisation,
`alg1`/`alg2`, tau2–tau4, the Zagier/Jackson involutions and `M_eq` (D had two broken rewrites, fixed here). This lane added
the glue `F_shape`, the theta/four-squares part, `dAB`, the divisor lemmas and the two main theorems (`lean2/E–H.lean` in scratch), merged into one file.
Nothing was committed, pushed or posted.
