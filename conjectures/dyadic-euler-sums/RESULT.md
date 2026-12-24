# dyadic-euler-sums: MathOverflow 448144

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23. Solver lane (Claude Opus 5.6). Nothing committed, pushed or posted.

**Status: proved in full, all n ≥ 0 and all integers m, k, with a complete Lean proof. The proof is light, and its
analytic half was already public.** Left to Solve proved the T₁ half of MO 475505 (same author, same A) in Lean on
2026-11-28. What is new here is the link from the binary recursion to that triangle, a short double-count.

**Decision for the orchestrator:** the brief says "a general theorem that implies the claim = already settled".
475505 does not mention b or binary expansions, and it implies 448144 only after step 1 of PROOF.md. I read that as
"open, but a short corollary of a known result". If it is counted, credit 475505 / Left to Solve.

## The five checks
1. **Published as open: yes.** [MO 448144](https://mathoverflow.net/questions/448144) (user231922, 2023-06-03): "I conjecture that s(n,m,k)=a(n+1,m,k)" ... "Is there a way to prove it?" The scout names the author as Kurkov; the MO account now shows only as user231922.
2. **Open today: yes for the statement itself, in everything I searched; its harder half was already proved** (log below).
3. **Whole statement: yes.** All n ≥ 0, all integers m, k. Negative k is read as a power of the inverse series.
4. **Lean: yes.** No `sorry`, no `native_decide`, no added axioms. `#print axioms` gives [propext, Classical.choice, Quot.sound].
5. **Statement match: yes**, table below.

## Statement side by side
| Source | Lean (`DyadicEulerSums`) |
|---|---|
| ℓ(n) = ⌊log₂ n⌋ | `ell n = Nat.log 2 n` |
| f(n) = n − 2^ℓ(n) | `f n = n - 2 ^ ell n` |
| wt(2n+1) = wt(n)+1, wt(2n) = wt(n), wt(0) = 0 | `wt`; these are the lemmas `wt_two_mul_add_one`, `wt_two_mul`, `wt_zero` |
| T(n,k) = ⌊n/2^k⌋ mod 2 | `T n k = n / 2 ^ k % 2` |
| b(n) = m(ℓ(n)−2wt(n)+3) b(f(n)) + Σ_{j=0}^{ℓ(n)} k(1−T(n,j)) b(f(n)+2^j(1−T(n,j))) | `b_rec`, for n ≠ 0 |
| b(0) = 1 (only in the PARI code: `v[1]=1`) | `b_zero` |
| s(n) = Σ_{j=0}^{2^n−1} b(j) | `s m k n = ∑ j ∈ range (2 ^ n), b m k j` |
| A = exp(x + m∬A^k) | `IsEgf m k A`; existence and uniqueness: `existsUnique_isEgf` |
| a(n) = n! [xⁿ] A | `a m k n = n.factorial * coeff n (egf m k)` |
| **s(n,m,k) = a(n+1,m,k)** | **`conjecture (m k : ℤ) (n : ℕ) : (s m k n : ℚ) = a m k (n + 1)`** |

`s_eq_coeff` states the same for any A satisfying the equation. A kernel-checked example gives s(0..3; 1, 3) = 1, 2, 7, 34,
matching A234239.

## Prior work that overlaps
- [MO 475505](https://mathoverflow.net/questions/475505) (2024) has the same A and conjectures that the row sums of T₁ are a(n). A234239 links to it.
- Left to Solve: `statements/mo-475505.lean` and `proofs/mo-475505.lean`, by connoranderson. PRs 23260 and 35003 were merged 2026-11-28. I opened the full statement file and the first 30 lines of the proof. Its docstring describes the same method: differentiate a monomial, track exponents, evaluate at zero.
- Its `row p q 0 n i` recursion equals P(n,i) in PROOF.md with p = m, q = k.
- **Independence:** `check.py`, with the weight recursion (1), was written before I had seen any Left to Solve proof. Before writing the Lean file I had seen a one-line summary of the 475505 method and part of their proof of the sibling MO 445990 (PR 72786), which also uses a bit-incidence lemma. No code was copied, but do not claim the method as independent.
- Peter Taylor's comment on 448144 gives a closed form for A^k when k ≠ 2m. He does not address the conjecture.

## Openness log (2026-12-23)
- MO API, live: 448144 has 0 answers and 6 comments, none a proof. 475505 also has 0 answers.
- Left to Solve: no `statements/` or `proofs/` file for mo-448144 (404).
- Shared clones, grep for MO id 448144, A234239 and the title slug: no hits in trureturing (Problems, Blueprint), FlareZ123/sniper or the other peer repos. The clones were read as they stood, not refreshed. For 475505 the only hits were in `oneski_left-to-solve-dossiers`.
- GitHub: code search for "A234239", the MO URL, "mo-448144", and "dyadic" with "up/down numbers": 0 hits. Issue search for A234239: 0; for 448144: only unrelated PR numbers. formal-conjectures: 0.
- Zenodo API: "A234239", 448144 with mathoverflow, Kurkov with mathoverflow, and three plain-word queries: 0. "up/down numbers" in titles: one unrelated record (22313734, modular periodicity).
- arXiv API: Kurkov with binary, and "Euler numbers" with "binary expansion": 0. The "up-down numbers" query returned HTTP 429, so it is **unread**.
- OEIS: entry A234239 opened; the shifted data 1,7,34,209,... finds no other entry; no entry cites question 448144.
- Web search, 3 queries: no proof found. Google Scholar was not searched.

## Numerical check
`check.py` (2 s): 56 pairs, m in −3..3 and k in −3..4, blocks to 2^12. It checks the literal b recursion against the
e.g.f., and the weight recursion (1) of PROOF.md coefficient by coefficient. All pass.

## Files
- `DyadicEulerSums.lean` (copy of `/Users/aadi/code/conjectures-lean/Conj/DyadicEulerSums.lean`), `lean.log`, `check.py`, `PROOF.md`
- Rerun: `cd /Users/aadi/code/conjectures-lean && lake env lean Conj/DyadicEulerSums.lean`
