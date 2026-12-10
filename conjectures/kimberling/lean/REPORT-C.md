# Lane C report: A325519 in Lean

Updated: 2026-12-09. Lane C of `lean-brief.md`: A325519 only (section 3 of `last-five-proofs.md`, lemmas C1 to C8 and the reduction modulo 36).

## A325519: proved

- **File:** `the Lean workspace: Conj/A325519.lean`, copied to `lean/A325519.lean` in this folder. 651 lines. Starts with `import Mathlib` and imports nothing else.
- **Check:** `lake env lean Conj/A325519.lean`, 86 s wall time. Log: `lean/A325519.check.log`.
- **Axioms:** only `propext`, `Classical.choice` and `Quot.sound`. The file has no `sorry`, no `native_decide`, no `axiom` and no checking-disabling option. Its only `set_option` is `linter.dupNamespace false`, the same as in every sibling file.

### The exact `main` statement

```lean
/-- First map in the name of A325425. -/
def f (y : ℕ) : ℕ := 2 * y

/-- Second map in the name of A325425. -/
def g (y : ℕ) : ℕ := 3 * y / 2

def A325425 (n : ℕ) : ℕ := seq f g (n - 1)
noncomputable def A325426 (n : ℕ) : ℕ := Nat.nth (IsCompl f g) (n - 1)
noncomputable def A325519 (n : ℕ) : ℕ := A325426 (n + 1) - A325426 n

theorem main : ∀ n, 1 ≤ n → A325519 n ∈ ({1, 2, 3, 4, 5, 6, 7} : Set ℕ)
```

`seq`, `IsCompl` and `compl_gap_mem` are the shared `Avoid` framework. I copied it verbatim from `Conj/A325497.lean` and checked it with `diff`: the only difference is A325497's docstring for its own valuation toolkit (`Lvl1`), which is not part of the framework and which this file does not use. The maps and the 40-term `A325425` check are the same as in `Conj/A325518.lean`.

### Check log (complete)

```
'A325519.main' depends on axioms: [propext, Classical.choice, Quot.sound]
exit=0
```

### Comparison with the OEIS

- **Name, wording and offset** (from `scratch (not in this repository): oeisdata/seq/A325/`):
  - A325519 `%N`: "Difference sequence of A325426." `%C`: "Conjecture: every term is in {1,2,3,4,5,6,7}." `%O 1,1`.
  - A325426 `%N`: "Complement of A325425." `%O 1,1`.
  - A325425 `%N`: "a(n) is the least number not 2*a(m) or floor(3*a(m)/2) for any m < n." `%O 1,2`.
  - The definitions above use offset 1 for all three: `A325426 1 = 2`, and `A325519 n = A325426 (n+1) − A325426 n` for n ≥ 1.
- **Checked in the Lean kernel (inside the file):**
  - The first 40 terms of A325425 equal the OEIS data (`decide +kernel`).
  - The first 21 terms of A325426 (2, 4, 6, 7, 10, …, 43) are proved one at a time as `A325426_1` to `A325426_21`, through `Nat.nth_count` with a kernel `decide` of `Nat.count`.
  - The first 20 terms of A325519 (2, 2, 1, 3, 2, 1, 3, 2, 3, 1, 3, 3, 2, 4, 2, 2, 1, 1, 3, 3) are each an `example` that rewrites with those lemmas.
  - I stopped at 20 because each term costs more kernel time than the one before: at 21 values the file takes 86 s.
- **Checked in Python (outside the file):** I ran the greedy definition up to 5000. It matches all 63 listed terms of A325425, all 61 of A325426 and all 86 of A325519, and the largest gap of the complement below 5000 is 7.

### Corrections to the paper proof

I found no error and no gap: every step of C1 to C8 and of the final reduction went through as written. Five points differ from the write-up. None of them changes `main`.

1. **C6 has a weaker hypothesis in Lean.** It is proved for every even M > 0; the paper's condition 3 ∤ M is never used. Each walk step (`step_odd`) needs only that x = 1 + 3ᶜM is odd and ≡ 1 (mod 3), and that 3ᶜ⁻¹M ≥ 1 so that x > 1. M even and M > 0 give all three. The statement is `Mem (1 + 3^c * M) ↔ (Mem (1 + 2^c * M) ↔ c % 2 = 0)`, which is the paper's "xor [c odd]".
2. **C5 splits on s mod 6** (x = 24s + 16) and not on "s odd / s = 2r with r mod 3". The four cases are the same.
3. **The final reduction is a window lemma.** For every x ≥ 0, some e with 1 ≤ e ≤ 7 puts x + e in the complement.
   - If x mod 36 ≤ 33, the next residue in {7, 10, 16, 22, 25, 28, 30, 34} works, by C3 and C4. This is 34 generated cases, each closed by `omega`.
   - If x mod 36 is 34 or 35, C8 is applied with K = ⌊x/36⌋ + 1 ≥ 1.
   - This covers small x as well, so the paper's separate "below 7" remark is not needed.
   - `compl_gap_mem` and `first_gap_le` then turn the window into the gap statement, the same way as in A325518 and A325497.
4. **No `Claim` bundle.** C2 is a direct `Nat.strong_induction_on`. The other lemmas use C1, C2 and each other in order, with no simultaneous induction.
5. **The preimage table is never stated as one lemma.** Every "only preimage is p" step uses `mem_iff_not`, whose uniqueness side condition `omega` closes from the definitions of f and g.

### Map from the paper's lemmas to the Lean names

| Paper | Lean |
|---|---|
| C1 | `c1` |
| C2 | `c2`, plus `c2_pow` (C2 applied b times) |
| C3 | `c3a` (7 mod 9), `c3b` (10 mod 12), `c3c` (30 mod 36) |
| C3′ | `c3'` |
| C4 | `c4` |
| C5 | `c5` |
| C6 | `step_odd` (one step), `c6` |
| C7 | `c7`, with `pow2_mod3` for 2ᵇ mod 3 |
| C8 | `c8` |
| reduction mod 36 | `compl_of_res`, `window`, `main` |

Scratch files (the generator and the proof pieces) are in `scratch (not in this repository): kimberling-last-five/C/`.
