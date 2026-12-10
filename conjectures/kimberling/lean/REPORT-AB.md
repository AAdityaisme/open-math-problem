# Lane AB report: A325494, A325495, A325532, A325533

Updated: 2026-12-09. Lane AB of `lean-brief.md`. **All four entries proved, standard axioms only, no corrections to the paper proofs needed.** Files are in `the Lean workspace: Conj/` with copies and check logs in this folder.

| Entry | State | Check time (wall, incl. Mathlib load) | Lines |
|---|---|---|---|
| A325494 | proved | 21 s | 454 |
| A325495 | proved | 63 s | 567 |
| A325532 | proved | 22 s | 470 |
| A325533 | proved | 56 s | 571 |

## A325494: proved

**Statement** (`Conj/A325494.lean`):

```lean
def f (y : ℕ) : ℕ := 2 * y + 1
def g (y : ℕ) : ℕ := 3 * y
def A325419 (n : ℕ) : ℕ := seq f g (n - 1)
def A325494 (n : ℕ) : ℕ := A325419 (n + 1) - A325419 n
theorem main : ∀ n, 1 ≤ n → A325494 n ∈ ({1, 2, 3} : Set ℕ)
```

`seq`, `excluded`, `next` and the gap lemmas are the shared framework copied verbatim from `A325444.lean` (the `Avoid` namespace) and `A325497.lean` (the `Lvl1` valuation toolkit).

**Check log** (`A325494.check.log`):

```
'A325494.main' depends on axioms: [propext, Classical.choice, Quot.sound]
exit=0
```

**OEIS comparison.** Two `decide +kernel` examples in the file: the first 40 terms of `A325419` equal the OEIS data of A325419 (1, 2, 4, 7, 8, …, 67, 68), and the first 40 terms of `A325494` equal the OEIS data of A325494 (1, 2, 3, 1, 2, …). Offset 1 for both, as in the OEIS headers (`%O A325494 1,2`).

**Proof shape.** `row0` (strong induction: `n ≡ 0 (mod 6)` is a member iff `v₃(n)` is even), `rows13` (one strong induction for rows 3, `7 mod 12` and `1 mod 12` of Lemma A, which need each other), `key` (the key step), `window` (every `(x, x + 3]` holds a member), then `main` through `gap_mem`. Row 5 of Lemma A is not needed for A325494.

**Corrections to the paper proof.** None. Every step of Lemma A rows 0, 1, 3 and the key step went through as written.

## A325495: proved

**Statement** (`Conj/A325495.lean`):

```lean
def f (y : ℕ) : ℕ := 2 * y + 1
def g (y : ℕ) : ℕ := 3 * y
def A325419 (n : ℕ) : ℕ := seq f g (n - 1)
noncomputable def A325420 (n : ℕ) : ℕ := Nat.nth (IsCompl f g) (n - 1)
noncomputable def A325495 (n : ℕ) : ℕ := A325420 (n + 1) - A325420 n
theorem main : ∀ n, 1 ≤ n → A325495 n ∈ ({1, 2, 3, 4} : Set ℕ)
```

`IsCompl f g x` is `0 < x ∧ x ∉ Set.range (seq f g)`, and `isCompl_iff` restates it as "positive and not a term of A325419", as in `A325497.lean`.

**Check log** (`A325495.check.log`):

```
'A325495.main' depends on axioms: [propext, Classical.choice, Quot.sound]
exit=0
```

**OEIS comparison.** The first 40 terms of `A325419` against OEIS (`decide +kernel`), `A325420 i` for i = 1..17 (3, 5, 6, 9, 12, 15, 17, 21, 23, 24, 27, 29, 30, 33, 37, 39, 41, each through `Nat.nth_count` and a kernel-decided count), and `A325495 i` for i = 1..16 (2, 1, 3, 3, 3, 2, 4, 2, 1, 3, 2, 1, 3, 4, 2, 2), all equal to the OEIS data. Offset 1 (`%O A325495 1,1`).

**Proof shape.** The A325494 lemmas (`row0`, `rows13`) plus `row5` (strong induction: `n ≡ 5 (mod 6)` is a member iff `v₂(n + 1)` is even), `no_triple` (for `n ≡ 0 (mod 6)`, `n ≥ 6`, not all of `n − 1, n, n + 1` are members), `window` (every `(x, x + 4]` holds a non-member), then `main` through `compl_gap_mem`.

**Corrections to the paper proof.** None. One step the paper leaves implicit: "v₂(n) even, so 4 | n" uses that `n` is even, so `v₂(n) ≥ 1`; in Lean, `n ≡ 2 (mod 4)` gives `v₂(n) = 1` by `val2_exact`.

## A325532: proved

**Statement** (`Conj/A325532.lean`):

```lean
def f (y : ℕ) : ℕ := 2 * y - 1
def g (y : ℕ) : ℕ := 3 * y
def A325442 (n : ℕ) : ℕ := seq f g (n - 1)
def A325532 (n : ℕ) : ℕ := A325442 (n + 1) - A325442 n
theorem main : ∀ n, 1 ≤ n → A325532 n ∈ ({1, 2, 3} : Set ℕ)
```

**Check log** (`A325532.check.log`):

```
'A325532.main' depends on axioms: [propext, Classical.choice, Quot.sound]
exit=0
```

**OEIS comparison.** The first 40 terms of `A325442` (1, 2, 4, 5, 8, …, 65, 68) and of `A325532` (1, 2, 1, 3, 2, …) equal the OEIS data (`decide +kernel`). Offset 1 (`%O A325532 1,2`).

**Proof shape.** `row0` (as in A325494; for `x ≡ 0` the map `2y − 1` gives no preimage because `2y − 1` is odd for `y ≥ 1` and 0 for `y = 0`), `row1` (strong induction: `n ≡ 1 (mod 6)`, `n ≥ 7`, is a member iff `v₂(n − 1)` is even), `rows35` (one strong induction for row 3, `5 mod 12` and `11 mod 12`), `key` (`n ≡ 0 (mod 6)` with `v₃(n)` odd gives `n − 1 ∈ S`), `window` (every `(x, x + 3]` holds a member), `main` through `gap_mem`. `row1` is not needed for A325532 but is shared with A325533.

**Corrections to the paper proof.** None.

## A325533: proved

**Statement** (`Conj/A325533.lean`):

```lean
def f (y : ℕ) : ℕ := 3 * y
def g (y : ℕ) : ℕ := 2 * y - 1
def A325442 (n : ℕ) : ℕ := seq f g (n - 1)
noncomputable def A325443 (n : ℕ) : ℕ := Nat.nth (IsCompl f g) (n - 1)
noncomputable def A325533 (n : ℕ) : ℕ := A325443 (n + 1) - A325443 n
theorem main : ∀ n, 1 ≤ n → A325533 n ∈ ({1, 2, 3, 4} : Set ℕ)
```

**Map order.** The OEIS name lists `2y − 1` first. Here `f = 3y` and `g = 2y − 1`, because `compl_gap_mem` (the framework lemma that the complement is infinite) needs `y < f y` for all `y ≥ 1`, and `2y − 1` fails at `y = 1`. Sibling `A325531.lean` swaps its maps for the same reason. The swap does not change the sequence: the framework's `excluded L x` is `x == 0 || L.any (fun y => x == y || x == f y || x == g y)`, symmetric in `f` and `g`, and the file's `decide +kernel` check of the first 40 terms of `A325442` against OEIS passes with this order.

**Check log** (`A325533.check.log`):

```
'A325533.main' depends on axioms: [propext, Classical.choice, Quot.sound]
exit=0
```

**OEIS comparison.** The first 40 terms of `A325442` (`decide +kernel`), `A325443 i` for i = 1..17 (3, 6, 7, 9, 12, 15, 19, 21, 24, 25, 27, 30, 31, 33, 35, 39, 42), and `A325533 i` for i = 1..16 (3, 1, 2, 3, 3, 4, 2, 3, 1, 2, 3, 1, 2, 2, 4, 3), all equal to the OEIS data. Offset 1 (`%O A325533 1,1`).

**Proof shape.** The A325532 lemmas (`row0`, `row1`, `rows35`), then `no_triple` (for `n ≡ 0 (mod 6)`, `n ≥ 6`, not all of `n − 1, n, n + 1` are members: `v₃(n)` even, `v₂(n)` even so `4 | n`, so `n − 1 ≡ 11 (mod 12)` needs `v₃(n)` odd), `window` (every `(x, x + 4]` holds a non-member), `main` through `compl_gap_mem`.

**Corrections to the paper proof.** None. Same implicit step as A325495: "v₂(n) even, so 4 | n" uses `n` even.

## Notes for review

- All four files start with `import Mathlib` only. No `sorry`, `native_decide`, `admit` or `maxHeartbeats` (grep count 0 in each). Checked one file at a time with `lake env lean`; no `lake build`, `lake update` or `leanchecker` was run.
- The shared framework (`Avoid` namespace, 230 lines, and `Lvl1` valuation toolkit, 70 lines) is a byte-for-byte copy of the blocks in `A325444.lean` and `A325497.lean` (the two `Avoid` blocks are identical to each other).
- The residue facts in the paper proofs (Lemma A rows 0, 1, 3, 5; Lemma B rows 0, 1, 3, 5; both key steps) each became one named Lean lemma, so a reviewer can match them to `last-five-proofs.md` one to one.
- Scratch parts used to assemble the files: `scratch (not in this repository): kimberling-last-five/AB/`.
