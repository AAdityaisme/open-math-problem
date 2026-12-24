# Lean port of the minimal direction: running log

Updated: 2026-12-10. Workspace `/Users/aadi/code/conjectures-lean`, files `Conj/NathansonOrder3*.lean`; copies and
`.check.log` files (real output of `lake env lean Conj/<File>.lean`) in this folder.

## Status: done

`nathanson_order_three` compiles; every main theorem depends only on `propext`, `Classical.choice`, `Quot.sound`.
`grep -n "sorry\|admit\|native_decide\|^axiom"` over all five files: no hits. The original file
`NathansonOrder3.lean` is unchanged (definitions `val`, `A`, `Good`, `Rep`, `IsAsymptoticBasis3` as before).

| File | Lines | Main results |
|---|---|---|
| `NathansonOrder3.lean` (existing) | 467 | `not_minimal_of_witness` (Theorem N) |
| `NathansonOrder3Carry.lean` | 352 | `Carry` structure (d b + c b = 2 c (b+1) + N b); F3, F4 (`canon`), T1–T3 (`t1`, `up`, `stepN`, `stepM`, `descent2`), O1–O3 (`o1`, `o2`, `odesc`, `o3`); `RepData.carry`: every representation gives carry data |
| `NathansonOrder3Master.lean` | 256 | `contains_of_full`: Propositions C, D1, D3, E in one statement |
| `NathansonOrder3Sparse.lean` | 265 | `forced_D2`, `forced_D4` (n = 3 + 2^r) |
| `NathansonOrder3Main.lean` | 303 | `basis_A` (Fact 0), `no_fork` (Lemma R), Lemma W pieces, `forced`, `minimal_of_noWit`, `nathanson_order_three` |

## Final statement

```lean
theorem nathanson_order_three (χ : ℕ → Fin 3) (hinf : ∀ c, {b | χ b = c}.Infinite) :
    (∃ a ∈ A χ, IsAsymptoticBasis3 (A χ \ {a})) ↔
      ∃ x y, x ≠ y ∧ (∀ b, χ b = y → 1 ≤ b ∧ χ (b - 1) = x) ∧
        ∃ p, χ p = x ∧ (χ (p + 1) = x ∨ (1 ≤ p ∧ χ (p + 1) ≠ y))
```

## Where the formal route differs from the paper (same theorem)

- **One test number instead of four tailored sets R.** For `a = val F₀` of colour i, the test number is
  `val (F₀ ∪ {b < M : χ b ≠ i})`: every non-i position below a large M is a digit. Every set R in Props C, D1, D3, E
  consists of non-i positions, so this n has all the digits those proofs use, and one proof covers all four.
- **Five "lead" conditions replace the case split by relation shape.** With `Lead χ X b := b = 0 ∨ χ (b-1) ≠ X`,
  `contains_of_full` assumes H1 (a j-position that leads away from i, or sits just above a digit of a that does),
  H2 (same for k), H3 (some non-i position leads away from i), H4 (a k-position or a digit of a that leads away
  from j), H5 (same with j, k swapped). In `Main`:
  - H3 always holds under no witness (otherwise j ◁ i and k ◁ i: the fork, refuted by `no_fork`).
  - H1 fails only if a = 1, χ 0 = i, χ 1 = k and j ◁ i: the D2 situation (`lead_H1`).
  - H4 fails only if a = 2, χ 0 = j, χ 1 = i and k ◁ j: the D4 situation (`lead_H4`).
  - H2, H5 are the same lemmas with j and k swapped.
  The chain (Prop E) needs no separate treatment: residue classes satisfy H1–H5.
- **Fact 0** is proved for n > 4 (enough for an asymptotic basis) by splitting the binary digits of n into three
  monochromatic pieces (`three_parts`, `rep_of_parts` from the existing file), with direct cases for 1 or 2 digits.

## Gaps or errors in the paper

None found. Every statement the formal proof needed from sections 3.1 and 3.3–3.6 held as written, including the
position-0 cases (D2 needs only r ∈ W_z, r ≥ 2; D4 also needs r − 1 ∉ W_z, supplied by `exists_r`).
