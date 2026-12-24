# Lean sources for rounds 2 to 4

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

59 files, copied byte for byte from the working Lean project. Which file proves what: `../conjectures/CLAIMS-2026-12-24.md`.

Toolchain: `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`.

```
lake exe cache get && lake env lean Conj/<File>.lean
```

6 files import others in this folder: `FracrootFloorBfile`, `InverseKcrossRest`, `NathansonOrder3Carry`, `NathansonOrder3Main`, `NathansonOrder3Master`, `NathansonOrder3Sparse`. Build those by module name instead, for example `lake build Conj.InverseKcrossRest`.

Every main theorem prints only `propext`, `Classical.choice` and `Quot.sound`, or a subset. There is no `sorry` and no `native_decide`. `FracrootFloor.lean` has no `#print axioms` line of its own; its RESULT.md records the check. `FracrootFloorBfile.lean` is a generated data check against the OEIS b-files, not a theorem anyone needs.

`HanoiParityDiameter.lean` proves the upper bound and the equivalence only. The complete theorem also needs Finnegan Norris's lower bound (Apache-2.0). Its sources and logs are in `../conjectures/hanoi-parity-diameter/`; start with `NOTICE.md` there.
