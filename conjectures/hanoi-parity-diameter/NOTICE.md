# Notice: third-party code

The lower bound A_n ≥ a_n is Finnegan Norris's work, from github.com/12fn/mehiri-parity-hanoi at commit 7dbba48d, under the Apache License 2.0. The license text is in `full-build/LICENSE-norris`.

- `full-source/peer-orig/`: his files as published.
- `full-source/peer-files/`: his files with our changes, made to build under our Mathlib. `full-build/norris-7dbba48d.patch` lists every changed file and line.

Two scratch files contain `sorry`: `full-source/dry/Dry/Chk.lean` and `full-source/split/Split/AsmTest.lean`. The final theorem does not import either one; see `REFEREE.md`.
