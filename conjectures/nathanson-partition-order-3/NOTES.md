# Nathanson's partition problem at order 3: working notes

Updated: 2026-12-10 21:45 PST. Newest first. **Clock correction (21:45):** the entry headers below first carried times I had not read from the clock ("2026-12-11 01:45", "23:30", "21:30"); the real times, from file timestamps, are in the headers now. The whole run was on the evening of 2026-12-10 PST. Scratch: `/Users/aadi/code/conjectures-scratch/round2-edge/nath/`. The result and all proofs are in `RESULT.md`; this file is the log.

## 2026-12-10 21:45: Theorem N in Lean, second read of the proof

- `lean/NathansonOrder3.lean` compiles (exit 0, no warnings, standard axioms only): `not_minimal_of_witness` and the instance `example_period_four` (period x z x y, 8 removable).
- Re-read 3.1 and 3.3–3.6 of RESULT.md step by step and re-derived each (C types 1–6, Lemma W, D1 types 1–6, D2, D3 types 1–6, D4, E, fork, chain, Lemma R). No gap found. Also checked the theorem against Chen–Sándor–Yang's mod-6 Theorem C by hand for all six shifts: consistent.
- Scripts copied to `checks/`.
- Not done: Lean for the minimal direction; a referee who is not this model; the three unread papers.

## 2026-12-10 about 21:10 (file time): paper proof complete, constructions machine-checked

- **Statement found and proved.** Write Y ◁ X if Y − 1 ⊆ X. A is not minimal iff some pair Y ◁ X has a witness p ∈ X (p + 1 ∈ X, or p ≥ 1 and p + 1 in the third class). Then 2^(p+1) is removable and every n > 2^(p+3) avoids it.
- **Correction to the earlier entry below:** it said proofs of Theorems 1 and 2 were "written (RESULT.md)" when that file did not exist yet. They are written now, as Theorem N and Proposition C of RESULT.md.
- **How the remaining case fell.** Listing removable powers of two for the 154 "remaining case" colourings showed: with a single relation y ◁ x, A is minimal exactly when every x-position p ≥ 1 is followed by y (48 of 141, zero exceptions); an x at position 0 may be followed by z. Fork is never minimal, chain only for residues mod 3.
- **Non-minimal direction** is one argument for both kinds of witness (Theorem N): case split on the colour parts of n, using 2^q = 2^p + 2^p and n_y = 2m with m of colour x. The exceptions n = 3 + 2^s at p = 0 are real and reappear as Propositions D2, D4.
- **Minimal direction**: canonical n = a + u + v with chosen digits of u, v set, then nine types of other representations excluded by carry lemmas T (two colours, carries ≤ 1) and O (one colour, carries ≤ 2). Cases: C (a's colour not involved), D1/D2 (a of colour x), D3/D4 (a of the third colour), E (residues mod 3).
- **Checks:** `verify_final.py 11 150 150` and `12 200 200` (all pass), `examples.py`, the three scans against `rule.py` (3,681 colourings; 7 flagged, all explained by the scan's a < 512 cut, `mism.py`).
- **Self-referee pass** over every step of RESULT.md after writing: one wording fix (D2, "s ≥ r"), and the consequences list was wrong in its first draft (a block colouring starting with z z has x ◁ z with a witness; period x z x y is a fork, not a single relation). Fixed and brute-forced.
- **Prior art, second sweep (same evening):** three more arXiv listing queries, two web searches. Nothing claims order 3. Unread: Ling–Tang 2020 (Bull. Aust. Math. Soc.), Fang 2026 (JNT), Chen 2025.
- **Not done:** Lean; a second-model referee; order h ≥ 4.

## 2026-12-10 about 20:30 (folder created 20:28): framework and first two theorems

- For a ∈ A let E_a = {n : every representation n = e₁+e₂+e₃ uses a}. A is minimal iff E_a is infinite for every a.
- Digit data of a representation: m_c = number of summands of colour c, d_b = number of summands with bit b. Carries c₀ = 0, c_{b+1} = ⌊(d_b + c_b)/2⌋. Carries are ≤ 1 with two colours, ≤ 2 with one.
- A bit of n at a position whose colour is absent from the representation must be produced by a carry of exactly 1. Blocking those carries forces the three-colour representation.
- Relation y ← x (now written y ◁ x): 0 ∉ W_y and W_y − 1 ⊆ W_x. Then every element of A(W_y) is twice an element of A(W_x).
- Theorem 1 (not minimal if y ◁ x and W_x has two consecutive integers) and Theorem 2 (minimal if no relation) found; remaining case open at that time.

## 2026-12-10, before 20:28: computation set-up

- `nath.py`: E_a by FFT convolution identity; validated against Chen–Chen's h = 2 theorem and against the two known h = 3 theorems.
- `scanpow.py 2 6` → `pow_p2_m6.txt`: 1,089 eventually periodic colourings. `an2.py`: no relation → 453 minimal, 0 not; some relation with a consecutive source → 0 minimal, 482 not; remaining → 49 minimal, 105 not.
- In every non-minimal colouring of the scan some power of two is removable.

## Problem

Colour ℕ with three colours (classes W₁, W₂, W₃, all infinite). A = positive integers whose binary digits all sit at positions of one colour. A is an asymptotic basis of order 3 (Nathanson 1988). When is it minimal? Open per Tang arXiv:2610.23152 (Oct 2026) and Chen–Sándor–Yang 2024.
