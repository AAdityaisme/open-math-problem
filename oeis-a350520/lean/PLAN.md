# H2 (oeis-a350520.R1.H2) Lean formalisation: running plan

Updated: 2026-12-02 03:40 PST

**DONE. H2 is fully proved; `tools/check.sh` verdict: accepted (see verdict.json in this folder).**

Target: `proofs/oeis-a350520.R1.H2.lean`, direct proof of `OMA.R_oeis_a350520_R1.H2`.
Route: direct (not through the merged R1.H2.R1, whose two steps are the whole problem for k >= 8).

## Architecture (differs from PROOF.md, same mathematics)

F = ZMod 2. D^k = `Polynomial.hasseDeriv k`. A slope is a pair (p, q), q > 0, standing for p/q.
(p,q) is an *upper slope* of monic u of degree M if for 1 <= l < M with D^l u != 0:
natDegree(D^l u) * q <= (M - l) * p.

Main theorem T (twisted collisions, total degree n = 2^K, q = n!), strong induction on b:
for monic P, Q of equal degree N, s with N * deg s = n, P', Q', s' != 0,
P o s o P = Q o s o Q, and (b, q) an upper slope of P and Q: natDegree (P - Q) = 0.
The induction on the bound b replaces the paper's induction on Theta (no sup or rational needed).

1. Hasse facts over F_2 (S2, C(N,k) even).
2. Additive polynomials `sig I = sum_{i in I} X^i`, I a set of powers of 2: additive, commute
   under comp, cancellation lemmas.
3. Symbol lemma in R[X] (R = F[c]): top coefficient of u(y+w) - u(y).
4. Lemma B, ROOT-FREE: substitute t = X^q, xi = c X^p in F[c][X]; the top coefficient in X of
   G(X^q + c X^p) - G(X^q), G = P o s o P, is sigma3 o S o sigma1 in F[c]. Equal for P and Q.
   Replaces the paper's argument with xi in Omega and the roots of Delta.
5. Common composites: minimal (alpha, beta), Lemma 2.1, the dual collision.
6. Omega part (Prop 4.2): algebraically closed valued field. S = {z : r0 z = r0 t, and
   v(P z - P t)^q < v(t)^(N p)} is closed under P- and Q-moves (no orbit closure needed);
   product over S is A o P = B o Q; base change of minimality by F_2-linear functionals;
   Vieta by induction on the root set. Output: (p-1, q) style strict bound for alpha.
7. Existence of (Omega, v, t): AlgebraicClosure (RatFunc (ZMod 2)) + Chevalley
   (`LocalSubring.exists_le_valuationSubring`).
8. Main induction and H2.

## Status

All sections are in the single file `proofs/oeis-a350520.R1.H2.lean` (1380 lines, namespace
`A350520H2`, then `theorem OMA.solution`). The per-section scratch files were removed after
assembly.

| # | Section | Main lemmas | State |
|---|---------|-------------|-------|
| 1 | Hasse facts | choose_two_pow_mod, hasse_low_bit, hasse_natDegree_lt, taylor_eval_sum, taylor_comp_sum | proved |
| 2 | Additive polynomials | sig, sig_comm, sig_cancel_A, sig_cancel_B | proved |
| 3 | Symbol lemma | exists_argset, argset_P2, symbol | proved |
| 4 | Lemma B | three_layers, lemmaB, lemmaB_diff | proved |
| 5 | Common composites | exists_min_cc, common_generator, dual_collision | proved |
| 6 | Valued field | val_aeval, root_bound, step41, fibre_prod, saturated_prod, base_change, vieta, prop42_valued | proved |
| 7 | Valued field exists | exists_valued, prop42 | proved |
| 8 | Induction | lower_slope, twisted, OMA.solution | proved |

Open: nothing.

## Log

- 03:10 PST PR check: open PRs touching a350520 are 145773 (H1 proof), 135775 (H2.R3),
  167620 (H2.R4), 176956 and 175414 (batches with reductions). None adds
  proofs/oeis-a350520.R1.H2.lean or proofs/oeis-a350520.lean.
- 03:34 PST `tools/check.sh proofs/oeis-a350520.R1.H2.lean .oma/workF/verdict.json`: accepted,
  25 s wall. Re-run 03:39 PST: accepted, 24 s. Peak memory 6.5 GB, of which 6.3 GB is the
  import alone.
- 03:35 to 03:38 PST PR check: same five open PRs, none adds the H2 proof or a full proof.
  GitHub returned 502 on the file lists of 176956 and 167620 (both are reductions by title).
