# Erdős #881 at order 5 (then 4, 3): working log

Newest first.

## 2026-12-09 (Lean: filter lemma checked; wrap-up)
- Lemma 3.8 (defect filter) Lean-checked twice: inside a private copy of the k>=6 project
  (scratch/lean/Erdos881Low/Filter.lean) and standalone in conjectures-lean/Conj/Erdos881Order5Filter.lean.
  Axioms: propext, Classical.choice, Quot.sound. Copies in ./lean/.
- Audit of `5 <= w` in the k>=6 Lean: only numeric ineqs + phase + plant_bad2 (3 <= g) + plant_no_sum + (R4) 1,2 < w.
  Matches the paper's list.
- Full port not attempted: ~69 lemmas carry `5 <= w`, beta/theta/gamma hard-coded, Phase/Plant need restructuring.
  Next step for whoever continues: port in scratch/lean (builds, 8951 jobs), then a second-model referee of order5-proof.tex.

## 2026-12-09 (RESULT.md written; pass 2 on new pieces; k = 4 analysis)
- RESULT.md: status "settled (k = 5 only, on paper)". check_ineq_w4.py: 76 exact checks pass.
- Pass 2 re-read of the actual tex for: filter lemma, P_c (counts, three bullets, (N1)), Claim encoding, step (vi),
  P_2 deterministic case, P_3 size, R5 vs T_stage definition (line ~675: T_stage = {y : Qy + t = n_b, t in (w+2)O_ext}),
  planted ranges, Prop lev/low, St1-St3 uses in stage. No gap.
- Sanity: the w = 4 result parallels Kiss-Rozgonyi-Sandor / Cilleruelo (Sidon bases of order 4 by the probabilistic
  method); w = 3 would need X Sidon with 3X covering, i.e. the Erdos-Sarkozy-Sos order-3 problem (Pilatte 2023, number
  theory, not probabilistic). Consistent: the filter works at w = 4 and not at w = 3.
- k = 4 route (unproved, for the record): Cilleruelo-style "3 + eps": many translators per residue class (m ~ C log Q+),
  3X covers only a constant fraction tau per level, a target g is covered if some (g - c)/Q in 3X (Janson); Type 1'
  singleton planted value made random by choosing the head pair (h1, h2) per c among ~Q/2 pairs. Big redesign.
- Lean: private copy of the k>=6 project at scratch/lean (builds, 8951 jobs up to date). 69 lemmas take 5 <= w;
  beta/theta/gamma hard-coded (8, 9, 8w-2); 256/512 literals in 138 places. Port estimate: large.

## 2026-12-09 (draft complete, compiles; self-referee pass 1 done)
- Appendix rewritten for w = 4 (N1 = P_c bound, N2-N8, St1-St3 with 1024/2048, a-d). Section 9 rewritten.
- Compiles with tectonic (scratch/bin/tectonic), 0 undefined refs. Only overfull hboxes inherited from the k>=6 file.
- Pass 1 checks: filter lemma cases r = 1, 2, 3; P_c three bullets incl. beta = t 1_R impossible (|wt| >= 4Q > 2Q);
  Claim encoding (o only encodes Q z_o); P_2 deterministic case; P_3 size case; R5 three cases; planted ranges at g = 2, 3;
  Prop lev/low with 1024/2048; (N1)-(N8) arithmetic. No gap found yet.
- Next: numeric check script for the appendix at i = i_0 and large i; pass 2 on stage text; decide on Lean.

## 2026-12-09 (draft order5-proof.tex written, not yet checked)
- order5-proof.tex = lower-orders-proof.tex with w = 4 and these edits: params (10, 11, 38), i_0 = 100; Def defect +
  Lemma filter (new); phase: B_1 removed, P_c added, (iii) via filter; planting: hyp 0 in O, n < Q(D+1)L, (R5);
  P_2 refined count + deterministic case; P_3 constant case by size; stage: Lemma R5 from T_stage avoidance.
- Still to do: appendix (N1) = P_c bound, (N7) refined, constants at w = 4; section 9 rewrite; compile; self-referee.

## 2026-12-09 (plan for k = 5, w = 4; unproved until RESULT.md says otherwise)
The three w >= 5 uses in lower-orders-proof.tex, re-examined:
- (ii) planting P_3, 2(w-2) > w: NOT needed. In the constant-multiplicity case the planted part contributes
  Q * sum_eta m_eta kappa_eta <= n = Q D L + b, and every kappa >= (D - 1/2) L, so sum m_eta <= 1 by size.
- (iii) planting P_2, w - 2 > 2: at g = 2 a constant d = +1 on a whole size-2 group means p = both labels of eta.
  Then p' is either the full other size-2 group (kappa equal => same pair eta, contradiction) or has no planted label,
  i.e. Q kappa in 2(O_ext u Q X_s). That is ruled out by T_stage avoidance in FF (1-, 2-fold sums, 1, 2 < w) and by size.
  Add hypothesis (R5) to the planting proposition; verify it in the stage.
  Also the P_2 count must be refined to codes containing >= 1 planted label (else (N7) fails at w = 4).
- (i) phase B_1 first moment: replace by a FILTER. Drop labels whose value Qz is in Old, or in the support of a
  B_2 defect or shifted defect of Old u QZ. New sub-event P_c(u): some label of a representation of u is bad.
  (C2) applies (code vector cannot be t * 1_R since its positive mass is <= 2 < w = 4).
  P(P_c) <= 5 w K^w (|Old| + wK)^3 (1 + sigma) / E^2.
- Exponents: need 4 beta >= gamma + 2 (P_m) and 4 beta + 3 theta + 2 <= 2 gamma (P_c), theta = beta + 1 => beta >= 9.
  Choose (beta, theta, gamma) = (10, 11, 38): 2^beta = 1024 replaces 256, 2^theta = 2048 replaces 512.
- w = 3 (k = 4) is out of reach for this filter: per-label defect probability ~ |Old|^3/lo >= K^3/lo ~ Lambda >> 1.

## 2026-12-09 (prior art, done)
- formal-conjectures: PR #9223 (merged 2026-12-03) marks #881 disproved via k = 17; PR #7858 (open) k = 2 yes; PR #8579 docs only. Nothing on k = 3..5.
- Left to Solve: Erdos881 PRs #173921, #29485, #37839 (merged, our k=2 / earlier), issue #197502 (review of the k=17 disproof). Nothing on k = 3..5.
- arXiv 2612.07791 (Guillabert, Camelo, v1 2026-12-04): k = 17 negative; repo max-otc/crx-erdos-881 adds k >= 17 by dilation (commit 654824c, 2026-12-07). Says 3..12 open in v1.
- github.com/LainVs/conjecture-obstructions (checked 2026-12-08 by its author): lists 3 <= k <= 16 open; dilation lemma: counterexample at k gives one at every k' >= 2k+1. Claims nothing at 3..5.
- zenodo.org/records/24659606 (Correia): positive answer only for the binary-digit family, all orders >= 2. Not general.
- erdosproblems.com/881 and its forum: HTTP 403 to automated fetch, unread.
- Conclusion: orders 3, 4, 5 open as far as public sources show; our k >= 6 (unannounced) is the best known. Proceed.

## 2026-12-09 (start)
- Read lower-orders-proof.tex in full. Folder created. Next: referee reports, notes, REPORT.md section 0, prior-art check.
