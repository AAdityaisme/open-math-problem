# a013927-n24 — working log (oldest first)

## 2026-12-10 20:10 — start
- Read conjectures/deep-brief.md. Downloaded arXiv:2612.11309 source fresh (v1, 7 Dec 2026; identical to scout copy).
- Scratch: /Users/aadi/code/conjectures-scratch/a013927-n24/
- Paper facts (read from main.tex): cards named by destination; start [n,n],...,[1,1], goal [1,1],...,[n,n].
  Psi potential; defect = 3 + dPsi; 3a = 2n(n-1) + total defect; each pile opened >=1 and closed >=1, each event costs >=1/2.
  Cor. (tight): n != 1 mod 3 => optimal iff every pile opened exactly once, closed exactly once, every other move perfect.
  n=24: 3*376 = 1128 = 2*24*23 + 24, so zero slack.

## 2026-12-10 ~20:20 — reformulation, validation, first measurements
- Still open (checked 2026-12-10): arXiv API search (A013927 / sorting pairs in bins / piles of two cards) -> only 2612.11309v1;
  OEIS A013927 data still 0,2,5,10,15,23,31,40 (last edit 2023-05-12, a(7),a(8) Dobbelaere 2020); Strehler's page lists n<=23, 25, 27 only;
  LTS (lefttosolve2/open-math-agents) and formal-conjectures: no hits for A013927 / 2612.11309 / "sorting pairs in bins"; web search: nothing new.
- Strehler's page (whz.de) solutions parsed into scratch strehler_solutions.json (wave lists; W(a<-b), R(a->b); move counts all match).
- REFORMULATION (derived from the paper's Lemma 2 (move balance) + Corollary 5, n=24 = 0 mod 3, zero slack): a 376-move solution exists iff
  the goal is reachable from the start using only "tight" moves:
  standard move at boundary i|i+1: ([l,h],[l',h']) -> ([l',l],[h',h]) with l'<=l, h'<=h, l'<h, and
  an equality l=h (open i) only when pile i is still the start pair, l'=h' (open i+1) likewise,
  l=l' (close i) only if it makes {i,i}, h'=h (close i+1) only if it makes {i+1,i+1}; closed piles never touched again.
  (lambda=1/2 iff the companion equals x or y iff it is an event; so defect = #events/2 + #(lambda=1); zero slack forces no lambda=1.)
  Any tight path start->goal automatically has exactly n(2n-1)/3 moves (count is a function of the state).
- Validation: my tight-move rules replay every Strehler solution with n != 1 mod 3 (n=2,3,5,8,9,11,12,14,15,17,18,20,21,23,27) as all-tight;
  exhaustive BFS: n=6 has NO tight path (a(6)=23 > 22, matches paper); n=2,3,5,8 found at 2,5,15,40.
- Exhaustive tight-state counts (reachable / live): n=5: 387/308; n=8: 1,930,233/270,160. Growth ~20x per n -> exhaustive n=24 hopeless.
- Pair monotonicity (derived): in a tight move every pair of distinct-label cards goes +->0, 0->-, or +->- (larger-left -> same pile -> larger-right), never back.
- Cards do overshoot (n=8 live edges moving x right with x<=pile: 47,515). Displacement count n=24: needed 576 card-steps, moves give 752.
- sigma (v->n+1-v, no pile reversal): no live sigma-fixed state at n=8; for n=24 a time-symmetric solution would need sigma-fixed X at move 188
  (376 even, so no "middle move" version). Strehler's own solutions are time-symmetric only for n=2,3,17.

## 2026-12-10 ~20:40 — search engineering, round 1
- Scratch code: /Users/aadi/code/conjectures-scratch/a013927-n24/search/ (core.py, bfs.py, live.py, dfs.c, wdfs.c, peel.py, peel2.py, sweep.sh).
- dfs.c (move-level DFS, random order, dead-state hash table): n<=12 instant, n=14 found by 1 of 4 seeds in 30s. Too weak.
- wdfs.c (wave-level DFS, longest wave first, dead table; complete since length-1 waves are moves):
  n=8..14 <1s, n=15 ~5s, n=17 ~13s (all 4 seeds); n=18, 20 not found in 60s.
- Dead subtrees are deep: n=8 dead-subtree heights up to 29 (of 40 moves); live fraction per layer falls to ~10% mid-run.
- Sound pruning "frozen pile": pile {l,h} can change only if its left region (up to the nearest closed pile) holds a card >= h and another >= l,
  or its right region holds a card <= l and another <= h. n=8: catches 327,139 of 1,660,073 dead states, 0 false kills on live states.
  In wdfs (mode bit 2) it saves only ~10-15% nodes.
- Strehler's solutions start with a "peel": fetch both copies of card k=1,2,... to pile k with W(k<-b) (nearest copy first), which leaves
  a regular staircase [m,m+2]; then a mirrored R-peel of top cards. peel2.py reproduces his n=23 16-wave prefix exactly
  (K=6 half, K'=3 half). From that prefix wdfs completes n=23 in 0.1s; from only the 9- or 11-wave left peel it fails in 100-240s.
- Machine is shared (load ~16-20 on 8 cores); my runs get ~30-100% of a core each.

## 2026-12-10 ~21:00 — peel sweep (DFS) negative; SAT encoding built and validated
- DFS sweep over all 108 two-sided peel variants for n=24 (15 s each, wdfs mode 2): none found a solution.
- Calibration: wdfs from Strehler's n=20 11-wave prefix finds n=20 in 30 s; n=21 from its 11-wave prefix not in 100 s.
- Waves: any legal sweep is automatically "proper" (one card travels the whole wave); all of Strehler's waves are proper.
- Critical path (parallel steps; moves at non-adjacent boundaries commute) of Strehler's solutions: n=18:61, 20:70, 21:68, 23:78, 27:127.
  Suffix after his peel prefix: 32-40 steps.
- SAT encoding (scratch sat/enc.py, enc2.py): forall-step plan, Foata normal form (a move at step t>0 needs a move at a neighbouring
  boundary at t-1), order-encoded piles, standard-move preconditions, homogeneous piles must be start or goal pair, start pair cannot
  re-form, goal pair persists (= each pile opened once, closed once; valid for even n only: for odd n the middle pile breaks it).
  kissat 4.0.4 built from source in scratch tools/.
  Validation: n=6 T=30 UNSAT; n=8 T=22,23 SAT (decoded 40 moves, replayed to goal); n=12 T=40 SAT 34 s (92 moves ok); n=14 T=42 SAT 444 s (126 ok).
  n=20 core after 11-wave peel, T=50: SAT in 58 s, full 260-move solution replayed ok.
- Running: kissat on n=24 cores after peel variants (5T,2T), (6F,2F), (7F,1T), (6T,2T), T=60, 40 min each.

## 2026-12-10 21:10 — no time-symmetric solution for even n (empirical)
- A time-symmetric solution of even length N has a sigma-fixed state at N/2 (every pile {v, n+1-v}). enc3.py = half problem start -> sigma-fixed.
  kissat: n=8 T=20 UNSAT, n=12 T=60 UNSAT (5 s; T >= 46 half-moves, so exhaustive), n=14 T=70 UNSAT (16 s; T >= 63, exhaustive),
  n=18 T=80 UNSAT (33 s; not exhaustive, half = 105 moves). So the symmetric route looks closed for even n; not pursued for n=24.
- Standalone checker written: conjectures/a013927-n24/check.py (39 lines, OEIS labelling, "i a b" per line); tested on Strehler's n=23
  (converted by scratch search/export.py): 345 moves, reversed True.

## 2026-12-10 21:45 — SAT on n=24 peel cores (first results)
- kissat on the core left by a two-sided peel (peel2.py variant K,half,K',half'), T=60 parallel steps:
  (6,F,2,F) UNSAT 158 s; (7,F,1,T) UNSAT 136 s; (5,T,2,T) and (6,T,2,T) no answer in ~30 min (killed by harness limit; relaunched detached, 3 h).
  Caveat: UNSAT is "no completion within 60 parallel steps"; Strehler's post-peel suffixes need 32-40, so T=60 is generous but not a proof.
- Left peel only K=2 (T=78) and K=3 (T=75): no answer in 27 min (killed); K=3 relaunched detached (3 h).
- hybrid.py (wave DFS from K=4 left peel, SAT on remainders <= 140 moves, T=50, 120 s): first calls UNKNOWN (too short a timeout).
- Lesson: harness kills run_in_background jobs at 30 min; long jobs now go through setsid nohup.
- Clean restatement (derived): l'<=l and h'<=h  <=>  the largest of the 4 cards at boundary i|i+1 is in pile i and the smallest in pile i+1.
  So a tight move = "swap the block max (left) with the block min (right)", allowed iff max is left and min is right and max > min,
  subject only to the event rules (homogeneous piles are start or goal pairs; start pair never re-forms; goal pair never leaves).

## 2026-12-10 21:56 — WITNESS FOUND: a(24) = 376
- kissat 4.0.4 on the n=24 core after the two-sided peel (K=6 half, K'=2 half), T=60: SATISFIABLE in 1238 s.
  Prefix (14 waves, 247 moves; corrected from "15"): W1-24,W1-24,W2-23,W2-24,W3-22,W3-24,W4-21,W4-23,W5-20,W5-24,W6-19,R12-24,R11-24,R13-23
  Core: 129 moves found by SAT. Total 376 moves.
- Internal replay (tight rules): 376 moves, goal reached.
- Exported to OEIS labelling (start {1,1}..{24,24}): a013927-n24-moves.txt ("i a b" = swap card a of pile i with card b of pile i+1).
- Standalone checker check.py: final {24,24} ... {1,1}, moves 376, reversed True.
- With Winkler's lower bound (Strehler Theorem 3) a(24) >= 376, so a(24) = 376.

## 2026-12-10 22:09 — deliverables written; n=26 bonus running
- Second independent replay (Counter multisets): 376 moves, all piles reversed. Openness re-checked 21:57 PST (arXiv v1 only, OEIS unchanged,
  Strehler page n<=23,25,27, LTS/formal-conjectures no hits).
- RESULT.md, a013927-n24-moves.txt, check.py, checker-output-n24.txt, witness-boundaries.txt, witness-waves.txt, repro/ (reproduce.sh;
  repro/enc2.py regenerates a CNF identical (minus header) to the one solved).
- Paper numbering is global: Def 1, Lemma 2 (move balance), Thm 3 (lower bound), Remark 4, Cor 5 (tight structure). Fixed references.
- Why SAT worked where DFS failed: the wave DFS (and presumably Strehler's wave DFS) cannot prove dead cores fast; kissat refutes bad
  peel cores in ~2.5 min and found the (6T,2T) core in ~20 min. Of 4 n=24 cores tried: 2 UNSAT, 1 SAT, 1 unknown at 30 min.
- n=26 (bound 442), same pipeline, T=65: (7F,2T) UNSAT 147 s; (6T,2T), (7T,2T), (6T,3T), (6F,3T) running (3 h limit each).

## 2026-12-10 22:17 — BONUS: a(26) = 442
- n=26 core after peel (7,T,2,T), T=65: kissat SATISFIABLE 1185 s. Prefix 16 waves / 302 moves + 140-move core = 442.
- check.py: {26,26}..{1,1}, 442 moves, reversed True; Counter replay agrees. Other n=26 cores: (7F,2T) UNSAT 147 s, (6F,3T) UNSAT 794 s;
  (6T,2T), (6T,3T), (7T,1T) killed unfinished after the witness.
- Both solvable cores came from "half/half" peels: left K=6 (n=24) or K=7 (n=26) with only one copy of the last card fetched, then right K'=2 with one copy of the second card fetched. Tried cores: n=24 2 UNSAT of 4; n=26 2 UNSAT of 6 (3 unfinished).
