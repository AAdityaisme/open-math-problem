# green-21-fox-kleitman: working log (newest first)

Problem: `Green21.green_21.variants.fox_kleitman_sharp` (formal-conjectures,
FormalConjectures/GreensOpenProblems/21.lean). Determine max c(a1,a2,a3) over integer triples with
no nonempty subset summing to 0, where c = least number of colours of the positive integers with no
monochromatic solution to a1x1+a2x2+a3x3=0 (x_i positive, NOT required distinct). Fox–Kleitman: c <= 24.

## 2026-12-09

- Prior art (done, ~25 min). The problem is NOT settled, but the bracket is already far tighter than 24:
  - **Palomar PALOMAR-2026-12-07-000044** (author tomato414941, repo truth-mines/rado-three-variable-bound @ b5de80c,
    Lean 4.35, standard axioms): (1) `minColours a <= 12` for every non-Rado triple; (2) `5 <= minColours ![1,14,-2] <= 6`
    (4-colour LRAT refutation on an augmented 145-vertex 7-smooth support, lifted to positive solutions with Golowich's
    colour-focusing, arXiv:1404.3384 Cor 2.3); (3) `minColours a <= 4` whenever all |a_i| <= 8; (4) `minColours a <= 11`
    under several conditions (height <= 10^126, small pair gcd, ...), and unconditionally under an explicit abc inequality.
    So the sharp constant is in **[5, 12]**, Lean-checked. https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000044&version=1
  - PALOMAR-2026-12-04-000031 = the earlier 12-colour proof linked by formal-conjectures PR #9252 (merged 2026-12-05).
    The scout's "bound 24 formalised 2026-12-04" is true but understated: that entry proves <= 12.
  - Upstream repo tomato414941/truth-mines, experiments/rado-three-variable-lower: c(3,6,-11) = 5 exactly
    (4-colour Rado number 2662 by cube-and-conquer with LRAT, not in Lean; 5-colouring in Lean). c(1,14,-2) in {5,6}, open.
    Of 3,181 non-regular primitive ax+by=cz with a<=b<=20, c<=20: 3,153 have 4-colour certificates, 2 are 4-regular,
    26 undecided. Hexagon preprint 2612.00228 (Sai Smaran S B, 2026-12-02): independent 12-colour proof, 9 colours for
    pairwise coprime triples. Chang–De Loera–Wesley arXiv:2210.03262: none with 1<=a,b,c<=5 is 4-regular.
  - No open PR on `fox_kleitman_sharp` in formal-conjectures (searched fox_kleitman, minColours, Green 21, Rado);
    nothing in lefttosolve2/open-math-agents for fox_kleitman_sharp. Scout's "nobody has an open PR" claim: confirmed.
- Plan: the cheapest real advance is the lower end. (a) Decide 5 vs 6 for x+14y=2z by SAT on positive solutions in
  {1..M} (UNSAT => c = 6 => max >= 6, a new result). (b) If (a) finds long 5-colourings, look for an explicit
  infinite 5-colouring. (c) Screen other triples for 5-regularity.

- Folder created. Read the Lean statement (clone at ~/code/conjectures-scratch/erdos/formal-conjectures,
  HEAD 201c9bd, 2026-12-09):
  - `minColours a = sInf {r | ∃ col : ℕ → Fin r, ∀ x, (∀ i, 0 < x i) → ∑ a i * x i = 0 → ¬ all same colour}`
    (x_i positive, not distinct; colouring is of all of ℕ but only positives matter).
  - `fox_kleitman_sharp.answer : ℕ := sorry`; theorem is `IsGreatest {c | ∃ a, ¬RadoCondition a ∧ minColours a = c} answer`.
    So "determine" = give the exact number.
  - `green_21.variants.fox_kleitman` (c <= 24) is tagged `research solved` with
    `formal_proof using lean4 at palomar-registry.org ... PALOMAR-2026-12-04-000031`. In-repo body is still `sorry`;
    the formal proof is external (Palomar registry). Scout's "formalised 2026-12-04" claim: the tag exists in the
    file; I have not opened the Palomar entry itself yet.
- Fox–Kleitman paper read (Fox's Drive copy, JCTA 113 (2006) 84–100). Their only lower-bound example: x+2y=5z is
  3-regular (Guy), so k(1,3) >= 4, i.e. max c >= 4. They pose "Improve 4 <= k(1,3) <= 36" (Problem 1, sec 6.3; note
  k counts the regularity threshold, so their 36 there and 24 in Thm 2 differ in convention). Colourings: Lemma 4
  (4 colours, three distinct valuations), Lemmas 5/6 (3s+3 colours, p-adic block x unit-residue), Lemma 7 (log colouring),
  then s=7 gives 24.
- Golowich arXiv:1404.3384 Cor 2.3 (colour focusing) read. Transfer used here, for a1x+a2y=a3z, a_i>0: if every
  r-colouring has a monochromatic "augmented" solution (x,y>=0, z>0, positive coords only), then every r-colouring
  has a positive one (q=a3, M=max(a1,a2); x=0 case: (a3 d, y, z+a1 d); y=0 case: (x, a3 d, z+a2 d)).
  So c(a) >= r+1 follows from a finite SAT refutation of the augmented r-colouring problem on any finite V.
- 2026-12-09 ~02:40. **c(2, 7, -14) = 5** (2x + 7y = 14z; upstream lists it among the 26 open "4-regular?" cases).
  Lower: 4-colour augmented CNF on a 54-vertex 7-smooth set is UNSAT; DRAT proof checked by drat-trim
  (certs/2-7-14-r4.cnf, every clause audited by `cert.py audit`). Upper: colour n by the unit part of n
  (n / 11^{v_11(n)}) mod 11, up to sign: 5 colours; hand proof in RESULT.md; brute check x, y <= 4000.
- Searches for an explicit 5-colouring of x + 14y = 2z, all negative: p-adic classes (padic.py) at every prime
  up to ~100 and several moduli; typesat.py with valuation-mod-m x unit classes at 2, 7 and log classes;
  periodic colourings of the 7-smooth exponent lattice Z^4 mod (m2,m3,m5,m7) (torus.py) for 3^4, 4^4, 6x2x2x2,
  6x3x3x3, 6x6x2x6, ... all UNSAT; 5^4 unresolved after ~10 min. Augmented 5-colour SAT stays SAT on 7-smooth
  <= 4*10^5 (1011 vertices), 13-smooth <= 2*10^5 (2378 vertices), {1..3000}.
- 2026-12-09 02:40–02:58 (run stopped by accident at ~02:58; all background jobs killed).
  - Scan (scan.py, r=4, supports smooth:P:300|smooth:P:2000, budget 3e4 conflicts) of all 10,831 primitive
    non-Rado a x + b y = c z with a <= b, max <= 30 (runs/scan4-N30.txt): only (1,14,2) and (2,7,14) give an
    augmented 4-colour UNSAT; 11 UNKNOWN (1,19,2 4,7,5 1,10,8 2,11,10 3,6,11 7,22,11 3,11,12 4,11,12 3,8,14
    4,20,15 11,26,22); all others SAT on those finite supports (not a proof of 4-colourability).
  - 2^k-1 families (2,15,30) (2,31,62) (1,30,2) (1,62,2) (2,63,126) (1,126,2) (4,7,28) (8,7,56) ...: all
    augmented-4-SAT on 31-smooth <= 3000. No new 4-regular candidates there.
  - scan5 (padic class systems, 5 colours) on the 28 upstream-undecided: 20 finished; no 5-colour class system for
    (1,14,2), (2,18,5), (5,20,4); the others have one (mostly 11-adic). 7 unfinished when killed:
    7,11,8 11,13,8 1,14,9 7,8,9 1,7,16 1,11,16 1,19,16.
  - x+14y=2z, 5 colours, more negatives: typesat 2-adic x l-adic (l=3,5,7,11,13,17), v2 mod 5 with u mod 2^k
    (k<=4), v2 mod 5 x binary-mantissa log classes (cells of width log2/k, k<=8, period 5 log 2); twist.py
    colour = f(T-free part) + sum e_p v_p mod 5 for T = {2,3}, {2,7}, {2,3,7}, {2,5,7}, {2,3,5,7}, {3,5,7}: all UNSAT.
    Pure Archimedean (arch.py, rigorous interval cells): UNSAT for every P tried in [2,10].
  - **Live lead**: twist T={2}: colour(n) = f(odd part of n) + v2(n) mod 5 is SAT for f free on odd m <= 200
    (solutions x, y <= 1500). Also T={7} SAT at M=80. Case analysis (in RESULT.md) reduces T={2} to conditions
    A(d), B(d), C(nu) on f: Odd -> Z/5. If f takes values in {0,2} only, A and C are vacuous and the problem is
    a 2-colouring of the odd numbers (odd2.py): with w = 2^d s + 7t, (i) d=4 mod 5: s,t,w not monochromatic;
    (ii) d=1 mod 5: not (s F, t T, w T); (iii) d=2 mod 5: not (s T, t F, w F). Was about to SAT-test odd2.py.
- 2026-12-09 ~03:15 (resumed). odd2.py ({0,2}-valued f): UNSAT already at M=1000. odd5.py (f free, the whole
  family colour = f(odd part) + v2 mod 5, exact clause translation, cross-checked by brute force at M=300):
  SAT at M=300, **UNSAT at M=1000** (and 3000). So no 5-colouring of x+14y=2z has the form f(odd) + v2 mod 5;
  the T={2} lead is dead (twist.py's SAT at M=200 was only a small-window artefact).
- ~03:20. pow2:M:I supports (2^i * odd) for x+14y=2z at 5 colours: SAT up to 1408 vertices (pow2:255:10), easy.
  Certificate for (2,7,14) re-verified independently: kissat proof -> drat-trim (s VERIFIED) -> LRAT ->
  lrat-check (c VERIFIED). sha256 certs/2-7-14-r4.cnf = 931c6a36...590a.
  Transfer lemma (Golowich Lemma 2.2 + Cor 2.3) re-proved in RESULT.md sec 2 (vdW + König only; V finite so no
  separate compactness for the first step).
  Families q x + p y = pq z, x + pq y = p z, x + pq y = q z (q in {2,3,4,5,8,9}, p < 300, max > 60; 3,102
  equations): no augmented-4-UNSAT on 300/3000-smooth supports (all SAT). 4-regularity looks special to {2,7}.
- ~03:45. scan4 for 30 < max <= 60 (77,448 equations, runs/scan4-N31-60.txt) finished: 0 UNSAT, 8 UNKNOWN
  (3,33,22 11,15,33 17,22,34 14,19,38 3,26,39 2,23,46 15,33,55 22,30,55). Rerunning those + (7,22,11) (4,20,15)
  (11,26,22) with budget 3e6 on 2000/20000-smooth and {1..3000} (runs/scan4-unknown-rerun.txt).
  Two-prime coefficient families (all coefficients {p,q}-smooth <= 500, max > 60) for {2,7} {2,3} {2,5} {3,7}
  {2,11} {2,13}: scanning (runs/scan4-smooth-*.txt).
  RESULT.md drafted. pairs.py caveat: it only checks a box [0,6)^d and equations with <= 4 primes.
- ~04:10. Two-prime coefficient families (<= 500, max > 60): all SAT ({2,7} 1290, {2,3} 3747, {2,5} 1639,
  {3,7} 536, {2,11} 832, {2,13} 734). Plain (non-augmented) 4-colour SAT for 2x+7y=14z is SAT on {1..4000},
  7-smooth <= 3e5, 13-smooth <= 3e4, so the transfer lemma is essential for the 54-vertex certificate.
  Saved check11.py (11-adic brute force) and odd5_check.py (odd5 vs brute force). RESULT.md nearly final; waiting
  on the 11-equation rerun.
- ~04:40. Rerun of the 11 hard equations (budget 3e6, up to 20000-smooth and {1..3000}): 10 SAT everywhere;
  (4,20,15) UNKNOWN on {1..3000} but upstream certificates.jsonl gives it a 4-colouring (2-adic). So no new
  4-regular equation besides (2,7,14). Final pass on RESULT.md: Lemma T re-checked step by step; fixed sign-case
  count (26 signed sums, 13 up to sign); noted the Lean sInf-of-empty point; marked the 5.2 heuristic as unproved
  and the 11-colour conditions as cited from the upstream README. RESULT.md final. Stopping here.
