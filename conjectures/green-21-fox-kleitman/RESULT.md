**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

partial: c(2, 7, -14) = 5 exactly (a new exact value; with my own 54-number DRAT certificate this gives max c >= 5 independently of earlier work); the sharp constant is still only known to lie in [5, 12], and both ends of that bracket are earlier work by others (Lean-checked, Palomar registry, 2026-12-07); I found no triple that needs 6 colours

# Green's Problem 21, sharp constant: `Green21.green_21.variants.fox_kleitman_sharp`

Updated 2026-12-09. Working log: `NOTES.md` (same folder). Scripts are in this folder. Large CNFs and solver
output are in `~/code/conjectures-scratch/green-21-fox-kleitman/runs/`. Solvers built from source are in
`.../tools/` (kissat, CaDiCaL, drat-trim and lrat-check).

## 1. Exact statement

From `FormalConjectures/GreensOpenProblems/21.lean` (formal-conjectures HEAD 201c9bd, 2026-12-09):

- `RadoCondition a`: some nonempty subset of the coefficients `a : Fin k → ℤ` sums to 0.
- `minColours a = sInf {r | ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → ∑ i, a i * x i = 0 →
  ¬ (all x i have the same colour)}`. The x_i must be positive. They need not be distinct.
- `fox_kleitman_sharp.answer : ℕ := sorry` and the theorem is
  `IsGreatest {c | ∃ a : Fin 3 → ℤ, ¬ RadoCondition a ∧ minColours a = c} answer`.
  "Determine" therefore means: give the exact maximum and prove it.

Notation: c(a1, a2, a3) = `minColours ![a1, a2, a3]`. A triple whose coefficients all have the same sign has no
positive solution, so c = 1. Every other non-Rado triple is, after a permutation and an overall sign change, the
equation a x + b y = c z with a, b, c > 0 and c not in {a, b, a + b}. I write (a, b, c) for that equation.

## 2. Prior art, checked at the primary source (2026-12-09)

| Claim | Status | Source |
|---|---|---|
| c <= 24 for every non-Rado triple | cited | Fox–Kleitman, JCTA 113 (2006) 84–100, Thm 2 (read in full, Fox's own copy) |
| Fox–Kleitman lower-bound example | cited | only x + 2y = 5z being 3-regular (Guy), so max c >= 4. No sharpness claim |
| **c <= 12 for every non-Rado triple** | cited, Lean-checked by others | Palomar PALOMAR-2026-12-07-000044 (repo truth-mines/rado-three-variable-bound @ b5de80c), `minColours_le_twelve`; earlier PALOMAR-2026-12-04-000031 |
| **5 <= c(1, 14, -2) <= 6** | cited, Lean-checked by others | same entry, `minColours_one_fourteen_neg_two_ge_five`, `_le_six` |
| c(3, 6, -11) = 5 | cited, not in Lean | tomato414941/truth-mines `experiments/rado-three-variable-lower`: 4-colour Rado number 2662 (cube-and-conquer with LRAT); 5-colouring in Lean |
| c <= 4 when all \|a_i\| <= 8 | cited, Lean-checked by others | same Palomar entry |
| c <= 11 unless the triple has height > 10^126 and several more conditions | cited, Lean-checked by others | same Palomar entry |
| Independent 12-colour proof; 9 colours for pairwise coprime triples | cited, not checked by me | preprint arXiv 2612.00228 (listed upstream) |

So before this run the answer was known to lie in **[5, 12]**. I did not rebuild those Lean proofs; the registry
records them as machine-checked against the same `RadoCondition` and `minColours` definitions (I read the
statement file `Challenge.lean`, which states this). formal-conjectures PR #9252 (merged 2026-12-05) links the
12-colour proof to the weaker `fox_kleitman` variant.

The scout's claims: "the bound 24 was formalised on 2026-12-04" is true but understated (that entry proves 12).
"Nobody has an open pull request on the sharp constant": confirmed. I searched formal-conjectures PRs for
fox_kleitman, minColours, Green 21 and Rado, and lefttosolve2/open-math-agents for fox_kleitman_sharp; nothing was open.
The upstream table (truth-mines, last change to that folder 2026-12-06) has 26 equations with a, b, c <= 20 for
which it is open whether the equation is 4-regular, that is, whether c >= 5. (2, 7, 14) is one of them. I found no
later source that decides it. So "new" here means new as far as that table and my searches show.

## 3. What I proved

### 3.1 Colour-focusing transfer (proved here, from van der Waerden's theorem and König's lemma)

**Definition.** Fix a, b, c > 0. An *augmented solution* is (x, y, z) in N^3 with x, y >= 0, z > 0 and
a x + b y = c z. Its *edge* is the set of its positive coordinates (size 1, 2 or 3).

**Lemma T.** Let V be a finite set of positive integers such that every r-colouring of V has a monochromatic edge
inside V. Then every r-colouring of the positive integers has a monochromatic positive solution, so c(a, b, -c) >= r + 1.

*Proof.* Let S be the family of all edges. If e is an edge, so is k·e for every k >= 1 (scale the solution), so S
is closed under dilation. Let R = max V. Then every p-colouring of [1, R], for any p <= r, has a monochromatic edge
inside [1, R], namely one inside V.

*Step 1 (Golowich, arXiv:1404.3384, Lemma 2.2).* For every p <= r, every M >= 1 and every p-colouring w of N+,
there are an edge B and a d > 0 such that the set {b + λd : b ∈ B, |λ| <= M} consists of positive integers, all of one colour.
Let Λ = lcm(1, …, R) and K = MΛ. Colour N+ by w'(n) = (w(n), w(2n), …, w(Rn)). This uses at most p^R colours.
By van der Waerden's theorem there are a > 0 and d > 0 with a - Kd > 0 and w' constant on P = {a + λd : |λ| <= K}.
So w(i·t) = w(i·a) for all t ∈ P and i <= R. The p-colouring i -> w(ia) of [1, R] has a monochromatic edge B0 ⊆ [1, R].
Put B = a·B0, which is an edge, and d' = d·lcm(B0). For b0 ∈ B0 and |λ| <= M,
a b0 + λd' = b0 (a + λ' d) with λ' = λ·lcm(B0)/b0, an integer with |λ'| <= MΛ = K. So a + λ'd ∈ P and
w(a b0 + λd') = w(b0 a), which is the same for all b0 ∈ B0. Every such number is positive.

*Step 2 (Golowich, Cor. 2.3).* For every p <= r, M >= 1 and q >= 1, every p-colouring of N+ has an edge B and a d > 0
such that {b + λd : b ∈ B, |λ| <= M} ∪ {qd} is positive and monochromatic. Proof by induction on p. For p = 1 this is
Step 1. For the step, the statement for p - 1 colours has a finite form by König's lemma: there is T such that every
(p-1)-colouring of [1, T] contains such a configuration inside [1, T]. (Otherwise the bad colourings of [1, T],
for all T, form an infinite, finitely branching tree. An infinite branch is a bad colouring of N+, because each
configuration is a finite set.) Given a p-colouring w, Step 1 with M' = TM gives B and d' with
{b + λd' : |λ| <= TM} all red. If u·q·d' is red for some u <= T, then d = u·d' works. Otherwise
j -> w(j q d') is a (p-1)-colouring of [1, T]. It contains B1 and d1 with {b + λd1} ∪ {q d1} ⊆ [1, T]
monochromatic. Then B = q d' B1 (an edge) and d = q d' d1 work, because q d'·(b + λd1) = q d' b + λd and q·d = q d'·(q d1).

*Step 3.* Apply Step 2 with p = r, q = c and M = max(a, b). Let B come from an augmented solution (x0, y0, z0).
If x0, y0 > 0, then B itself is a monochromatic positive solution. If x0 = 0, then (c d, y0, z0 + a d) is a positive solution:
a·cd + b y0 = c·ad + c z0. It is monochromatic, since y0 = y0 + 0·d, z0 + a·d is in the progression and cd = qd.
If y0 = 0, use (x0, c d, z0 + b d) in the same way. ∎

(The same transfer underlies the upstream Lean proof for (1, 14, 2). Golowich's paper has the argument. I re-wrote
it because Golowich's Lemma 2.2 text uses an undefined constant C, and because his proof leaves the positivity of
b + λd implicit.)

### 3.2 c(2, 7, -14) >= 5 (proved here, with a computer-checked finite step)

Equation 2x + 7y = 14z. V = the 54 numbers
2 4 5 6 7 8 9 10 12 14 15 16 18 20 21 24 25 27 28 30 32 35 36 42 45 48 49 50 54 56 63 64 70 72 84 90 96 98
105 108 112 126 140 144 147 168 175 192 196 210 224 252 280 294 (all 7-smooth).

Every 4-colouring of V has a monochromatic augmented edge. This is checked by computer:
`certs/2-7-14-r4.cnf` (216 variables, 1802 clauses; sha256 931c6a36…590a) is UNSAT.

- `cert.py audit certs/2-7-14-r4.cnf` re-derives V from the file header. It checks that each clause is either
  "V[i] gets some colour" or "colour k does not hold on every coordinate of an edge". For each clause it
  recomputes the solution (x, y, z), x, y >= 0, z > 0, 2x + 7y = 14z.
- The proof was checked two ways. CaDiCaL proof `certs/2-7-14-r4.drat`, then `drat-trim`: `s VERIFIED`.
  Separately, a kissat proof, then `drat-trim -L` to LRAT, then `lrat-check`: `c VERIFIED`.

By Lemma T, every 4-colouring of N+ has a monochromatic positive solution, so c(2, 7, -14) >= 5.
Lemma T is essential here. Using genuine positive solutions only (`aug.py 2 7 14 4 <spec> --plain --solve`),
4-colourings without monochromatic solutions exist on {1..4000}, on the 7-smooth numbers <= 3·10^5 and on the
13-smooth numbers <= 3·10^4. So the plain 4-colour Rado number of 2x + 7y = 14z exceeds 4000.
(No symmetry breaking is used, so the CNF is exactly "V is 4-colourable without monochromatic edges".)
The upstream table lists (2, 7, 14) as undecided ("4-regular?"). It is 4-regular.

### 3.3 c(2, 7, -14) <= 5 (proved here; the 26 signed subset sums, 13 up to sign, are checked by hand and by script)

**Lemma P.** Let p be a prime and a1, a2, a3 nonzero integers. Suppose that for every nonempty I ⊆ {1, 2, 3} and
every choice of signs ε_i ∈ {±1}, Σ_{i∈I} ε_i a_i ≢ 0 (mod p). Write n = p^{v} u with p ∤ u, and colour n by the
pair {u mod p, -u mod p}. This is a (p-1)/2-colouring of N+ with no monochromatic solution of Σ a_i x_i = 0.

*Proof.* Suppose x1, x2, x3 > 0 all have colour {±k}, with Σ a_i x_i = 0. Write x_i = p^{v_i} u_i with
u_i ≡ ε_i k (mod p). Let m = min v_i and I = {i : v_i = m}, which is nonempty. Divide the equation by p^m and
reduce mod p: Σ_{i∈I} a_i ε_i k ≡ 0. Since k is invertible mod p, Σ_{i∈I} ε_i a_i ≡ 0, which contradicts the hypothesis. ∎

For (2, 7, -14) and p = 11, the signed subset sums are 2, 7, 14 (14 ≡ 3); 2 ± 7 = 9, -5; 2 ± 14 = 16, -12; 7 ± 14 = 21, -7;
and ±2 ± 7 ± 14, up to overall sign: 23, -5, 9, -19. Mod 11 these are 2, 7, 3, 9, 6, 5, 10, 10, 4, 1, 6, 9, 3, all
nonzero. So the 5-colouring "unit part mod 11, up to sign" works. A brute-force check found no monochromatic solution
among the 1,142,000 solutions with x, y <= 4000 (command in section 4).

Together with 3.2: **c(2, 7, -14) = 5**. In Lean terms, `minColours ![2, 7, -14] = 5`. The upper bound matters
for this: `minColours` is an `sInf` over ℕ, and `sInf ∅ = 0`, so a lower bound alone says nothing. The triple
fails `RadoCondition`: its subset sums are 2, 7, -14, 9, -12, -7 and -5. As far as I found, this is the second triple known to need exactly 5 colours, after (3, 6, 11).
The upstream (3, 6, 11) result rests on a 2662-element cube-and-conquer refutation.
The certificate here has 54 numbers and checks in under a second.

### 3.4 A negative result for x + 14y = 2z (finite check, exact reduction proved here)

No 5-colouring of N+ avoiding x + 14y = 2z has the form colour(n) = f(odd part of n) + e·v_2(n) mod 5, for any
f : odd numbers -> Z/5 and any e ∈ Z/5.

*Reduction.* If e = 0, the positive solution (2t, t, 8t) (2t + 14t = 16t) has three coordinates with the same odd
part, so it is monochromatic. If e ≠ 0, e is a unit mod 5, and multiplying all colours by e^{-1} reduces to e = 1.
For e = 1, every positive solution is (2s, t, s + 7t). Write s = 2^σ s', t = 2^τ t' with s', t' odd. The colours are
f(s') + σ + 1, f(t') + τ and the colour of s + 7t. There are three cases.
- τ = σ + d, d >= 1: s + 7t = 2^σ w with w = s' + 7·2^d t' odd. Monochromatic means f(w) = f(s') + 1 = f(t') + d.
- σ = τ + d, d >= 1: s + 7t = 2^τ w with w = 2^d s' + 7t' odd. Monochromatic means f(w) = f(t') = f(s') + d + 1.
- σ = τ: s' + 7t' = 2^ν w, w odd, ν >= 1. Monochromatic means f(t') = f(s') + 1 = f(w) + ν.

Conversely, each such (s', t', d or ν) comes from an actual solution (take σ = 0 or τ = 0). So f works if and only if
no triple (s', t', w) of odd numbers meets one of these patterns. `odd5.py` writes one clause for each pattern and
each colour, over all odd s', t', w <= M. The odd5.py encoding agreed with brute force
at M = 300: its colouring had 0 monochromatic solutions among 59,285 checked. With all odd parts <= 1000 the clauses
are UNSAT (`odd5.py 1000`, 780,325 clauses, 13 s). So this family is dead. The family looked promising: the window
M = 200 is still satisfiable.

## 4. Computations (all rerunnable)

Run from this folder. `PY="uv run --no-project --with python-sat python"`. `T=~/code/conjectures-scratch/green-21-fox-kleitman/tools`.

| What | Command | Result |
|---|---|---|
| (2,7,14) certificate, write + minimise | `$PY cert.py write 2 7 14 4 smooth:2,3,5,7:500 certs/2-7-14-r4.cnf --core` | 54 vertices, UNSAT |
| audit clauses | `$PY cert.py audit certs/2-7-14-r4.cnf` | audit ok |
| DRAT | `$T/drat-trim/drat-trim certs/2-7-14-r4.cnf certs/2-7-14-r4.drat` | s VERIFIED |
| LRAT path | `$T/kissat/build/kissat -q --no-binary certs/2-7-14-r4.cnf k.drat; $T/drat-trim/drat-trim certs/2-7-14-r4.cnf k.drat -L k.lrat; $T/drat-trim/lrat-check certs/2-7-14-r4.cnf k.lrat` | c VERIFIED |
| 11-adic 5-colouring, brute force | `python3 check11.py 4000` | 0 monochromatic of 1,142,000 |
| odd5 family | `$PY odd5.py 300` / `$PY odd5.py 1000` | SAT / UNSAT |
| odd5 encoding vs brute force | `$PY odd5_check.py 300 3000` | 0 monochromatic of 59,285 |
| 4-colour scan, max <= 30 | `$PY scan.py 4 "<list>" --supports "smooth:P:300\|smooth:P:2000" --budget 30000 --jobs 6` → `runs/scan4-N30.txt` | see 5.1 |
| 4-colour scan, 30 < max <= 60 | `$PY scan.py 4 @runs/eqs-N31-60.txt --supports "smooth:P:300\|smooth:P:2000" --budget 30000 --jobs 7` → `runs/scan4-N31-60.txt` | see 5.1 |
| x+14y=2z, 5 colours, finite supports | `$PY aug.py 1 14 2 5 <spec> --solve`; for kissat, write the CNF with `--cnf out.cnf` (specs in 5.2) | SAT on every support tried (5.2) |

Solvers: kissat and CaDiCaL (git HEAD, 2026-12-09), drat-trim/lrat-check (git HEAD), and PySAT's cadical195 for the scans.

## 5. What failed, and why (so nobody repeats it)

### 5.1 Looking for a triple that needs 6 colours

A triple needing 6 colours must first be 4-regular, so I screened for 4-regularity. For each equation the screen
used the augmented 4-colouring problem on the S-smooth numbers <= 300, then <= 2000, where S is the set of primes
dividing the coefficients or 2, 3, 5, 7, with a conflict budget of 3·10^4. SAT on a finite support proves nothing.
It only says the equation is not easily 4-regular.

- All 10,831 primitive non-Rado (a <= b, max <= 30): UNSAT only for (1, 14, 2) and (2, 7, 14); 11 UNKNOWN
  ((1,19,2) (4,7,5) (1,10,8) (2,11,10) (3,6,11) (7,22,11) (3,11,12) (4,11,12) (3,8,14) (4,20,15) (11,26,22)); the
  rest SAT. (3, 6, 11) is 4-regular but needs {1..2662}, beyond this screen.
- All 77,448 with 30 < max <= 60: none UNSAT. 77,440 SAT and 8 UNKNOWN: (3,33,22) (11,15,33) (17,22,34) (14,19,38)
  (3,26,39) (2,23,46) (15,33,55) (22,30,55). A rerun of these 8, plus (7,22,11), (4,20,15) and (11,26,22), used
  a 3·10^6 budget and supports up to 20000-smooth and {1..3000} (`runs/scan4-unknown-rerun.txt`). Ten were SAT on
  every support. (4, 20, 15) was SAT on the smooth supports and UNKNOWN on {1..3000}. It does not need 5 colours:
  the upstream file `certificates.jsonl` gives it a 4-colouring by 2-adic classes. Every max <= 30 UNKNOWN except
  (3, 6, 11) also has an upstream 4-colour certificate: (1,19,2), (4,7,5), (1,10,8), (2,11,10), (3,11,12),
  (4,11,12) and (3,8,14). I did not re-verify those certificates.
- 3,102 equations in the families q x + p y = pq z, x + pq y = p z, x + pq y = q z (q ∈ {2,3,4,5,8,9}, p < 300,
  max > 60): all SAT. Whatever makes {2, 7} special does not repeat for other pairs in these families.
- Every equation whose three coefficients are {p, q}-smooth and <= 500, with max > 60, for {p, q} = {2,7}
  (1,290 equations), {2,3} (3,747), {2,5} (1,639), {3,7} (536), {2,11} (832) and {2,13} (734): all SAT
  (`runs/scan4-smooth-*.txt`).
- Pair-graph screen (`pairs.py 4 60 6`). The 2-element edges come from x = 0, y = 0, x = y, x = z and y = z. They
  form a Cayley graph on the exponent lattice, which forces colours by itself. For every equation up to coefficient
  60 whose pair ratios involve at most 4 primes, the pair graph on the exponent box [0, 6)^d is 4-colourable.
  So no 6-colour lower bound comes from pairs alone on such boxes. This does not show the full pair graph is
  4-colourable.

The 4-regular equations are rare: 2 easy ones among about 88,000. A 5-regular equation would need a much larger
certificate, so blind search is a poor bet.

### 5.2 Deciding c(1, 14, -2) ∈ {5, 6} (the upstream open case)

- 5-colour augmented SAT is satisfiable (models re-checked against every edge) on: 7-smooth <= 4·10^5
  (1011 numbers), 13-smooth <= 2·10^5 (2378), {1..3000} (kissat: SAT), 2^i·(odd <= 255), i <= 10 (1408).
  Those finite colourings are easy to find, so if c = 6 the proof needs a very large support. The 11-smooth
  numbers <= 10^6 (2432) gave no answer: kissat was killed after 78 min.
- No explicit 5-colouring of N+ found. Families shown UNSAT on the finite data (most use sampled solutions,
  so "no colouring of this form" rather than a proof, except where marked exact):
  - p-adic classes (v_p mod m, unit mod p^k) (`padic.py`, exact; the class-triple list is complete). The systems
    tried were p ∈ {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 61, 71} with k = 1, m <= 6 and
    p·m <= 400, and p <= 7 with k = 2 (`scan5.py`). Every one is UNSAT;
  - typed classes at 2 and 7 together, with valuations mod m, units mod small powers and log-scale classes (`typesat.py`);
  - periodic colourings of the 7-smooth exponent lattice Z^4 modulo (m2, m3, m5, m7) for 3^4, 4^4, 4·2·2·4,
    6·2·2·2, 6·3·3·3, 6·6·2·6 (`torus.py`); 5^4 timed out;
  - colour = f(T-free part) + Σ e_p v_p mod 5 for T = {2,3}, {2,7}, {2,3,7}, {2,5,7}, {3,5,7}, {2,3,5,7} (`twist.py`);
    T = {2}: exact UNSAT (3.4);
  - Archimedean colourings by floor(log_P n) mod r for P ∈ [2, 10] (`arch.py`, exact interval cells): UNSAT.
- My reading of why these fail (unproved, a heuristic): a 5-colouring must use the 2-adic and the 7-adic structure together, and none of
  the "one prime does all the work" designs of Fox–Kleitman type can.

### 5.3 Upper bound

I made no attempt to improve 12. The upstream README (cited; I did not read the Lean files for this part) says
what is left. A counterexample to 11 colours must have height > 10^126 and every pair gcd > 10^24. It must also
give a coprime sum x + y = K with rad(xyK)^17 < K^5, an abc triple of quality > 17/5. Going
below 12 unconditionally would need new number theory, not a colouring search.

## 6. Smallest open gap

max c ∈ {5, 6, …, 12}. The smallest concrete open questions:
1. Is c(1, 14, -2) equal to 5 or 6? (6 would give max >= 6.)
2. Is there any 5-regular non-Rado triple? Among about 88,000 primitive triples with coefficients <= 60, only
   (1, 14, 2), (2, 7, 14) and (3, 6, 11) are known to be 4-regular. The last two need exactly 5 colours.
3. Is 11 an upper bound? Upstream reduces this to triples of height > 10^126 with extreme abc behaviour.

## 7. Confidence

- Lemma T (transfer): 97%. The argument is standard (Graham–Rothschild–Spencer style) and I wrote out every step.
  The upstream Lean proof for (1, 14, 2) formalises the same transfer.
- c(2, 7, -14) >= 5: 97%. It rests on Lemma T, on the encoding audit, and on two independent proof checkers.
- c(2, 7, -14) <= 5: 99%. Hand proof plus brute force.
- 3.4 (the twisted family is dead): 90%. The reduction is hand-derived and was cross-checked against brute force on a window.
- Scan statements: these are computational observations, not theorems. SAT and UNKNOWN on finite supports decide nothing.
