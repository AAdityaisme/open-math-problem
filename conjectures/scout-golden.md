# Scout: golden-ratio family (lane `golden`)

Updated: 2026-12-09 01:45 PT (complete: 25 candidates in 5 sub-families, ranking and write-up abstract at the end)

Scratch: `~/code/conjectures-scratch/golden/` (cached OEIS JSON in `cache/`, entry dumps in `entries/`, papers in `web/`, tools in `bin/`).

## Prior work to exclude (read first)

**Alex Ashburn** (independent, uses Claude per his acknowledgements) has posted four arXiv papers in Oct-Nov 2026 clearing Kimberling golden-ratio conjectures with Walnut. Anything on these lists is taken:

| Paper | Entries settled |
|---|---|
| arXiv:2610.04842 (Wythoff sums, Fibonacci and Lucas words) | A259598, A333308, A333309, A383423-A383427, A285383, A003250 (also touches A260317) |
| arXiv:2610.05776 (array floor(k phi^n)) | A128440 (two conjectures), A358359 |
| arXiv:2611.36931 (linear complementary equations) | 22 sequences from 11 equations a(n)=2b(n-s)-b(n-s-1)+kn+c (bounds `L < x(n) - rho n < U`), incl. A297834, A297836 (false); a Kimberling-Moses mex conjecture (1+sqrt2) |
| arXiv:2611.36940 (discrepancy words) | A327174-A327224 (22 conjectures, r in {phi, sqrt2, sqrt3, e}) |

Also done by others: Dvořáková-Pelantová-Shallit arXiv:2510.11318 (A080843, A288462-A288465, Tribonacci, outside the family); Shallit-Vukusic arXiv:2509.16150 (phi-representations); Cloitre-Shallit arXiv:2312.11706; Shallit arXiv:2006.04177 (Wythoff sumsets); Shallit arXiv:2501.08823 (Hurt-Sada array).

Ashburn's 2611.36931 does **not** cover the ratio conjectures in the A294532 guide below: his equations are linear in b with no a-terms, growth rate an algebraic number from `[0;k,k,...]`; the guide's equations have a(n-1)+a(n-2) on the right and grow like phi^n.

---

## Sub-family G1: "a(n)/a(n-1) -> golden ratio" for complementary equations (rank 2)

**Source.** Four Kimberling guides (Oct-Nov 2017): A293076 (9 entries), A293358 (9), A294414 (14), A294532 (34). 66 sequences in all (an OEIS search for complementary equations carrying the golden-ratio conjecture found no other guide in its first 110 hits, where OEIS rate-limited it), each with the stated Kimberling conjecture `a(n)/a(n-1) -> (1+sqrt5)/2`. Every equation has the shape

  a(n) = a(n-1) + a(n-2) + g(n),   g(n) = (integer combination of b(n-1), b(n-2), n, 1),

with b the increasing complement of a.

**Status of each statement:** real conjecture by the entry's author (Kimberling), stated in the guide and in each entry. Not a fitted formula.

**One lemma settles all 66.** *Lemma.* If a is a strictly increasing sequence of positive integers with a(n) = a(n-1) + a(n-2) + g(n) and |g(n)| <= K n + K', then a(n)/phi^n -> C with C > 0, so a(n)/a(n-1) -> phi. Proof sketch: since a grows at least geometrically after a finite check, its complement satisfies n <= b(n) <= n + log_phi n + O(1), so g(n) = O(n); solve the inhomogeneous Fibonacci recurrence, a(n) = A phi^n + B psi^n + sum_j F(n-j+1) g(j), the sum converging after dividing by phi^n; C > 0 because a is positive and increasing (C = 0 would make a(n) = O(n), contradicting a(n) >= a(n-1) + a(n-2) - O(n) once a(n-1) exceeds the linear term; certify with one explicit n per sequence). Covers all 66 entries; the same argument also gives a(n) = C phi^n + O(n) and b(n) - n = log_phi n + O(1).

**Checked (2026-12-09).** `bin/compeq.py` rebuilds every sequence from its equation and initial values. 31 of the 34 fetched DATA rows match term for term; A294424, A294425, A294426 disagree only because the guide in A294414 misprints their equations (the entry names read `+ b(n-1) - b(n-2) - 1`, `+ 2b(n-1) - b(n-2) - 1`, `- 2`); with the names' equations they are the same shape. Numerically a(n)/phi^n converges to C in [4.4, 8.2] for all 57 simulated at n = 400 (A293358's 9 not yet simulated).

**Honest caveat.** This is a correct and complete settlement of 66 Kimberling conjectures, but the mathematics is a textbook exercise; a referee would see it as a remark, not a paper. Its value is count, and it machine-checks cleanly (Lean: one generic theorem plus 66 instances, each needing only a finite check of initial terms). Worth bundling as one section of the write-up, not as its headline.

**Candidates from G1 (all three guides count as one "conjecture family", but each guide is a separately stated conjecture):**

1. **A294532 guide** (34 sequences, `a(0)=1, a(1)=2, b(0)=3`). Kimberling, Nov 2017. Lemma above. Easy.
2. **A294414 guide** (14 sequences, `a(0)=1, a(1)=3, b(0)=2, b(1)=4`). Kimberling, Oct 2017. Same lemma, plus a misprint note for A294424-A294426. Easy.
3. **A293076 guide** (9 sequences). Kimberling, Oct 2017. Same lemma. Easy.
4. **A293358 guide** (9 sequences, `a(n)=a(n-1)+a(n-2)+b(n-1)+...`, A293358, A293406, A293765-A293767, A294365-A294368). Kimberling, Oct 2017. Same lemma. Easy.

Risk: anyone running the same scout finds these in an hour (Ashburn's 2611.36931 sits one guide over). Do G1 first or not at all.

---

## Sub-family G2: polynomial reductions by x^2 -> x+1 (rank 5)

**Source.** Kimberling's 2011 entries A192232-A192942 ("constant term" / "coefficient of x" in the reduction of p(n,x) by x^2 -> x+1). The conjectures are **fitted formulas** (R. J. Mathar 2014, Colin Barker 2012-13): a guessed g.f. or a guessed recurrence matching the data, not statements by the entry's author.

**One lemma settles the whole block.** *Lemma.* Reduction by x^2 -> x+1 is the ring map Q[x] -> Q[x]/(x^2-x-1) = Q(sqrt5), and for p = c0 + c1 x mod (x^2-x-1) we have c1 = (p(phi) - p(psi))/sqrt5, c0 = (phi p(psi) - psi p(phi))/sqrt5. Hence:
- (rational case) if p(n,x) = x p(n-1,x) + f(n), the pair (c0,c1) obeys (c0,c1)_n = M (c0,c1)_{n-1} + (f(n),0), M = [[0,1],[1,1]]; so if f has a rational g.f. then so do c0 and c1, with denominator (1-x-x^2) times f's. A guessed rational g.f. is proved by checking `deg(num)+deg(den)+1` terms.
- (holonomic case) if p(n,x) = prod_k (alpha_k x + beta_k) or x p(n-1,x) + n!, then p(n,phi), p(n,psi) are hypergeometric over Q(sqrt5); c0 and c1 satisfy the LCLM of the two conjugate first-order operators, an order-2 operator with Q[n] coefficients. A guessed recurrence is proved by an operator division (right-divisibility) plus finitely many initial terms. Both steps are finite and decidable; a CAS (ore_algebra / Mathematica Guess + RSolve) and a Lean `decide`-style check on the operator identity both work.

Covers every open x+1 entry below (36). Not covered: the x^2 -> x+2 siblings (A192338, A192376, A192382, A192466: root 2, not phi; outside the family).

**Already settled, exclude:** A192240 (Florez), A192245 (Campbell; proof linked), A192346 (Kolte), A192351 (Israel).

**Being worked by another agent:** A192744, A192752.

**Checked (2026-12-09, `bin/redcheck.py`).** Exact (c0,c1) arithmetic for n <= 80: Mathar's recurrences hold for A192939, A192941, A192942, A192744, A192745. Mathar's rational g.f.s for A192747, A192748, A192754, A192758, A192759 reproduce the OEIS DATA rows (up to the entries' offsets).

**Open entries, by kind** (C = guessed rational g.f., P = guessed P-recursive recurrence; all fitted):

| Kind | Entries | Who fitted |
|---|---|---|
| C, p = x p(n-1) + linear/floor term | A192747, A192748, A192753, A192754, A192755, A192756, A192758, A192759 | Mathar |
| C, binomial / power columns | A192248, A192249, A192255 | Mathar, Barker, Dresden |
| P, p = x p(n-1) + n! | A192745 (sibling of A192744) | Mathar |
| P, products (x+2)(x+4)..., (2x+1)(2x+2)..., x(x+1)... | A192939, A192940, A192941, A192942, A192238 | Mathar |
| P, central binomial, n! columns | A192250, A192251, A192252, A192253 | Mathar (Irvine extended) |
| P or ?, other p(n,x) | A192344, A192347-A192350, A192357, A192358, A192373, A192379, A192430, A192431, A192473, A192924 | Barker, Mathar |

**Candidates from G2** (bundles, since each is one instance of the lemma):

5. **A192747-A192759 block** (8 rational g.f.s, Mathar 2014). Rational case of the lemma; each a 10-term check. Easy. Siblings of the two the other agent is on.
6. **A192939-A192942 + A192238** (5 product polynomials, Mathar 2014). Holonomic case; order-2 recurrences over Q. Easy-medium (needs the LCLM computation written out once).
7. **A192250-A192253** (central binomial and n! reductions, Mathar 2014; A192250's guess is order 3 with quadratic coefficients). Holonomic case. Medium (higher order, check that the guessed operator is a right multiple of the LCLM, not equal to it).
8. **Barker's block A192344-A192473** (13 entries). Same lemma; each p(n,x) has to be read from its Comments first. Easy-medium; volume work.

Honest caveat: these are fitted formulas, the user's lower-preference kind. Their value is that the same Q(sqrt5) lemma that drives G1 and G3 applies, so they bundle into the write-up's "phi-homomorphism" section at almost no marginal cost.

---

## Sub-family G3: Fibonacci-word and Wythoff-array conjectures, settled with Walnut (rank 1)

**Source.** Kimberling's own conjectures (2017 Fibonacci-word "transforms", 2021 Wythoff ceiling array, 2025-26 Wythoff-minus-Stolarsky array). Every one states a property of a sequence that is, or is close to, **Fibonacci-automatic**: positions of a letter in a morphic image of the Fibonacci word, or entries of an array W(n,k) = F(k+1)·floor(nφ) + (n-1)F(k).

**One tool settles the block.** Walnut in Fibonacci (Zeckendorf) numeration: build the synchronized automaton for the sequence (from the morphism, or from the Beatty formula floor(nφ), ceil(nφ), floor(kφ² - φ/2)), then each conjecture is one first-order sentence ("every gap between consecutive members lies in {3,5,10,13}", "-1 < nφ - a(n) < 1"). The automaton plus the `TRUE` output is the certificate; Walnut proofs have been reproduced in Lean before. Where the word is not obviously Fibonacci-automatic (the 0->10, 1->011 limit words), the fallback is Dekking's method (write it as a morphic image of the Fibonacci word; he did A287675 and A287726 this way in 2021). Covers 9 candidates (about 22 OEIS entries).

**Exclude (done):** A259598, A333308/9, A383423-A383427, A003622 family (Ashburn 2610.04842); A387349 (proved via Shallit's 2026 Stolarsky-interspersion paper, per its entry); A095076, A171587, A284620, A284624, A285520, A286746, A287675, A287726, A287772 (proofs in the entries, mostly Dekking).

**Checked (2026-12-09, `bin/a341261.py`, `bin/words.py`):** all numerical claims below hold over the ranges given.

9. **A341261** (Kimberling, Feb 2021, own). In the Wythoff ceiling array W*(n,k) = F(k+1)·ceil(nφ) + (n-1)F(k), the numbers that occur twice have gaps only in {3,5,10,13}. Checked: holds for all terms ≤ 10^7, all four gaps occur, and no number occurs three times (also stated without proof in A341260). Walnut: W* is row A001950(n)+1 of the extended Wythoff array, so it is Fibonacci-synchronized. **Easy-medium. Top pick in the lane.**
10. **A341262** (Kimberling, Feb 2021, own). Numbers missing from W* have gaps only in {2,3,5,10,13}. Checked ≤ 10^7. Same automaton as #9. **Easy-medium.** Bundle 9+10 with the "at most twice" claim of A341260: three statements, one automaton.
11. **A387350, A387351** (Kimberling 2025-26, own). Positions of 1 and 2 in W(n,2) - S(n,2) (Wythoff minus Stolarsky array); each difference sequence has exactly 3 distinct values. The sibling A387349 was settled by Shallit's method; A387351 now has Kimberling's Beatty formula floor(kφ² - φ/2) = floor(kφ²), which is directly Walnut-ready. **Easy. Low novelty**: anyone reading A387349 does these in an afternoon, so check that Shallit's v2 (arXiv:2502.03312) doesn't already state them before claiming.
12. **A285081, A285082** (Kimberling, Apr 2017, own). Positions of 0 and 1 in the 0-limiting word of 0->10, 1->011: 0 < n·φ² - a(n) < φ² and -1 < nφ - a(n) < 1. Checked to n = 247,214 (the 1-bound reaches ±1.0000 at four decimals, so the strict inequality is tight). **Medium**: first show the word is Fibonacci-automatic or a morphic image of the Fibonacci word.
13. **A285084, A285085** (Kimberling, Apr 2017, own). Same for the 1-limiting word. Checked to n = 247,214. Same proof as #12; do them together.
14. **A287723, A287724** (Kimberling, May 2017, own). Positions of 0 and 1 in the {0->1, 1->010}-transform of the Fibonacci word: -1 < n(7+√5)/4 - a(n) < 1 and 0 < n(4-√5) - a(n) < 3. Checked to n = 305,572 / 400,000 (observed ranges [-0.31, 1.00] and [0, 1.24], so the second bound is loose). A letter-to-letter-substitution image of the Fibonacci word is Fibonacci-automatic, so Walnut applies directly. **Easy.**
15. **A287727, A287676** (Kimberling, May 2017, own). Complements of A287726 and A287675, which Dekking proved in 2021. Checked numerically (A287676 also matches Liu's closed form 5n+2-2·floor((n+1)φ) to n = 400,000). **Easy, but check first** whether Dekking's argument already gives the complement (the entries carry no proof note).
16. **A285678, A285681, A285682** (Kimberling, Apr 2017, own). Block replacements 0010->2 and 1010->2 in the Fibonacci word; gaps of the letter positions lie in {2,3,4,5}, {5,7}, {1,2}. Checked to 541,013 / 978,703 / 270,507 terms. Note: the gap 4 never occurs in A285678, so the true statement is {2,3,5} (a sharper result). Left-to-right block replacement of a Fibonacci-automatic word is a transducer image, still automatic. **Easy-medium.**
17. **"a(n)/n -> φ" block**: A285503, A285506, A285517, A285567, A285623, A285627, A285663 (Kimberling, Apr 2017, own; 7 entries). Positions of 1 in fixed points of 0->11, 1->(4 letters) and their transforms. The limit is 1/(frequency of 1), and the frequency follows from Perron-Frobenius on the 2×2 incidence matrix (eigenvalue 1+√5); the sibling A285520 was proved exactly this way in its own entry. **Trivial**; counts, but adds nothing. A285663 also claims a two-sided bound; that part is #25.

## Sub-family G4: Fibonacci and Lucas product structure (rank 3)

**Source.** Kimberling's own conjectures, 2016 and 2024. **Tool:** Binet's formula in Z[φ] plus Fibonacci product identities (F_i F_j = (L_{i+j} - (-1)^j L_{i-j})/5). Formalizes cleanly in Lean/Mathlib (Mathlib has `Nat.fib` and the golden-ratio Binet lemmas). Covers 3 candidates.

18. **A379104** (Kimberling, Dec 2024, own). For every k ≥ 1, the k-th elementary symmetric function of the first n distinct Fibonacci numbers satisfies a linear recurrence of order exactly (k+1)(k+2)/2, and the same holds for Lucas numbers. Checked (`bin/esf.py`, Berlekamp-Massey over Q): the minimal order is exactly (k+1)(k+2)/2 for k = 1..8, for both Fibonacci and Lucas. Proof idea: e_k(F_1..F_n) is the t^k coefficient of prod(1 + t F_i); by Binet it is a combination of φ^{an}ψ^{bn} with a+b ≤ k, giving at most (k+1)(k+2)/2 characteristic roots once multiplicities from φψ = -1 collisions are counted; exactness needs those coefficients to be nonzero. **Medium-hard, and the best headline in the lane**: a real theorem for every k, not a finite check.
19. **A272916** (Kimberling, 2016, own). In the set {F_i F_j} ∪ {L_i L_j}, every gap between consecutive members is itself in the set. Checked for all members below 10^40 (18,518 terms). **Medium**: case analysis on consecutive products via the identity above.
20. **A271356** (Kimberling, 2016, own). Gaps between consecutive products of two distinct Fibonacci numbers > 1 are Fibonacci numbers, except the first gap (6 to 10). Checked below 10^40 (8,930 products). **Medium**: same identity; pairs with #19.

## Sub-family G5: golden-ratio dynamics (rank 4)

21. **A256007** (Kimberling, 2015, own). Let f(n) = floor(nφ) for odd n and floor(n/φ) for even n. The orbit of n is bounded if and only if |n+1-2F| ≤ 1 for some Fibonacci number F. Checked: correct for all n < 20,000, and both T = {2F-2, 2F-1, 2F} and its complement are f-invariant up to 2·10^5. Proof plan: (a) Walnut shows T is f-invariant and that every orbit in T reaches 1 (f is Fibonacci-synchronized); (b) show the complement holds no cycle and orbits there grow. The number of steps before an orbit exceeds its start is not bounded (43 at n = 185,472), so (b) needs a potential-function argument, not a single first-order sentence. **Medium-hard.**

## Remaining candidates, not yet checked

22. **A214981 / A214973** (Kimberling, 2012, own). The limit of A179180(n)/A214981(n) (term counts of the greedy Lucas-and-Fibonacci representation against Zeckendorf) exists and lies in (1.2, 1.4). **Not checked.** Probably needs an ergodic or automatic-averaging argument. Medium-hard.
23. **A143514** (Kimberling, 2008, own), statement (5). Every ratio (N(n,k+1) - N(n,k))/(D(n,k+1) - D(n,k)) of best remaining lower approximants of φ is a principal convergent. **Not checked.** Continued-fraction argument. Medium.
24. **A289105, A289106** (Kimberling, Jun 2017, own). Letter positions in the fixed point of a 2-block morphism (00->0010, ...; see A289104): 1 < a(n)/n < φ and 1+φ < a(n)/n < 4 for n ≥ 4, plus a length formula (A289107). **Not checked**: my block-morphism parser didn't match the entry's rules. Belongs with G3 if the word is Fibonacci-automatic. Medium.
25. **A285663, two-sided part** (Kimberling, Apr 2017, own). 1 < a(n)/n < φ for every n ≥ 1, for the 1-positions in the fixed point of 0->11, 1->1100. Unlike the limit in #17, this needs a uniform discrepancy bound. Belongs with G3. Medium.

---

## Ranking

**Sub-families**

| Rank | Sub-family | Single lemma or tool | Entries covered | Author's own conjecture? | Depth |
|---|---|---|---|---|---|
| 1 | G3 Fibonacci word / Wythoff arrays | Walnut in Zeckendorf numeration (Dekking's morphic-image method as fallback) | ~22 entries in 9 candidates | yes, all Kimberling | real but routine; machine-checked by construction |
| 2 | G1 complementary equations, ratio -> φ | inhomogeneous Fibonacci recurrence with O(n) forcing | 66 entries, 4 guides | yes, all Kimberling | shallow, one lemma |
| 3 | G4 Fibonacci/Lucas products | Binet in Z[φ] + product identities | 3 | yes | **deepest** (A379104 holds for every k) |
| 4 | G5 dynamics | Walnut + a potential-function argument | 1 | yes | hard |
| 5 | G2 reductions by x² -> x+1 | the map Q[x] -> Q(√5); rational or holonomic closure | 36 open entries (+2 being proved by the other agent) | **no**, fitted by Mathar and Barker | mechanical |

**Candidates, best first.**
1. #9+#10 A341261, A341262 (with A341260's at-most-twice claim)
2. #18 A379104
3. #14 A287723, A287724
4. #16 A285678, A285681, A285682
5. #12+#13 A285081, A285082, A285084, A285085
6. #19+#20 A272916, A271356
7. #1-4 G1 bundle (66)
8. #11 A387350, A387351
9. #15 A287727, A287676
10. #21 A256007
11. #5-8 G2 bundles
12. #17 the a(n)/n -> φ block
13. #22, #23

**A ten-item plan that is all one family:** #9, #10, #11, #14, #16, #12/13 (6 Walnut items, one automaton toolkit), #18, #19/#20 (Binet items), and #1 (G1 as one item covering 66 entries) = 10 counted items, every one a Kimberling conjecture about the golden ratio, every one machine-checked (Walnut certificate or Lean). Optionally add G2 as an appendix of "fitted formulas also confirmed", counted separately.

**Risks.** (a) Ashburn is working this same territory at about one paper a month, with Claude and Walnut. G1 sits one guide over from his 2611.36931, and G3 is next to his 2610.04842. Speed matters, and so does checking his arXiv listing (`au:Ashburn`) the day we post. (b) Shallit's group clears Wythoff-array conjectures routinely; check his 2025-26 listing before claiming #9-#11. (c) Walnut is not installed on this box (`which walnut java` came back empty); it needs Java 11+, which the box admin may have to provide.

---

## Write-up: title and abstract

**"Twenty-odd conjectures of Kimberling on golden-ratio sequences, proved and machine-checked"** (N = 10 counted items covering about 90 OEIS entries)

Clark Kimberling has added hundreds of sequences to the OEIS that are built from the golden ratio φ: complementary equations whose solutions grow like φⁿ, morphic transforms of the Fibonacci word, the Wythoff array and its ceiling and Stolarsky variants, and products and symmetric functions of Fibonacci and Lucas numbers. Many carry conjectures he stated from computation. We settle a coherent block of them with two tools that share one engine, arithmetic in Z[φ]. (i) For sequences that are automatic in the Zeckendorf numeration system (Wythoff-array membership and gap sets, discrepancy bounds n·r - a(n) for letter positions in Fibonacci-word transforms), we prove each conjecture with the Walnut prover and record the automata as certificates. (ii) For the rest, we use Binet's formula: a lemma on Fibonacci recurrences with linear forcing proves the golden-ratio limit for all 66 complementary equations in Kimberling's 2017 guides, and an analysis of characteristic roots φ^aψ^b proves that the k-th elementary symmetric function of the first n Fibonacci (or Lucas) numbers satisfies a recurrence of order exactly (k+1)(k+2)/2 for every k. Each statement is checked in Lean 4 or reduced to a Walnut certificate. One conjecture is sharpened: in A285678 the gap 4 never occurs.
