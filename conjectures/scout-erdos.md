# Erdős & Formal-Conjectures Shortlist

Date: 2026-12-09  
Lane: `erdosproblems.com` (`teorth/erdosproblems`) and `google-deepmind/formal-conjectures`  
Scratch directory: `~/code/conjectures-scratch/erdos/`

---

## 1. `WrittenOnTheWallII/GraphConjecture133` (`conjecture133`)

- **ID & Exact Statement:** `WrittenOnTheWallII.GraphConjecture133.conjecture133` — For every finite nontrivial simple connected graph $G$,
  $$\operatorname{path}(G) \ge \operatorname{rad}(G) + \left(\mathrm{avg}_v\, l(v)\right)^{cC_4(G)},$$
  where $\operatorname{path}(G)$ is the order of a largest induced path, $\operatorname{rad}(G)$ is the radius, $l(v) = \alpha(N(v))$ is the independence number of the neighbourhood of $v$, and $cC_4(G) = 1$ if $G$ is $C_4$-free (not necessarily induced) and $0$ otherwise.  
  Source: [`FormalConjectures/WrittenOnTheWallII/GraphConjecture133.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture133.lean#L47-L54) (from [WOWII Conjecture 133](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)).  
  Quoted line showing it is open: `@[category research open, AMS 5]`. (Note: direct fetch of `https://cms.uhd.edu/faculty/delavinae/research/wowII/all.html` timed out after 10s; primary HTML page is unread.)
- **Who posed it and when:** Ermelinda DeLaVina (Graffiti.pc / Written on the Wall II, c. 2005–2012).
- **Searches run:**
  - `formal-conjectures` open PRs (`fc_open_prs.json`): PR `#9230` (*add 4 solved variants and link Palomar proof*) proves `conjecture133.variants.hasC4` ($cC_4(G)=0$) and three other subcases, leaving the $C_4$-free full statement open.
  - Local `formal-conjectures` repo scan: tagged `@[category research open, AMS 5]` at `HEAD`.
- **Strategy & Checker:** Because PR `#9230` already settles every graph containing a $C_4$, the entire conjecture reduces to $C_4$-free connected graphs, where $l(v) = \alpha(N(v))$ and every pair of vertices shares at most one common neighbour. Either (a) run a SAT / simulated-annealing counterexample search over non-regular $C_4$-free graphs on $12$–$28$ vertices maximizing $\operatorname{rad}(G) + \mathrm{avg}_v l(v) - \operatorname{path}(G)$ (star-like hubs boost $l(v)$ while keeping induced paths short), or (b) prove inductively that a shortest diametral path in a $C_4$-free graph can be extended by $\lceil \mathrm{avg}_v l(v)\rceil - 1$ vertices using the unique-common-neighbour property. Checker: **Python/SAT + Lean 4** (explicit counterexample verified via `decide` or structural Lean proof).
- **Computed Evidence:** Exhaustively verified all connected graphs on $n \le 6$ vertices and $1500$ random connected graphs on $7 \le n \le 11$ (`test_wowii.py`), plus Petersen ($\operatorname{path}=5 = \operatorname{rad}+l = 2+3$), Heawood ($\operatorname{path}=7 \ge 3+3$), and the incidence graph of $\mathrm{PG}(2,3)$ ($\operatorname{path}=11 \ge 3+4$): $0$ counterexamples found; Petersen achieves equality.
  Command: `python3 ~/code/conjectures-scratch/erdos/test_wowii.py`
- **Main Risk & 3-Day Probability:** If the conjecture is true, proving $\operatorname{path}(G) \ge \operatorname{rad}(G) + \mathrm{avg}_v \alpha(N(v))$ for general $C_4$-free graphs (including non-bipartite ones with triangles) may require delicate case analysis; if false, the smallest counterexample may need $n \ge 15$ with carefully tuned hubs. **30%**.
- **Competition:** Moderate — PR `#9230` indicates an AI/Palomar agent proved 4 easy subcases (`hasC4`, etc.) and stopped before the $C_4$-free core.

---

## 2. `WrittenOnTheWallII/GraphConjecture199` (`conjecture199`)

- **ID & Exact Statement:** `WrittenOnTheWallII.GraphConjecture199.conjecture199` — For every finite nontrivial simple connected graph $G$, if $\operatorname{tree}(G) - 2 \le \kappa(G)$, then $G$ has a Hamiltonian path, where $\operatorname{tree}(G)$ is the order of a largest induced tree and $\kappa(G)$ is the vertex connectivity.  
  Source: [`FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean#L50-L54).  
  Quoted line showing it is open: `@[category research open, AMS 5]` and docstring `WOWII Conjecture 199 (status O)`. (`cms.uhd.edu` direct HTML timed out: unread.)
- **Who posed it and when:** Ermelinda DeLaVina (Graffiti.pc / WOWII, c. 2005–2012).
- **Searches run:**
  - `formal-conjectures` open PRs (`fc_open_prs.json`): PR `#8949` proves `largestInducedTreeSize_le_three` and $\kappa \le 1$, leaving $\kappa \ge 2$ open.
  - Local `formal-conjectures` repo scan: tagged `@[category research open, AMS 5]`.
- **Strategy & Checker:** Notice that any *minimum* vertex cut $S$ of size $\kappa$ can leave at most $\kappa + 1$ components (otherwise picking $x \in S$ and one neighbour of $x$ in each component—forced by minimality of $S$—gives an induced star $K_{1,c}$ of size $c+1 \ge \kappa+3$, contradicting $\operatorname{tree}(G) \le \kappa + 2$). Thus any counterexample must be non-traceable via a *non-minimal* cut $S'$ of size $m > \kappa$ leaving $c \ge m + 2$ components while keeping every induced tree of size $\le \kappa + 2$, or else a toughness-style / Chvátal–Erdős extension proves traceableness for $\kappa \ge 2$. Run SAT over $\kappa$-connected non-traceable graphs ($n = 8$–$18$, $\kappa = 2, 3, 4$) minimizing $\operatorname{tree}(G) - \kappa(G)$. Checker: **Python/SAT + Lean 4**.
- **Computed Evidence:** Exhaustively verified all connected graphs on $n \le 6$ and $1500$ random graphs on $7 \le n \le 11$ (`test_wowii.py`): $0$ counterexamples. Also tested $K_4$ joined to $6$ pair-indexed vertices ($n=10$, non-traceable, $\kappa=2$): $\operatorname{tree}(G)=6$ ($6-2=4 > 2$, narrow miss).
  Command: `python3 ~/code/conjectures-scratch/erdos/test_wowii.py`
- **Main Risk & 3-Day Probability:** Every $\kappa$-cut already has $\le \kappa + 1$ components; if every non-minimal toughness violation forces an induced tree of size $\ge \kappa + 3$, proving that implication in general (without Chvátal–Erdős $\alpha(G) \le \kappa(G) + 1$) may be structurally subtle. **25%**.
- **Competition:** Low–moderate — PR `#8949` closed only $\kappa \le 1$ and $\operatorname{tree} \le 3$.

---

## 3. `WrittenOnTheWallII/GraphConjecture40` (`conjecture40`)

- **ID & Exact Statement:** `WrittenOnTheWallII.GraphConjecture40.conjecture40` — For every finite nontrivial simple connected graph $G$,
  $$f(G) \ge \left\lceil \frac{p(G) + b(G) + 1}{2} \right\rceil,$$
  where $f(G)$ is the largest induced forest size, $p(G)$ is the path cover number, and $b(G)$ is the largest induced bipartite subgraph size.  
  Source: [`FormalConjectures/WrittenOnTheWallII/GraphConjecture40.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture40.lean#L43-L46).  
  Quoted line showing it is open: `@[category research open, AMS 5]`. (`cms.uhd.edu` timed out: unread.)
- **Who posed it and when:** Ermelinda DeLaVina (Graffiti.pc / WOWII, c. 2005–2012).
- **Searches run:**
  - `formal-conjectures` open PRs (`fc_open_prs.json`): PR `#9233` proves 6 partial variants including `pathCoverNumber_le_one` ($p(G) \le 1$), leaving $p(G) \ge 2$ open.
  - Local `formal-conjectures` repo scan: tagged `@[category research open, AMS 5]`.
- **Strategy & Checker:** On a connected bipartite graph $B = (X, Y)$ of size $b(G)$, adding any vertex $y \in Y$ to $X$ gives an induced forest of size $\ge \lceil b(G)/2 \rceil + 1$ (tight on $K_{a,b}$, where $f = b + 1 = \lceil ((b-a) + (a+b) + 1)/2 \rceil$). Test whether bipartite or near-bipartite graphs with $p(G) \ge 3$ and dense $C_4$-rich cores (preventing large stars/forests) violate the bound via SAT/simulated annealing on $n = 10$–$18$, or prove $2 f(G) \ge p(G) + b(G)$ by decomposing a maximal induced bipartite subgraph along a minimum path cover. Checker: **Python/SAT + Lean 4**.
- **Computed Evidence:** Exhaustively verified all connected graphs on $n \le 6$ and $750$ random graphs on $7 \le n \le 9$ (`test_wowii` / WOWII 40 script): $0$ counterexamples. Analytically checked $K_{a,b}$ ($b > a \ge 1$): $p = b - a$, $b(G) = a + b$, $f = b + 1 = \lceil (p + b(G) + 1)/2 \rceil$ (tight).
  Command: inline Python script checking $n \le 6$ and $n \in \{7,8,9\}$.
- **Main Risk & 3-Day Probability:** Tightness on $K_{a,b}$ suggests the inequality may actually be true, and relating global $p(G)$ to a local induced bipartite subgraph $B$ requires bounding paths entering/leaving $V \setminus B$. **22%**.
- **Competition:** Low–moderate — PR `#9233` cleared $p(G) \le 1$ and stalled on $p(G) \ge 2$.

---

## 4. `WrittenOnTheWallII/GraphConjecture189` (`conjecture189`)

- **ID & Exact Statement:** `WrittenOnTheWallII.GraphConjecture189.conjecture189` — For every finite nontrivial simple connected graph $G$, if $\max_{v \in V} \operatorname{distEven}(v) \le 1 + \sigma(G)$, then $G$ has a Hamiltonian path, where $\operatorname{distEven}(v) = |\{w \in V : 2 \mid \operatorname{dist}(v, w)\}|$ and $\sigma(G)$ is the second-smallest degree of $G$.  
  Source: [`FormalConjectures/WrittenOnTheWallII/GraphConjecture189.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture189.lean#L53-L57).  
  Quoted line showing it is open: `@[category research open, AMS 5]` and `WOWII Conjecture 189 (status O)`. (`cms.uhd.edu` timed out: unread.)
- **Who posed it and when:** Ermelinda DeLaVina (Graffiti.pc / WOWII, c. 2005–2012).
- **Searches run:**
  - `formal-conjectures` open PRs (`fc_open_prs.json`): PR `#9231` proves 5 partial variants (`ore_traceable`, `ediam_le_...`), leaving the full statement open.
  - Local `formal-conjectures` repo scan: tagged `@[category research open, AMS 5]`.
- **Strategy & Checker:** Notice that $\operatorname{distEven}(v) \ge 1 + |N_2(v)|$ (distance $0$ and distance $2$ vertices). Thus $\max_v \operatorname{distEven}(v) \le 1 + \sigma(G)$ forces $|N_2(v)| \le \sigma(G)$ for every $v$, which strongly constrains diameter-$3$ non-traceable graphs—except when $G$ has a single pendant vertex of degree $1$ (making $\sigma(G)$ much larger than $\delta(G)$!) or dense clusters at odd distances. Search non-traceable graphs with $\delta = 1$ or small diameter ($n = 8$–$20$) by SAT/branch-and-bound, or derive a Pósa/Ore degree-sum bound from $|N_2(v)| \le \sigma(G)$ (when $\operatorname{diam} \le 3$, $n - 1 - \deg(v) - |N_3(v)| \le \sigma(G)$). Checker: **Python/SAT + Lean 4**.
- **Computed Evidence:** Exhaustively verified all connected graphs on $n \le 6$ and $1500$ random connected graphs on $7 \le n \le 11$ (`test_wowii.py`): $0$ counterexamples.
  Command: `python3 ~/code/conjectures-scratch/erdos/test_wowii.py`
- **Main Risk & 3-Day Probability:** At diameter $\ge 4$, vertices at distance $4$ also count in $\operatorname{distEven}(v)$, making $\max \operatorname{distEven}(v) \le 1 + \sigma(G)$ very restrictive; if true, handling general diameter with one degree-1 vertex (or two leaves) could require subtle path-augmentation lemmas. **20%**.
- **Competition:** Low–moderate — PR `#9231` handled only Ore and small-diameter cases.

---

## 5. Green's Problem 21 (Sharp $k=3$ Rado Boundedness Constant) (`green_21.variants.fox_kleitman_sharp`)

- **ID & Exact Statement:** `Green21.green_21.variants.fox_kleitman_sharp` — Determine the sharp constant
  $$\max\left\{c(a_1, a_2, a_3) : a_1, a_2, a_3 \in \mathbb{Z},\ \forall \emptyset \ne I \subseteq \{1,2,3\},\ \sum_{i \in I} a_i \ne 0\right\},$$
  where $c(a_1, a_2, a_3)$ is the least number of colours needed to colour $\mathbb{N}_{>0}$ with no monochromatic solution to $a_1 x_1 + a_2 x_2 + a_3 x_3 = 0$. Known upper bound: $\le 24$.  
  Source: [`FormalConjectures/GreensOpenProblems/21.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/21.lean#L94-L105) and [Ben Green's 100 Open Problems, Problem 21](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.21).  
  Quoted line showing it is open: `@[category research open, question value, AMS 5 11]` and `"Green [Gr24] is not sure that the constant 24 of [FoKl06] is sharp, and remarks that it might be interesting to determine the sharp constant."`
- **Who posed it and when:** Ben Green (2024, Problem 21), following Fox and Kleitman (2006).
- **Searches run:**
  - `formal-conjectures` open PRs (`fc_open_prs.json`): `NONE` matching `fox_kleitman`. (Note `PALOMAR-2026-12-04-000031` formalized the upper bound $c \le 24$, and `PALOMAR-2026-12-04-000030` disproved Milićević's 2-adic variant.)
  - Green's `open-problems.pdf` header checked HTTP 200.
- **Strategy & Checker:** Because the upper bound $24$ is already proved (and formalized in Lean 4), the exact maximum $C^* \in [1, 24]$ is a single finite integer! First, run a SAT/ILP search over small non-Rado triples $(a_1, a_2, a_3)$ (maximizing the chromatic number of the finite hypergraph of solutions on $\{1, \dots, M\}$ using $p$-adic / modular obstacles) to push the lower bound up from known triples (like $(1, 1, -3)$ or $(2, 3, -4)$). Second, refine Fox–Kleitman's $p$-adic / residue-class colouring (`v_p` and mod-$p$ partition) to drop the uniform upper bound from $24$ down to match $C^*$ (e.g. $5, 6, 7$, or $11$). Checker: **Python/SAT + Lean 4**.
- **Computed Evidence:** Checked `GreensOpenProblems/21.lean` (`minColours_ones : minColours ![1,1,1] = 1`, `fox_kleitman` $c \le 24$ formalized Dec 4, 2026). No SAT lower-bound sweep run yet.
- **Main Risk & 3-Day Probability:** Fox–Kleitman's modular trick might leave a gap between the true maximum $C^*$ (perhaps $5$ or $6$) and the best uniform $p$-adic colouring upper bound (perhaps $8$ or $12$) unless a case-split on $\gcd / v_p$ ratios closes the gap. **20%**.
- **Competition:** Low–moderate — recent Palomar activity (Dec 4, 2026) formalized the existing `<= 24` proof and refuted `milicevic`, with no PR yet on `fox_kleitman_sharp`.

---

## 6. `Arxiv/2607.08366` (`min_modulus`, Fonollosa 2026)

- **ID & Exact Statement:** `Arxiv.«2607.08366».min_modulus` — For every $n \ge 2$ and every modulus $0 < N < 2^n - 2^{\lfloor \log_2 n \rfloor}$, no subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$ with $|A| = n$ is valid mod $N$ (meaning the all-ones multiplicity $m \equiv 1$ is the unique multiset of size $n$ drawn from $A$ with $\sum_{a \in A} m(a) a \equiv \sum_{a \in A} a \pmod N$).  
  Source: [`FormalConjectures/Arxiv/2607.08366/MinModulus.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2607.08366/MinModulus.lean#L74-L88) and [arXiv:2607.08366](https://arxiv.org/abs/2607.08366).  
  Quoted line showing it is open: `@[category research open, question, AMS 11]` and `"Conjecture 1 says no other set of n residues does better, and is open."` (arXiv abstract: `"We conjecture that no size-n residue set admits a smaller valid modulus."`).
- **Who posed it and when:** José A. R. Fonollosa, July 2026 (`arXiv:2607.08366`).
- **Searches run:**
  - `formal-conjectures` open PRs (`fc_open_prs.json`): PR `#8416` adds only `n = 3`, `n = 4`, and a lower bound; full conjecture open.
  - `arxiv.org/abs/2607.08366`: verified live and open.
- **Strategy & Checker:** By translation invariance ($a \mapsto a + c$ preserves validity), assume $0 \in A$. A multiset of size $n$ in $A$ has $\binom{2n-1}{n}$ candidates, while there are only $N < 2^n - 2^{\lfloor \log_2 n \rfloor}$ residues mod $N$. Either (a) prove a sharp lower bound on distinct subset-sum / multiset-sum residues via Pigeonhole + Cauchy–Davenport / binary-weight induction (specifically showing $0 \in A$ forces at least $2^n - 2^{\lfloor \log_2 n \rfloor}$ distinct shifted sums or a collision with $\sum A$ when $N < \mathrm{minModulus}(n)$), or (b) search $n = 6, 7$ via ILP/SAT for a non-super-increasing valid residue set below $2^n - 2^{\lfloor \log_2 n \rfloor}$. Checker: **Python + Lean 4**.
- **Computed Evidence:** Exhaustively tested $n = 3$ ($N < 6$), $n = 4$ ($N < 12$), and $n = 5$ ($N < 28$) in Python assuming $0 \in A$: $0$ counterexamples found (confirming `minModulus(n)` holds through $n = 5$).
  Command: inline Python script iterating over all $n$-subsets of $\mathbb{Z}/N\mathbb{Z}$ containing $0$ for $n \in \{3,4,5\}$.
- **Main Risk & 3-Day Probability:** Note $\binom{2n-1}{n} \sim 4^n / \sqrt{\pi n}$ is huge, yet $\{0, 1\}$-subset sums already have $2^n$ multisets—except subset sums have varying sizes, whereas valid mod $N$ fixes multiset size $n$! Controlling fixed-size multiset collisions mod $N$ (analogous to Fonollosa's Theorem A proof for $\{2^k-1\}$) without assuming super-increasing growth may be delicate. **18%**.
- **Competition:** Low–moderate — PR `#8416` solved only $n = 3, 4$; no PR for $n \ge 5$ or full proof.

---

## 7. `Mathoverflow/210811` (`mathoverflow_210811`)

- **ID & Exact Statement:** `Mathoverflow210811.mathoverflow_210811` — Does there exist $\varepsilon \in \mathbb{Q}_{>0}$ such that every finite minimally $\varepsilon$-tough graph $G$ has a vertex of degree $1$? (Here $G$ is minimally $t$-tough if $t(G) = t$ and $t(G - e) < t$ for every edge $e \in E(G)$.)  
  Source: [`FormalConjectures/Mathoverflow/210811.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Mathoverflow/210811.lean#L123-L127) and [mathoverflow.net/questions/210811](https://mathoverflow.net/questions/210811).  
  Quoted line showing it is open: `@[category research open, question, AMS 5]`; MathOverflow question page (viewed 110 times) has `0` answers.
- **Who posed it and when:** Dániel Soltész, July 4, 2015 (MathOverflow 210811).
- **Searches run:**
  - `formal-conjectures` open PRs (`fc_open_prs.json`): PR `#9611` only links a Lean 4 proof of `generalized_kriesell_conjecture_false` (Zheng–Sun 2024 for $t > 1$). `NONE` on `mathoverflow_210811`.
  - Checked `[KSV18]` (`arXiv:1604.02746`), `[KaVa18]` (`arXiv:1802.00055`), and `[Ha25]` (`arXiv:2505.08131`, Hasanvand May 2025): Hasanvand disproves generalized Kriesell for planar/claw-free graphs with $\delta \approx 3t$, leaving $t = \varepsilon \to 0$ open.
- **Strategy & Checker:** To **disprove** it, construct an explicit infinite family of graphs $G_k$ ($k \ge 3$) with $\delta(G_k) \ge 2$ that are minimally $\varepsilon_k$-tough with $\varepsilon_k \to 0$ (e.g. a ring or ladder of $k$ cycles/cliques attached along cut-pairs where deleting any edge drops toughness below $1/k$, avoiding the non-minimal flower-graph trap noted in the MO comments). Verify minimality for small $k$ in Python by checking all vertex-cuts $S$ of $G_k$ and $G_k - e$, then formalize the parametrized family $G_k$ in Lean 4. Checker: **Python + Lean 4**.
- **Computed Evidence:** Checked MO thread (0 answers, 110 views), `[KSV18]`/`[KaVa18]`/`[Ha25]` abstracts, and PR `#9611`. No explicit $G_k$ search run yet.
- **Main Risk & 3-Day Probability:** Every non-bridge edge inside a component of $G - S$ can often be deleted without creating a new worst cut unless it participates in a separate critical cut; designing a $\delta \ge 2$ family where *every* edge is critical for toughness $\varepsilon_k \to 0$ may fail if $\varepsilon \le 1/2$ genuinely forces a bridge/leaf in minimal graphs! **18%**.
- **Competition:** Very low — 110 views on MO and no PRs on `mathoverflow_210811`.

---

## 8. Green's Problem 14 Variant (`green_14_variant_2r2`)

- **ID & Exact Statement:** `Green14.green_14_variant_2r2` — Produce an explicit integer $r \ge 3$ and an explicit 2-colouring $c : \{1, \dots, 2r^2 - 1\} \to \{0, 1\}$ with no monochromatic 3-term arithmetic progression of colour $0$ and no monochromatic $r$-term arithmetic progression of colour $1$ (explicitly witnessing $W(3, r) \ge 2r^2$).  
  Source: [`FormalConjectures/GreensOpenProblems/14.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/14.lean#L140-L155) and [Ben Green's 100 Open Problems, Problem 14](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.14).  
  Quoted line showing it is open: `@[category research open, question value, AMS 5 11]` and `"It remains an interesting open problem to actually write down a colouring showing (say) W(3, r) ≥ 2r² for some r. [Gr24]"`.
- **Who posed it and when:** Ben Green (2024, Problem 14).
- **Searches run:**
  - `formal-conjectures` open PRs (`fc_open_prs.json`): PRs `#9694`, `#9594`, `#8963`, `#7702` address exact small $W(3, r)$ values ($r \le 21$, all $< 2r^2$), with `NONE` targeting `green_14_variant_2r2`.
- **Strategy & Checker:** Since Green (2021) and Hunter (2022) proved $W(3, r) \gg \exp(c(\log r)^{2-o(1)})$, the threshold where $W(3, r) \ge 2r^2$ is guaranteed to occur at some finite $r$. Take an explicit Behrend-style or product-Sidon / quadratic-residue 3-AP-free set $A \subseteq \{1, \dots, 2r^2 - 1\}$ (colour 0) whose complement avoids $r$-APs (e.g., optimize a shifted/modular Behrend construction in Python/C so that the largest gap in $A$ is $< r$, or tune parameters $(d, B, k)$ for $N = 2r^2 - 1$ around $r \in [60, 300]$ where $N \in [7200, 180000]$), then emit a compact verified certificate in Lean 4 (either direct `decide` for moderate $r$, or proving the algebraic formula avoids 3-APs and $r$-APs!). Checker: **Python/SAT + Lean 4**.
- **Computed Evidence:** Observed from `GreensOpenProblems/14.lean` that $W(3, 39) > 1418$ (vs $2 \cdot 39^2 = 3042$) and $W(3, 21) \approx 416$ (vs $882$), so the crossing happens above $r = 39$.
- **Main Risk & 3-Day Probability:** In Behrend's construction, the maximum gap (hence minimum $r$ needed to block $r$-APs in the complement) might only drop below $r$ when $N = 2r^2 - 1$ is around $10^5$–$10^6$, which is too large for brute-force `decide` and requires an algebraic Lean proof of the construction (feasible, ~2–3 days). **16%**.
- **Competition:** Low — recent PRs focus on small exact $W(3, k)$ ($k \le 33$), not the $2r^2$ witness.

---

## 9. `Kourovka/20_52` (`kourovka_20_52`)

- **ID & Exact Statement:** `Kourovka.«20.52».kourovka_20_52` — For every integer $m > 0$, does there exist a finite non-abelian group $G(m)$ of odd order such that $|G(m)| - k(G(m)) = 16m$, where $k(G)$ is the number of conjugacy classes of $G$?  
  Source: [`FormalConjectures/Kourovka/20_52.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Kourovka/20_52.lean#L31-L40) and [The Kourovka Notebook, Problem 20.52](https://arxiv.org/abs/1401.0300v50).  
  Quoted line showing it is open: `@[category research open, question, AMS 20]`.
- **Who posed it and when:** Desmond MacHale (Kourovka Notebook, Edition 20, 2022).
- **Searches run:**
  - `formal-conjectures` open PRs (`fc_open_prs.json`): PR `#9811` adds a solved variant only for $m = 2^{3^r - 1}$; full statement open.
- **Strategy & Checker:** For a Frobenius group $G = V \rtimes C_p$ ($p$ odd prime, $V = \mathbb{F}_{q^d}$ with $p \mid q^d - 1$), $|G| = p q^d$ and $k(G) = p + (q^d - 1)/p$, giving $|G| - k(G) = \frac{(p^2 - 1)(q^d - 1)}{p}$. At $p = 3$ this equals $16m$ whenever $q^d = 6m + 1$ is an odd prime power; at $p = 5$ it works whenever $3 \mid m$ and $10m/3 + 1$ is a prime power; moreover direct products $G_1 \times G_2$ satisfy $|G_1 G_2| - k(G_1 G_2) = |G_1||G_2| - k(G_1)k(G_2)$. Test in Python whether every small $m$ (say $m \le 10^4$) is hit by Frobenius/extraspecial/$p$-group products, and determine whether an algebraic construction (e.g. $p$-groups or wreath products) covers all $m$ without invoking unproved prime-existence conjectures—or find a small $m$ obstruction! Checker: **Python + Lean 4**.
- **Computed Evidence:** Derived exact formula $|C_{q^d} \rtimes C_p| - k(C_{q^d} \rtimes C_p) = \frac{(p^2-1)(q^d-1)}{p}$ (giving $16m$ for $p=3, q^d=6m+1$, covering $m=1,2,3,4,5,6,7,8,10,\dots$; and $p=5, q=31$ covers $m=9$).
- **Main Risk & 3-Day Probability:** If no purely algebraic family (like $p$-groups or direct products of fixed-order groups) hits all $m$ and one must guarantee a prime power in $6m+1$ or similar linear forms for arbitrary $m$, the full universal quantifier hits classical prime-distribution barriers! **15%**.
- **Competition:** Low–moderate — PR `#9811` solved only the sparse sequence $m = 2^{3^r - 1}$.

---

## 10. Erdős Problem #848 (`erdosproblems.com/848`)

- **ID & Exact Statement:** Erdős #848 — "Is the maximum size of a set $A\subseteq \{1,\ldots,N\}$ such that $ab+1$ is never squarefree (for all $a,b\in A$) achieved by taking those $n\equiv 7\pmod{25}$?"  
  Source: [`https://www.erdosproblems.com/848`](https://www.erdosproblems.com/848) and [`teorth/erdosproblems` `data/problems.yaml`](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml).  
  Quoted line showing it is open: `informal_status: state: "decidable"`, `status: state: "decidable"` in `problems.yaml` (note: [`FormalConjectures/ErdosProblems/848.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/848.lean#L65-L67) prematurely tags `erdos_848` as `research solved` while linking `erdos_848.variants.asymptotic` to `erdos-banger`).
- **Who posed it and when:** Paul Erdős and András Sárközy, 1992/1995 (`[Er92b, p.239]`).
- **Searches run:**
  - `erdosproblems.com/848` & `forum/thread/848` (48 posts): Sawhney (`arXiv:2511.16072`) proved it for all sufficiently large $N$; Nat Sothanaphan / GPT-5.4 reduced the explicit threshold to $N_0 = 7 \cdot 10^{17}$ (21 Mar 2026); `sproutseeds` built a bounded-verification workflow (5 Apr 2026).
  - `formal-conjectures` open PRs: `NONE` (PR `#7920` is a parser fix).
- **Strategy & Checker:** Because $N \ge 7 \cdot 10^{17}$ is already proved (in notes), settling the *entire* problem requires tightening the explicit Prachar–Hooley square-moduli large-sieve estimates in Sothanaphan's note from $N_0 = 7 \cdot 10^{17}$ down to a computationally checkable threshold (say $N_0 \le 10^8$ or $10^9$), and covering $[1, N_0]$ by interval-bound certificates (via $2 \sum_{p \equiv 1 \pmod 4} 1/p^2$ stability + explicit sieve of residue classes mod $p^2$). Checker: **Exact computation + Lean 4** (extending `erdos-banger`).
- **Computed Evidence:** Read `forum/thread/848` and `848.lean`; confirmed Sawhney's asymptotic theorem is formalized in Lean (`The-Obstacle-Is-The-Way/erdos-banger`) while $N < 7 \cdot 10^{17}$ remains open on `erdosproblems.com`.
- **Main Risk & 3-Day Probability:** Dropping an analytic sieve threshold from $7 \cdot 10^{17}$ down to $\sim 10^8$ may hit a fundamental density barrier where $N^{1/2}$ error terms are larger than $1/25 - c$, making pure brute force on the gap impossible in 3 days. **15%**.
- **Competition:** High — 48 forum posts, `Looks tractable` by Terence Tao and Boris Alexeev, active `erdos-banger` and `SproutSeeds` repos.

---

## 11. Dean's Conjecture at $k = 5$ (`Arxiv/2605.02731`, `dean_conjecture.variants.five`)

- **ID & Exact Statement:** `Arxiv.«2605.02731».dean_conjecture.variants.five` (which together with `[ChSa94]`, `[DeLeSa93]`, `[LuMaZh26]` also settles `dean_conjecture`) — Every finite simple graph $G$ with minimum degree $\delta(G) \ge 5$ contains a cycle whose length is divisible by $5$.  
  Source: [`FormalConjectures/Arxiv/2605.02731/DeanCycles.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2605.02731/DeanCycles.lean#L57-L64) and [arXiv:2605.02731](https://arxiv.org/abs/2605.02731) / [arXiv:2601.13552](https://arxiv.org/abs/2601.13552).  
  Quoted line showing it is open: `@[category research open, question, AMS 5]` and `"The case k = 5. This is the only case of the conjecture that is still open."`
- **Who posed it and when:** Nathaniel Dean, 1988 (*Cycles and Rays*).
- **Searches run:**
  - `formal-conjectures` open PRs (`fc_open_prs.json`): PR `#9506` links Lean 4 proof for `k = 4` (`k = 3` already merged in `#9270`); `NONE` on `k = 5`.
  - `arxiv.org/abs/2601.13552` (Luo, Ma, Zhao, Jan 2026): abstract explicitly confirms $k \ge 6$ is resolved via trigonal/tetragonal graphs, leaving $k = 5$ open.
- **Strategy & Checker:** Either (a) inspect Luo–Ma–Zhao (`arXiv:2601.13552`) to see exactly where their trigonal/tetragonal end-block admissible-cycle argument requires $k \ge 6$, and check whether a finite list of exceptional $5$-regular / $\delta \ge 5$ end-blocks (or $2$-connected reductions) closes $k = 5$; or (b) run a SAT/nauty search for small $5$-regular graphs (e.g. $n = 6$–$24$) with no $0 \pmod 5$ cycle. (Note: $K_6$ has $C_5$, $K_{5,5}$ has $C_{10}$, so small counterexamples would need careful block/gadget structure.) Checker: **Python/SAT + Lean 4**.
- **Computed Evidence:** Verified `[LuMaZh26]` (`arXiv:2601.13552`) abstract and `DeanCycles.lean` PR status; confirmed $k = 5$ is the sole missing case of `dean_conjecture`.
- **Main Risk & 3-Day Probability:** Luo–Ma–Zhao (2026) already pushed their trigonal/tetragonal machinery as far as they could; $k = 5$ is likely blocked by parity/small-degree exceptional blocks (just as $k=3,4$ required separate papers). **12%**.
- **Competition:** Moderate — `2605.02731` is active in `formal-conjectures` for $k=3,4$, though no PR targets $k=5$ yet.

---

## 12. Erdős Problem #583 (Gallai's Path Decomposition Conjecture)

- **ID & Exact Statement:** Erdős #583 / `Erdos583.erdos_583` — Every connected finite graph $G$ on $n$ vertices can be partitioned into at most $\lceil n/2 \rceil$ edge-disjoint paths.  
  Source: [`https://www.erdosproblems.com/583`](https://www.erdosproblems.com/583), [`teorth/erdosproblems` `problems.yaml`](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml), and [`FormalConjectures/ErdosProblems/583.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/583.lean#L65-L71).  
  Quoted line showing it is open: `informal_status: state: "falsifiable"` in `problems.yaml`; `@[category research open, AMS 5]` in `583.lean`.
- **Who posed it and when:** Tibor Gallai (1966, reported in Lovász 1968 and Erdős 1971 `[Er71]`).
- **Searches run:**
  - `erdosproblems.com/583` & `forum/thread/583` (5 posts): `Currently working on: None`. Exhaustive check in forum reached $n = 11$; Chu–Fan–Zhou (`[CFZ26]`, 2026) proved odd-$n$ case when even-degree subgraph is $K_m$ ($m \le 15$).
  - `formal-conjectures` open PRs (`fc_open_prs.json`): `NONE`.
- **Strategy & Checker:** By Lovász (1968), odd-vertex count bounds force $\ge \mathrm{odd}(G)/2$ paths; the danger zone is connected graphs with *many even-degree vertices* (or all-even Eulerian graphs with high edge density where long cycles cannot be split into $\le \lceil n/2 \rceil$ simple paths without reusing vertices). Run a targeted branch-and-bound / SAT search on $12 \le n \le 16$ dense all-even or near-Eulerian graphs maximizing $\lceil m / (n-1) \rceil$ vs $\lceil n/2 \rceil$ (for instance, at $n = 13$ any single path has $\le 12$ edges so $6$ paths cover at most $72$ edges, leaving $7$ paths for up to $78$ edges). Checker: **Python/C + SAT + Lean 4**.
- **Computed Evidence:** Checked forum thread ($n \le 11$ verified) and `problems.yaml` (`falsifiable`, 0 PRs). Note that at odd $n$, $\lceil n/2 \rceil = (n+1)/2$, while $\binom{n}{2}/(n-1) = n/2 < (n+1)/2$, so even $K_n$ has room of $(n-1)/2$ edges; at even $n$, $\lceil n/2 \rceil = n/2$, and for $K_n$ every vertex is odd so $n/2$ paths must each be Hamiltonian ($n-1$ edges), which works by Walecki. Thus any counterexample must block Hamiltonian/near-Hamiltonian paths while keeping $m > (n-1)(\lceil n/2 \rceil - 1)$.
- **Main Risk & 3-Day Probability:** Gallai's 1966 conjecture has survived 60 years of partial results (planar, small $\Delta$, 2-degenerate, `[CFZ26]`); small-graph counterexamples may not exist below $n \approx 16$–$20$ and a full proof is hard. **10%**.
- **Competition:** Low — `Currently working on: None`, 0 open PRs.

---

## 13. `OEIS/108866` (`OeisA108866.conjecture`)

- **ID & Exact Statement:** `OeisA108866.conjecture` — For every integer $n > 3$,
  $$\operatorname{numerator}\!\left(-\frac{2}{n} + \sum_{k=1}^n \frac{2^k}{k}\right) \equiv 0 \pmod{n^2} \iff n \text{ is prime}.$$
  Source: [`FormalConjectures/OEIS/108866.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/108866.lean#L73-L79) and [OEIS A108866](https://oeis.org/A108866).  
  Quoted line showing it is open: `@[category research open, AMS 11]` and OEIS comment `"Conjecture: for n > 3, numerator(-2/n + Sum_{k=1..n} 2^k/k) == 0 (mod n^2) if and only if n is prime. ... - Thomas Ordowski, Mar 02 2020"`.
- **Who posed it and when:** Thomas Ordowski, March 2, 2020 (OEIS A108866).
- **Searches run:**
  - `formal-conjectures` open PRs (`fc_open_prs.json`): `NONE`.
  - arXiv API (`all:A108866 OR all:"2^k/k" AND all:Ordowski`): `0` results.
  - OEIS A108866 comments/references/links: no resolution recorded (links only Robert's *Course in p-adic Analysis*, p. 278).
- **Strategy & Checker:** Note that for prime $p > 3$, $-\frac{2}{p} + \sum_{k=1}^p \frac{2^k}{k} = \frac{2^p - 2}{p} + \sum_{k=1}^{p-1} \frac{2^k}{k}$, which holds $\equiv 0 \pmod{p^2}$ even at the Wieferich prime $p = 1093$. Prove the prime direction (`n.Prime → ...`) using binomial / Wolstenholme congruences $\sum_{k=1}^{p-1} \frac{2^k}{k} \equiv -2 q_p(2) \pmod{p^2}$ (via expanding $(1 - 2)^p$ or $p$-adic logarithms as in Robert p. 278); simultaneously run a fast $p$-adic search over composite $n$ (especially $n = pq$, $n = 2p$, $n = p^2$, and Fermat pseudoprimes) up to $n = 10^6$ for a composite counterexample, or prove composite failure by analyzing $v_p$ of the denominator vs numerator. Checker: **Python + Lean 4**.
- **Computed Evidence:** Ran exact rational check for $4 \le n < 180$ and exact $p$-adic check for all prime factors $p \mid n$ across $4 \le n < 2000$ (including $n = 341, 561, 1093, 1729$): $0$ counterexamples found; every prime $5 \le p \le 1999$ satisfies divisibility by $p^2$ and every composite fails.
  Command: `python3 -c "..."` ($p$-adic loop over $n \in [4, 2000)$).
- **Main Risk & 3-Day Probability:** The prime-implies-divisibility direction looks very tractable, but the converse (proving *no* composite $n$ ever satisfies $v_p(\text{expr}) \ge 2 v_p(n)$ for all $p \mid n$) could run into an intractable Wieferich/pseudoprime-type coincidence! **10%**.
- **Competition:** Very low — 0 PRs, 0 arXiv papers.

---

## 14. Erdős Problem #1160 (`erdosproblems.com/1160`)

- **ID & Exact Statement:** Erdős #1160 / `Erdos1160.erdos_1160` — Let $g(n)$ denote the number of isomorphism classes of groups of order $n$. If $0 < n \le 2^m$, then $g(n) \le g(2^m)$.  
  Source: [`https://www.erdosproblems.com/1160`](https://www.erdosproblems.com/1160), [`teorth/erdosproblems` `problems.yaml`](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml), and [`FormalConjectures/ErdosProblems/1160.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1160.lean#L60-L71).  
  Quoted line showing it is open: `informal_status: state: "falsifiable"` in `problems.yaml`; `@[category research open, AMS 20]` in `1160.lean`.
- **Who posed it and when:** Attributed variously to Paul Erdős and Graham Higman; listed as Question 22.16 in Blackburn–Neumann–Venkataraman (`[BNV07]`, 2007) and `[Va99, 5.71]`.
- **Searches run:**
  - `erdosproblems.com/1160` & `forum/thread/1160` (4 posts): `Currently working on: None`; forum verifies $n \le 2048$ from OEIS A000001 and Burrell (2022) / Conway–Dietrich–O'Brien (2008). Pantelidakis (`[Pa03]`) proved odd $n$ for $m \ge 3619$.
  - `formal-conjectures` open PRs (`fc_open_prs.json`): `NONE`.
- **Strategy & Checker:** Combine Higman–Sims explicit lower bound for $g(2^m)$ ($2^{\frac{2}{27}m^3 - O(m^2)}$) with Pyber's (1993) upper bound $g(n) \le n^{\frac{2}{27}\mu(n)^2 + O(\mu(n)^{5/3})}$ (where $\mu(n)$ is the max prime-power exponent in $n$); for even $n \le 2^m$ with $\mu(n) = m - 1$ or $m - 2$ (e.g. $n = 2^{m-1}$, $n = 3 \cdot 2^{m-2}$, or $n = 2^{m-2} p$), refine the $O(m^2)$ lower-order gap in the Higman–Sims vs Pyber bounds, or search for an even $n \le 2^m$ counterexample at $m \ge 12$ (for reference, at $m = 11$, $g(1536) \approx 4 \cdot 10^8 \ll g(2048) > 1.7 \cdot 10^{15}$). Checker: **Python/GAP + Lean 4**.
- **Computed Evidence:** Checked forum thread (`n <= 2048` verified via A000001) and `problems.yaml` (`falsifiable`, 0 PRs).
- **Main Risk & 3-Day Probability:** Formalizing Pyber's theorem and Higman–Sims with explicit constants (and bridging $11 < m < 3619$, e.g. $m = 20..500$, where $3 \cdot 2^{m-1} \le 2^m$ is impossible anyway—only $n = 2^{m-1}$ or odd multiples of $2^{m-2}$ fit below $2^m$!) is a massive group-theory formalization task for 3 days. **8%**.
- **Competition:** Low — `Currently working on: None`, 0 open PRs.

---

## 15. Erdős Problem #881 at Orders $k = 3, 4, 5$ (Requested Assessment)

- **ID & Exact Statement:** Remaining open orders $k \in \{3, 4, 5\}$ of Erdős Problem #881: For each $k \in \{3, 4, 5\}$, does every minimal asymptotic additive basis $A \subseteq \mathbb{N}$ of order $k$ admit an infinite subset $B \subseteq A$ such that $A \setminus B$ is an asymptotic additive basis of order $k + 1$?  
  Source: [`https://www.erdosproblems.com/881`](https://www.erdosproblems.com/881) (`erdos-881/lower-orders-proof.tex` in this repo).  
  Quoted line showing status: `erdos_881` is already solved globally (disproved at $k = 17$ by Guillabert–Camelo and at all $k \ge 6$ in `erdos-881/lean-lower/`, while $k = 1$ is trivial and $k = 2$ is proved affirmative in PR `#7858` and `erdos-881/lean/Erdos881Order2.lean`). Orders $k = 3, 4, 5$ remain open (and settling any single order is **partial** per `conjectures/README.md`).
- **Who posed it and when:** Paul Erdős (1998, `[Er98]`).
- **Searches run:**
  - `erdosproblems.com/881` & `forum/thread/881`: Svyable posted a ChatGPT claim for all $k \ge 2$ on 03 May 2026, flagged by Thomas Bloom and Nat Sothanaphan as having major gaps.
  - `formal-conjectures` open PRs: PR `#7858` (solved $k = 2$); `erdos_881` itself merged as disproved in `#9223`.
- **Why `erdos-881/lower-orders-proof.tex` needs $k \ge 6$ (Honest Assessment):**
  Reading Section 6 (`Where w >= 5 is used, and the barrier at k = 5`, lines 827–844) and `lower-orders-notes.md`, our residue-trap proof ($w = k - 1$) hits **three independent structural bottlenecks** below $k = 6$:
  1. **$B_2$ first-moment exponent balance ($w \ge 5$):** In `prop:phase`, event $B_1$ (requiring $B_2$ and shifted relations) forces $(|\Old| + wK + 1)^4(1 + \sigma) \ll E$, while $P_m$ requires $\nu \hi(i) \ll K^w$. With $E = 2^{\gamma i}$, $K = 2^{\beta i}$, $|\Old| \le 2^{\theta i}$ ($\theta \ge \beta + 1$), chaining $\gamma \ge 4\theta + 1$ and $w\beta \ge \gamma + 2$ yields $(w - 4)\beta \ge 7$, which strictly requires $w \ge 5$ ($k \ge 6$). At $w = 4$ ($k = 5$), $K^4 \approx E$ so the first-moment test fails.
  2. **Planting event $P_3$ with Type $1'$ groups ($w \ge 5$):** To avoid a false $B_3$ equation $f_1 + f_2 + f_3 = 2b + c$ when $-c \equiv b \pmod Q$, Type $1'$ uses two fresh heads and a planted group of size $w - 2$. Event $P_3$ forces a planted sum of $n_3 \le w$ terms with constant group multiplicities to hit at most one group via $2(w - 2) > w \iff w \ge 5$. At $w = 4$, $2(w - 2) = 4 \le w$ lets *two* planted groups combine into $n_3 = 4$ terms.
  3. **Planting event $P_2$ signed bound ($w \ge 5$):** Under $B_2$, length-$2$ code pairs satisfy $\sum c \le 2, \sum c' \le 2$; ruling out constant nonzero multiplicity difference $d = e$ on a group of size $g = w - 2$ uses $w - 2 > 2 \iff w \ge 5$. At $w = 4$, $w - 2 = 2$ permits $d = \pm 1$ across an entire group.
  - **Reachability of $k = 5, 4, 3$:**
    - **$k = 5$ ($w = 4$):** A **different idea is needed**, not just tuning constants—one must BOTH replace the first-moment $B_2$ count by a Kiss–Rozgonyi–Sándor deletion/alteration argument AND redesign Type $1'$ (for $-c \equiv b \pmod Q$) so groups stay size $3$ (or avoid constant-$d$ collisions inside size-$2$ groups by deterministic structure). Plausible as a standalone paper/Lean project (~25% in 3 days for $k = 5$ alone), though heavy for Lean formalization.
    - **$k = 4$ ($w = 3$):** Thin Sidon ($B_2$) bases of order $3$ are governed by Pilatte's theorem (`arXiv:2303.09659`), not elementary probabilistic deletion; moreover Type $1'$ leaves $w - 2 = 1$ element ($0$ free labels!) and Lemma R4 Case II needs $2 < w$. Not reachable in 3 days via residue-trap Sidon methods (<5%).
    - **$k = 3$ ($w = 2$):** Completely outside the Sidon residue-trap architecture: any $B_2$ set $X$ satisfies $|X \cap [1, N]| \le \sqrt{N} + O(N^{1/4})$, so $|2X \cap [1, 2N]| \le N/2 + o(N)$ and $X$ can never cover a ray $[t_0, \infty)$ as an order-$2$ basis! Even the truth value at $k = 3$ (yes vs no) is wide open (<2% in 3 days).
- **Strategy & Checker (for $k = 5$ only):** Replace `prop:phase` with an alteration lemma deleting $B_2$-colliding labels and re-covering in extra rounds, and handle $-c \equiv b \pmod Q$ either by relaxing $B_2$ locally on $\{b\}$ (since Remark `rem:sidon` notes $2b + c \notin 3(A \setminus \{b\})$ allows $b + c \in 2(A \setminus \{b\})$!) so $h = b$ works with group size $w - 1 = 3$! Checker: **Lean 4**.
- **Computed Evidence:** Read full `erdos-881/lower-orders-proof.tex` and `erdos-881/lower-orders-notes.md` (lines 1–985 / 1–168).
- **Main Risk & 3-Day Probability:** Combined $k \in \{3, 4, 5\}$ is **~5%** (due to $k=3,4$); $k = 5$ alone is **~25%** (stretch, partial-ledger only).
- **Competition:** Low (`Svyable`'s May 2026 claim had major gaps; `erdos_881` is already closed in `formal-conjectures`).

---

## Summary Table

| Rank | ID | One-line Statement | 3-Day Prob. | Checker |
|---:|---|---|---:|---|
| 1 | `WrittenOnTheWallII/GraphConjecture133` | Connected $G$: $\operatorname{path}(G) \ge \operatorname{rad}(G) + (\mathrm{avg}_v\,l(v))^{cC_4(G)}$ | 30% | Python/SAT + Lean 4 |
| 2 | `WrittenOnTheWallII/GraphConjecture199` | Connected $G$, $n>1$: $\operatorname{tree}(G)-2 \le \kappa(G) \implies$ Hamiltonian path | 25% | Python/SAT + Lean 4 |
| 3 | `WrittenOnTheWallII/GraphConjecture40` | Nontrivial connected $G$: $f(G) \ge \lceil (p(G) + b(G) + 1)/2 \rceil$ | 22% | Python/SAT + Lean 4 |
| 4 | `WrittenOnTheWallII/GraphConjecture189` | Connected $G$, $n>1$: $\max_v \operatorname{distEven}(v) \le 1+\sigma(G) \implies$ Ham. path | 20% | Python/SAT + Lean 4 |
| 5 | `GreensOpenProblems/21` (`fox_kleitman_sharp`) | Sharp constant $\max c(a_1, a_2, a_3) \le 24$ for 3-term non-Rado equations | 20% | Python/SAT + Lean 4 |
| 6 | `Arxiv/2607.08366` (`min_modulus`) | No $n$-subset of $\mathbb{Z}/N\mathbb{Z}$ is valid mod $N$ for $N < 2^n - 2^{\lfloor\log_2 n\rfloor}$ | 18% | Python + Lean 4 |
| 7 | `Mathoverflow/210811` | $\exists \varepsilon > 0$ s.t. every minimally $\varepsilon$-tough graph has a degree-1 vertex | 18% | Python + Lean 4 |
| 8 | `GreensOpenProblems/14` (`green_14_variant_2r2`) | Explicit $r \ge 3$ and 2-colouring of $[1, 2r^2-1]$ witnessing $W(3,r) \ge 2r^2$ | 16% | Python/SAT + Lean 4 |
| 9 | `Kourovka/20_52` | $\forall m > 0$, $\exists$ odd non-abelian $G(m)$ with $\|G(m)\| - k(G(m)) = 16m$ | 15% | Python + Lean 4 |
| 10 | `Erdos #848` | Max $A \subseteq [1,N]$ with $ab+1$ never squarefree is $\{n \equiv 7 \pmod{25}\}$ | 15% | Exact comp. + Lean 4 |
| 11 | `Arxiv/2605.02731` (`DeanCycles`, $k=5$) | Every finite graph with $\delta(G) \ge 5$ has a cycle of length divisible by $5$ | 12% | Python/SAT + Lean 4 |
| 12 | `Erdos #583` | Connected $n$-vertex graph decomposes into $\le \lceil n/2 \rceil$ edge-disjoint paths | 10% | Python/SAT + Lean 4 |
| 13 | `OEIS/108866` | For $n>3$, $\operatorname{num}(-2/n + \sum_{k=1}^n 2^k/k) \equiv 0 \pmod{n^2} \iff n$ prime | 10% | Python + Lean 4 |
| 14 | `Erdos #1160` | If $0 < n \le 2^m$ then $g(n) \le g(2^m)$ | 8% | Python/GAP + Lean 4 |
| 15 | `Erdos #881` ($k = 3, 4, 5$) | Remaining orders $k=3,4,5$ of minimal-basis deletion problem | 5% (25% at $k=5$) | Lean 4 |

---

## Candidates Examined and Rejected

- **`Arxiv/2507.17780/3` (`tx_graffiti_conjecture_3`)** — Already disproved in open `formal-conjectures` PRs `#8632` and `#7661`.
- **`WrittenOnTheWallII/GraphConjecture84`** — Already has open `formal-conjectures` PR `#8494` (`prove conjecture 84`).
- **`Arxiv/2607.08630` (`balister_gyori_schelp_conjecture`)** — Already has open `formal-conjectures` PR `#8758` (`prove balister_gyori_schelp_conjecture`).
- **`Arxiv/2602.02349` (`minimum_surface_box_unique`)** — Already has open `formal-conjectures` PR `#8687` (`disprove minimum_surface_box_unique`).
- **`Erdős #488`** — Already has a Lean-checked finite counterexample linked in open PR `#5297`.
- **`Erdős #506`** — Settled for all $4 \le n \le 393$ by Liyan Wang (`arXiv:2608.19844v1`) and formalized in open PR `#8391`.
- **`OEIS/215926` (`conjecture_1`)** — Proved analytically during scouting that for even $n \ge 2$ we always have $a(n) \in \{1, 2, 3\}$, while for odd $n$ any counterexample $k$ must satisfy $2k - \sigma(k) = 1$ (non-power-of-2 almost-perfect number), hitting a classical open barrier.
- **`OEIS/17666`** — Open PR `#9403` links equivalence to non-existence of odd multiperfect numbers; not resolvable in 3 days.
- **`OEIS/135508`** — Open PR `#8434` has partial results and OEIS notes Nov 2026 Lean proofs for residue classes; general case requires proving $p \nmid x(p-1)$ for all non-twin primes.
- **`OEIS/224` & `OEIS/2326`** — Tested to $10^8$ (`A000224`) / $p,k \le 1000$ (`A002326`); `A002326` is equivalent to no prime $p$ satisfying $p^3 \mid 2^{p-1} - 1$ (deep Wieferich-type open problem).
- **`Erdős #835`** — Heavy competition (`RajveerKapoor`, open PR `#8338` closing $3 \le k \le 15$); full statement requires ruling out $S(p-2, p-1, 2p-2)$ for all primes $p \ge 17$.
- **`Erdős #647`** — Exhaustively verified to $10^{12}$ (and $9.17 \cdot 10^{18}$ conditionally; Lean-checked to $10^9$ in `arXiv:2608.17880`), plus open PR `#4407`; full proof hits smooth-number/divisor-sum barriers.
- **`Erdős #1210`** — Forum comments (Bloom, Sothanaphan, Apr 2026) show the sieve route implies $\pi(x+y) \le \pi(x) + \pi(y) + O(y/(\log y)^2)$ (related to `#855`).
- **`Erdős #617`** — High competition (7 users working in forum, open PR `#7223` certifying $r = 5, 6$); general $\forall r \ge 3$ is hard.
- **`Erdős #475` (Graham's rearrangement conjecture)** — Already proved for all sufficiently large $p$ across 4 papers culminating in Pham–Sauermann (`[PhSa26]`), leaving a large finite gap.
- **`Erdős #939`** — Only $r = 4$ (coprime 4-powerful $A + B = C$) remains open after Cambie ($r=5$) and GPT-5.5 Pro ($r \ge 6$), which is an ABC-quality-$4/3$ Diophantine barrier.
- **`Erdős #1044` (`variants.fixed_degree`)** — Only a variant (`erdos_1044` itself is solved by Quanyu Tang, 2026), and Hausdorff-measure boundary-length optimization for degree $n \ge 3$ is analytic/variational.
- **`Mathoverflow/339137` / `GreensOpenProblems/28`** — Verified up to degree 32 by Gröbner bases (Peter Müller); famous "unfair 0-1 polynomial conjecture" unlikely to yield in 3 days.
- **`Paper/ConjugacyClassSizes` (`S_3`-conjecture)** — Even in June 2026 (`arXiv:2606.22244`) papers only settle `{2,3,5}`-groups; general non-solvable case requires CFSG analysis.
- **`Kourovka/20_37`** — Minimal counterexamples are simple groups without prime-index subgroups (smallest is $A_6$, $|A_6| = 360$, where quick SA on $18 \times 20$ reached $305/360$); full conjecture is deep finite-group theory.
- **`Arxiv/1405.4535/DisjointGolombRulers`** — $I = 1$ is the 1975 Komlós–Sulyok–Szemerédi conjecture, open for 50 years.
- **`Paper/CatchUpConjecture`**, **`Paper/LatinTableau`**, **`Arxiv/2607.05739` (`TanArctanSum`)**, **`Arxiv/2607.06396` (`AlonTarsi`)**, **`Erdős #628`**, **`Erdős #151`**, **`Erdős #850`**, **`Erdős #982`** — Classic or analytic/combinatorial conjectures with long histories or recent partial bounds (`[Ono26]`, SAT to $n=22$ on `#151`, etc.) and low 3-day full-resolution probability.
