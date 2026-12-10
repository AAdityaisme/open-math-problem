# Erdős Problem #881: order 2 settled, higher orders partial

Updated: 2026-12-09

**Correction, 2026-12-09 (evening).** Orders 3 and 4 are not open. Xiao-Hui Yan,
"Infinite deletions from asymptotic bases", arXiv 2612.11282 (submitted
2026-12-07 15:18 UTC), proves a negative answer on paper at every order k ≥ 3.
The two updates below said otherwise and were wrong when written. The Lean
proofs here for k ≥ 5 are independent of that paper and are not first proofs.
The preprint is not peer reviewed or machine-checked.

**Update, 2026-12-09.** Order 5 also has a negative answer: Lean proof in
`lean-five/`, paper proof in `order5-proof.tex`. Orders 3 and 4 are open.
Where the text below says orders 3 to 5 are open, read 3 and 4.

**Update, 2026-12-07.** #881 has a negative answer at every order k ≥ 6:
Lean proof in `lean-lower/`, paper proof in `lower-orders-proof.tex`. It uses
the Guillabert and Camelo method with a B_2 invariant in place of B_5. They
added every order k ≥ 17 on paper the same day, by dilation. Orders 3, 4 and
5 are open. Where the text below says orders 3 to 16 are unsettled, read 3 to 5.

**Correction, 2026-12-06.** Two things below are out of date; the text is
left as written. (1) The k = 2 result is not new: Bruce Lee (GitHub:
BruceLoveLee000) opened formal-conjectures PR #7858 on 2026-11-08 with a Lean
proof of the same statement, also without minimality. The proof here was
found without knowledge of it. (2) #881 as a whole has a negative answer:
Guillabert and Camelo give a counterexample of order 17 with a Lean proof
(github.com/max-otc/crx-erdos-881, rebuilt here at commit 67e128c, standard
axioms only), and formal-conjectures marked #881 disproved on 2026-12-04
(PR #9223). Their set has no repeated sums of up to five elements, so it
falls in case (a) of "what is left" below, and none of the "yes" theorems
here applies to it. Orders 3 to 16 are settled by neither result.

**Status.** #881 is **settled for k = 2: the answer is yes** (section 0).
The k = 2 proof is **machine-checked in Lean 4** (2026-12-02):
`lean/Erdos881Order2.lean` proves it against the formal-conjectures statement
of #881, using only the axioms propext, Classical.choice and Quot.sound. The
formalisation found no gap in section 0.
For k ≥ 3 it is **not resolved**; sections 0d and 6 give sufficient
conditions.

- **k = 2 (Theorem 2, section 0).** Every basis A of order 2 has an infinite
  B ⊆ A with A ∖ B a basis of order 3. Minimality is not needed. The proof is
  a dichotomy on whether some difference occurs infinitely often in A, and
  each half is a few lines.
- **Any k, new (Theorem AP, section 0d).** If for some u ≥ 1 the set A
  contains infinitely many triples a − u, a, a + u, the answer is yes for
  that A at every order k. This covers every A of positive upper Banach
  density.
- **Any k, new (Theorem V, section 0e).** If a finite set Δ of differences
  recurs jointly (infinitely many h ∈ A with h + δ ∈ A for all δ ∈ Δ) and two
  elements of A can each be walked down to A ∪ {0} in k − 1 steps taken from
  Δ, the answer is yes at order k. For k = 2 this is Theorem R. For k = 3 it
  covers, for example, a recurring difference v with two three-term
  progressions of difference v anywhere in A ∪ {0}, and any recurring
  parallelogram x, x + δ, x + δ′, x + δ + δ′.
- **Any k, earlier (section 6).** Theorems X, C, M, T′ and D_k.
- **k = 3 (Theorems R3 and U, sections 6e′ and 6e″).** The answer is yes if
  only finitely many differences recur in A and at least one does (R3), and
  if A has an infinite set K whose pair sums all have a second representation
  and whose pairwise differences do not recur (U).

What is left for k = 3 (section 6f): (a) no difference recurs and every
infinite subset of A contains an infinite subset whose pair sums are uniquely
represented (Sidon-type bases); (b) infinitely many differences recur but
none of the theorems above applies. I found no counterexample and no proof
there. An earlier computer search that looked like evidence against
counterexamples turned out to fail for a local reason and says nothing about
large sets (section 6f, corrected 2026-11-28). Section 6g (new) turns the
question around: it gives the exact shape of a single-element obstruction
(Proposition S), shows that digit sets and periodic or symmetric designs
cannot produce it, and records complete searches of finite analogues. None of
this settles k = 3.

Everything here is unrefereed. Sections 3 to 5a are the earlier route to
k = 2 (through complete sum-free sets). Theorem 2 supersedes them. They are
kept because section 6 uses some of the intermediate results.

---

## 0. Order 2 is settled; a progression criterion for every order

Convention: 0 ∈ A, A′ = A ∖ {0}, and hX is the set of sums of at most h
elements of X (section 1 explains why this loses nothing). "A is a basis of
order k" means kA ⊇ [N₀, ∞).

Say that n is *blocked* by B at order h if every multiset of at most h
elements of A′ with sum n meets B. Since summands are at most n, only
D := B ∩ [1, n] matters.

### 0a. Theorem R (a difference that recurs)

**Theorem R.** Let 2A ⊇ [N₀, ∞). Suppose some u ≥ 1 has infinitely many
t ∈ A′ with t − u ∈ A′. Then there is an infinite B ⊆ A′ with
3(A ∖ B) ⊇ [N₀, ∞).

*Proof.* Put G = {t ∈ A′ : t − u ∈ A′} and H = G − u, both infinite. Choose
B = {b₁ < b₂ < …} ⊆ H with
- b_{i+1} − b_i > u, so that no b_i + u lies in B, and
- |G ∩ [1, b_j − N₀]| > 2j + j(j+1)/2 for every j.

Let n ≥ N₀ be blocked at order 3, and let D = B ∩ [1, n] have j elements. If
j = 0, a representation n = x + y has both summands below b₁, a
contradiction. So j ≥ 1 and n ≥ b_j.

Take t ∈ G with t ≤ n − N₀ and t ∉ D. Then n − t = x + y with x, y ∈ A, and
n = t + x + y is blocked, so one of x, y is in D; say x = b_i. Now

  n = (t − u) + (b_i + u) + y,

and t − u, b_i + u ∈ A′ with b_i + u ∉ B. This is blocked too, so t − u ∈ D
or y ∈ D. In the first case t ∈ D + u. In the second t = n − b_i − b_l.

Hence G ∩ [1, n − N₀] ⊆ D ∪ (D + u) ∪ (n − D − D), which has at most
2j + j(j+1)/2 elements. But n ≥ b_j gives
|G ∩ [1, n − N₀]| ≥ |G ∩ [1, b_j − N₀]| > 2j + j(j+1)/2. ∎

### 0b. Theorem G (no difference recurs)

**Theorem G.** Let 2A ⊇ [N₀, ∞). Suppose every u ≥ 1 has only finitely many
a ∈ A′ with a + u ∈ A′ (equivalently, the gaps of A tend to infinity). Then
every sufficiently sparse infinite B ⊆ A′ has 3(A ∖ B) ⊇ [N₀, ∞).

*Proof.* For Y ≥ 1 let X(Y) ≥ 1 be such that two distinct elements of A′, the
smaller at least X(Y), differ by more than Y; take X nondecreasing. For
j ≥ 1 define
- Y_j with |A′ ∩ [1, Y_j]| = 2j + 1, and Z_j = X(Y_j) + Y_j;
- Y′_j least with |A′ ∩ (Z_j, Y′_j]| ≥ 2j, and W_j = X(Y′_j) + Y′_j.

Choose b₁ < b₂ < … in A′ with b_j ≥ Y′_j + N₀ and b_j − b_{j−1} ≥ W_j
(b₀ = 0).

Let n ≥ N₀ be blocked, D = B ∩ [1, n] = {b₁, …, b_j}. As before j ≥ 1. Put
m_i = n − b_i ≥ 0.

*Claim 1.* Every s ∈ A′ ∖ D with s ≤ n − N₀ has an index i ≤ j with
m_i − s ∈ A. Indeed n − s = x + y with x, y ∈ A, the representation
n = s + x + y is blocked, so one of x, y is some b_i, and the other is
m_i − s.

*Claim 2.* If s ≠ s′ in A′ ∩ [1, Y] have the same index i, then
m_i < X(Y) + Y. Indeed m_i − s and m_i − s′ are distinct elements of A less
than Y apart, so the smaller one is below X(Y).

*Step 1.* All 2j + 1 elements of A′ ∩ [1, Y_j] are at most n − N₀, and at
least j + 1 are outside D. Two of them share an index i, so m_i < Z_j. For
i < j we have m_i ≥ b_j − b_{j−1} ≥ W_j ≥ Z_j. So i = j and m_j < Z_j.

*Step 2.* At least j elements s of A′ ∩ (Z_j, Y′_j] are outside D, and all
are at most n − N₀. Each has s > m_j, so its index is below j. If j = 1 there
is no such index. If j ≥ 2, two of them share an index i < j, so
m_i < W_j by Claim 2, against m_i ≥ b_j − b_{j−1} ≥ W_j. ∎

### 0c. Theorem 2 (#881 for k = 2)

**Theorem 2.** If 0 ∈ A and 2A ⊇ [N₀, ∞), there is an infinite B ⊆ A with
3(A ∖ B) ⊇ [N₀, ∞). In particular the answer to #881 is yes for k = 2.

*Proof.* Either some difference u ≥ 1 occurs infinitely often in A′
(Theorem R) or none does (Theorem G). ∎

Remarks.
- Neither half uses minimality, sum-freeness or any density hypothesis.
- Both proofs go through verbatim for "exactly two" and "exactly three"
  positive summands (A without 0).
- The 2026-05-03 forum claim "no for every k ≥ 2" (section 1), which I have
  not read, cannot be right at k = 2 if Theorem 2 is.
- Check: `thmR.py` builds B as in Theorem R, as densely as the proof allows,
  for six complete sum-free sets up to 60 000. Two of them are the
  Calkin–Finch sets {1, 3, 8, 20, 26, …} and {2, 15, 16, 23, 27, …}, which
  are not known to be periodic (no period up to 10⁶ in my run). B had 79 to
  209 elements, and no n ≥ N₀ was missed by 3(A ∖ B).

### 0d. Theorem AP (a three-term progression that recurs; any k)

**Theorem AP.** Let kA ⊇ [N₀, ∞), k ≥ 1. Suppose some u ≥ 1 has infinitely
many a with a − u, a, a + u ∈ A′. Then there is an infinite B ⊆ A′ with
(k+1)(A ∖ B) ⊇ [N₀ + t₀, ∞) for a fixed t₀.

*Proof.* Let t₀ be the least such middle element a. Let B consist of middle
elements b₁ < b₂ < … with b₁ > t₀ + u and b_{i+1} − b_i > 2u. Then
b ± u ∈ A′ ∖ B for every b ∈ B, and t₀, t₀ − u ∈ A′ ∖ B.

Take n ≥ N₀ + t₀ and a representation n − t₀ = y₁ + … + y_k with y_i ∈ A.
Let β₁, …, β_d be the y_i that lie in B, with multiplicity.
- Pair them up as far as possible, and replace each pair (β, β′) by
  (β + u, β′ − u). The sum is unchanged and the new summands are in A′ ∖ B.
- If d is odd, one β is left over. Replace (t₀, β) by (t₀ − u, β + u).

The result is a representation of n by at most k + 1 elements of A ∖ B. ∎

**Corollary AP1.** If A has positive upper Banach density, the answer is yes
for every k. (By Szemerédi's theorem in Furstenberg's form, some u has
A ∩ (A − u) ∩ (A − 2u) of positive upper Banach density.) This contains
Theorem X.

The same proof gives a more general statement.

**Theorem AP′ (pair-good sets with an anchor).** Suppose an infinite B ⊆ A′
and an element t₀ ∈ A′ ∖ B satisfy: b + b′ ∈ 2(A ∖ B) for all b, b′ ∈ B
(b = b′ included), and t₀ + b ∈ 2(A ∖ B) for all b ∈ B. Then
(k+1)(A ∖ B) ⊇ [N₀ + t₀, ∞) for every k with kA ⊇ [N₀, ∞).

### 0e. Theorem V (telescoping donors; any k)

Let Δ be a finite set of positive integers and
H_Δ := {h ∈ A′ : h + δ ∈ A for every δ ∈ Δ}. Call t ∈ A a *Δ-donor* if there
is a chain t = τ₀ > τ₁ > … > τ_{k−1} ≥ 0 of elements of A with every step
τ_{i−1} − τ_i in Δ.

**Theorem V.** Let kA ⊇ [N₀, ∞), k ≥ 2. If H_Δ is infinite and there are two
Δ-donors t ≠ t′, then there is an infinite B ⊆ H_Δ with
(k+1)(A ∖ B) ⊇ [T + N₀, ∞), T = max(t, t′).

*Proof.* Let g = max Δ. Choose B = {b₁ < b₂ < …} ⊆ H_Δ with b₁ > T + g and
b_{i+1} > (k+1) b_i. Then B has gaps larger than g, B contains no chain
element, and two different multisets of k elements of B have sums that
differ by at least b₁ > |t − t′|.

Let n ≥ T + N₀ and take a representation n − t = y₁ + … + y_k with y_i ∈ A.
Let y₁, …, y_d be the summands in B. If d ≤ k − 1, then

  n = τ_d + Σ_{i ≤ d} (y_i + (τ_{i−1} − τ_i)) + Σ_{i > d} y_i,

because the steps telescope to τ₀ − τ_d = t − τ_d. This has at most k + 1
summands. None is in B: τ_d ≤ T < b₁; each y_i + δ with y_i ∈ B, δ ∈ Δ is in
A and lies strictly between y_i and the next element of B; the other y_i are
not in B. So n ∈ (k+1)(A ∖ B) unless d = k, that is, n − t is a sum of k
elements of B. The same holds for t′. Both cannot happen, since then two
multisets of k elements of B would have sums differing by t′ − t ≠ 0. ∎

*Remarks.*
- A single donor with one more step (a chain of k steps) needs no second
  donor: then d = k is rewritten as well.
- k = 2, Δ = {u}: H_Δ infinite means u recurs, and every h + u with h ∈ H_Δ
  is a donor. This is Theorem R, with a shorter proof and no counting
  condition on B.
- k = 3, Δ = {v}: the hypothesis is that v recurs and A ∪ {0} contains two
  three-term progressions with difference v (one four-term progression is
  enough). Theorem AP needs infinitely many such progressions, but then
  covers every k.
- Cubes: if A contains infinitely many translates of
  {Σ_{i∈I} δ_i : I ⊆ {1, …, k−1}}, take Δ = {δ₁, …, δ_{k−1}}, the bottom
  corners as H_Δ and the top corners as donors. For k = 3 this is a recurring
  parallelogram x, x + δ, x + δ′, x + δ + δ′.
- Check (`thmV.py`, numpy): on the binary positional basis of order 3 up to
  2²¹ with Δ = {1, 8}, deleting 5 elements as in the proof, or all 31
  elements of H_Δ with gaps larger than 8, loses 19 813 resp. 332 378
  integers at order 3 and none at order 4.

The proof is an instance of a general rule: n ∈ (k+1)(A ∖ B) as soon as some
t ∈ A ∖ B and some representation n − t = Σμ + Σρ (μ the summands in B) have
t + Σμ equal to a sum of at most |μ| + 1 elements of A ∖ B.

---

## 1. Choice of problem

I read all 420 open problems on erdosproblems.com that have no forum proof
claim (`teorth/erdosproblems`, pulled 2026-11-26). I was looking for a
qualitative yes/no question where an elementary method might work. I passed
on #430, #885, #893, #1056, #197, #1146 and #1192, among others. For #1192 I
checked numerically that positional bases fail.

**#881** is listed as open (last status change 2025-08-31). A forum post from
2026-05-03 claims an entirely GPT-generated answer: "yes for k = 1, no for
every k ≥ 2". A follow-up reported major gaps in it, and I could not read it
(Overleaf, JS-only). I have not seen the post's construction and have not
read any later solution. Theorem 2 (section 0) proves "yes" for k = 2, so
that claim cannot hold at k = 2.

> Let A ⊂ ℕ be an additive basis of order k which is minimal, in the sense that
> if B ⊂ A is any infinite set then A \ B is not a basis of order k. Must there
> exist an infinite B ⊂ A such that A \ B is a basis of order k + 1?  — [Er98]

Formal statement: `FormalConjectures/ErdosProblems/881.lean`. It uses
`Set.IsAsymptoticAddBasisOfOrder`: cofinitely many n are sums of *exactly* k
elements of A, and A need not contain 0. **Convention here: 0 ∈ A**, so
"exactly k" and "at most k" agree. The answer for k = 1 is trivially yes.

**The convention loses nothing.** Let s = min A and A* := A − s, so 0 ∈ A*. A
sum of exactly h elements of A equals hs plus a sum of exactly h elements of
A*. So A is an exact basis of order h iff A* is, and the same holds for
A ∖ B and A* ∖ (B − s). It is enough to treat B ∌ s, since adding one element
to B changes nothing about being infinite or a basis. So #881 for A is #881
for A*. For a set containing 0, "exactly h" and "at most h" coincide.

**Notation.**
- hX is the set of sums of at most h elements of X.
- r_A(m) is the number of unordered pairs {u, v} ⊆ A with u + v = m.
- F(D) := ℕ \ 3(A \ D) is the set of failures after deleting D.
- b is *free over D* if F(D ∪ {b}) = F(D).
- A *witness* for b over D is an n ∈ F(D ∪ {b}) \ F(D). Every 3-term
  representation of n then meets D ∪ {b}, and n ≥ b.

## 2. Lemma R (greedy reduction; any k)

Suppose F(∅) is finite and the following holds. For every finite D, built by
repeatedly adding free elements starting from ∅, arbitrarily large elements
are free over D. Then some infinite B has A \ B a basis of order k + 1.

*Proof.* Pick b₁ < b₂ < … with b_{i+1} free over {b₁,…,b_i}. Then
F({b₁,…,b_i}) = F(∅) for every i. A representation of n uses only summands
≤ n. So n ∈ F(B) iff n ∈ F({b_i ≤ n}) = F(∅). ∎

So a counterexample has a finite D at which all but finitely many elements
have witnesses over D.

## 3. Theorem A (k = 2, D = ∅)

**Theorem A.** If 0 ∈ A and A + A ⊇ [N₀, ∞), then infinitely many b ∈ A are
free over ∅.

*Proof.* Suppose every b ≥ β has a witness n_b. Put C_b := n_b − b and
β₁ := max(β, N₀, 1). Write A_b := A \ {b}.

- **(P1)** For b ≥ β₁, t ∈ A_b and t ≤ n_b − N₀, we have C_b − t ∈ A. Hence
  A ∩ (C_b, n_b − N₀] ⊆ {b}.
  Indeed n_b − t ∈ 2A. A representation avoiding b would put n_b in 3A_b, so
  b is one of the summands, and the other is C_b − t.
- **(P2)** For b ≥ β₁, y ∈ A_b, y ≤ C_b and y ≠ C_b − b, we have
  b + y ∉ A_b + A_b.
  Otherwise (C_b − y) + z + w = n_b, and C_b − y lies in A_b by (P1).
- **(P3)** C_b → ∞. A smaller element would otherwise lie in the gap from
  (P1) of a larger one.
- **A is not Sidon.** A ∩ [0, X] has at least √(2X) − O(1) elements
  (counting sums). Sidon sets in [0, X] have at most √X + O(X^{1/4}) elements
  (Erdős–Turán). This gives f − f′ = g − g′ in A with f ≠ f′, g′ ≠ f′,
  f′ ≠ 0. There are at least two distinct nonzero choices of f′. Let M be the
  largest of the four.
- **Main step.** Take x ≥ β₁ with x > M and C := C_x ≥ 4M + 2N₀ + β₁, and
  pick f′ with C − f′ ≠ x. By (P1), C, C − f′ and C − g′ lie in A. Put
  e := C − f′.
  - *C_e = C.* If C_e ≥ f′ and C_e ≠ C, then (P2) gives C = e + f′ ∉ A_e + A_e.
    But C = C + 0. If C_e < f′, then (P1) for e empties A ∩ (M, C − M − N₀].
    That contradicts A + A ⊇ [N₀, ∞).
  - Now (P2) for e with y = f gives e + f ∉ A_e + A_e. But
    e + f = (C − g′) + g. ∎

## 4. Theorem B (k = 2): a sufficient condition for "yes"

**Theorem B.** Let 0 ∈ A and A + A ⊇ [N₀, ∞). Suppose there is an infinite
H ⊆ A \ {0} such that:
- (i) each h ∈ H is a sum p_h + q_h with p_h, q_h ∈ A \ {0, h};
- (ii) r_A(h + h′) ≥ 2 for all h, h′ ∈ H, including h = h′.

Then there is an infinite B ⊆ H such that A \ B is an asymptotic basis of
order 3.

*Proof.*

*Choosing B.* Join h to each of p_h, q_h that lies in H. Every vertex then
has at most two neighbours below it. Colour H greedily in increasing order;
three colours suffice. So some colour class I is infinite, and
{p_h, q_h} ∩ I = ∅ for every h ∈ I. Let B = {b₁ < b₂ < …} ⊆ I with
b_{j+1} > 2b_j. Then no part p_b, q_b lies in B. Also all sums b_i + b_j
(i ≤ j) are distinct: b_k + b_l with l > j exceeds 2b_{l−1} ≥ b_i + b_j.

*Checking a large n.* Since n ∈ 2A, take a representation n = u + v.
- If u, v ∉ B, then n = u + v + 0.
- If u = b ∈ B and v ∉ B, then n = p_b + q_b + v.
- Otherwise every representation of n has both summands in B, so
  n = b_i + b_j. By (ii) there is a second representation, and it must also
  lie in B × B. That contradicts the distinctness of sums in B.

So n ∈ 3(A \ B). ∎

**Corollary B1.** Suppose some s ∈ A \ {0} has infinitely many a ∈ A with
a − s, a + s ∈ A. Then the answer for A is yes.

*Proof.* Take H = {a : a ± s ∈ A, a > 2s}.
- (i): a = s + (a − s).
- (ii) for h ≤ h′: h + h′ = (h − s) + (h′ + s), a pair different from
  {h, h′}. ∎

Corollary B1 covers, for example, every basis that contains an infinite
arithmetic progression whose difference lies in A. It also covers the digit
basis {base-9 digits in {0,1,2}} ∪ {base-9 digits in {0,3,6}}. Theorem B
does not cover sum-free bases (such as the odd numbers together with 0) or
bases in which almost all pairwise sums are uniquely represented.

## 5. Theorem D: "yes" for k = 2 outside the complete sum-free case

Write A′ = A ∖ {0} and S = A ∩ (A′ + A′): the elements of A that are sums of
two positive elements of A ("splittable" elements).

**Theorem D.** Let 0 ∈ A and A + A ⊇ [N₀, ∞). If S is infinite, there is an
infinite B ⊆ A such that A ∖ B is an asymptotic basis of order 3.

Call a pair b < b′ *good* if b + b′ has a representation as a sum of at most
three elements of A ∖ {b, b′}, and an element b *loop-good* if 2b has one in
A ∖ {b}.

**Lemma 1 (loops).** At most one b ≥ N₀ with A ∩ (0, b) ≠ ∅ fails to be
loop-good.

*Proof.* Suppose b < b′ both fail, and fix y ∈ A with 0 < y < b. For a failing
b and t ∈ A ∖ {b} with t ≤ 2b − N₀, every 2-representation of 2b − t uses b
(otherwise 2b ∈ 3(A ∖ {b})), so b − t ∈ A. Apply this to b at t = y, then to
b′ at t = b − y: y + b′ − b ∈ A. Apply it to b′ at t = y: b′ − y ∈ A. Now
2b′ = (b′ − y) + (y + b′ − b) + b, and none of the three summands is b′.
That contradicts b′ failing. ∎

**Lemma 2 (no infinite bad set).** There is no infinite J ⊆ [N₀, ∞) in which
every pair is bad.

*Proof.* Pass to b₁ < b_j < b_l < b_m in J with b_j > 3b₁ + N₀ + 1,
b_l > 2b_j and b_m > b_l + b_j. For a bad pair b < b′ with n = b + b′:
- (i) if t ∈ A and b < t < b′, then b′ − t ∈ A. (n − t ∈ 2A, and each of its
  2-representations meets {b, b′}; b − t < 0.)
- (ii) if y ∈ A and b < y < b′ − b, then r_A(b + y) = 1. (By (i),
  b′ − y ∈ A ∖ {b, b′}. If b + y = z + w with z, w ∉ {b, b′}, then
  n = z + w + (b′ − y). Since b + y < b′, every 2-representation of b + y
  contains b.)

A meets (b₁, 2b₁ + N₀ + 1], because a basis of order 2 has no gap
(x, 2x + N₀ + 1] with x ≥ N₀. That interval lies inside (b₁, b_j − b₁). Pick
t there.
- (i) for (b₁, b_j) gives b_j − t ∈ A ∩ (b₁, b_j).
- (i) for (b₁, b_l) then gives y := t + b_l − b_j ∈ A.
- (ii) for (b_j, b_m) applies, since b_j < y < b_m − b_j, so r_A(b_j + y) = 1.

But b_j + y = t + b_l is a second representation. ∎

**Lemma 3 (free sets).** Let H be infinite. Suppose each element h has a
finite set F₁(h) and each pair p ⊆ H has a finite set F₂(p), all of size at
most c. Then some infinite H′ ⊆ H is *free*: F₁(h) ∩ H′ ⊆ {h} and
F₂(p) ∩ H′ ⊆ p.

*Proof.* Infinite Ramsey on pairs and on triples, colouring by which members
lie in which image. A homogeneous colour other than "free" would make some
F(·) infinite, or larger than c. ∎

*Proof of Theorem D.* Let S₀ be S ∩ [N₀, ∞) without the possible
loop-bad element.
- Colour the pairs of S₀ good or bad. By Ramsey and Lemma 2, some infinite
  H ⊆ S₀ has all pairs good.
- Assign the finite sets.
  - Each h ∈ H: a split p_h + q_h, together with the summands of a short
    representation of 2h avoiding h. This is F₁(h).
  - Each pair p: the summands of a short representation of the pair sum
    avoiding p. This is F₂(p).
- Lemma 3 gives a free infinite B ⊆ H.

Take n ≥ N₀ and a 2-representation n = u + v.
- If u, v ∉ B, then n = u + v + 0.
- If exactly u = b ∈ B, then n = p_b + q_b + v. Freeness gives p_b, q_b ∉ B.
- If u, v ∈ B, use the stored representation of u + v (or of 2u). By freeness
  it avoids B.

So 3(A ∖ B) ⊇ [N₀, ∞). ∎

Checked numerically by `thmd.py` (a greedy version of the
proof). On the base-4, base-9 and random bases up to X = 20 000, it gives B
with 6 to 9 elements and loses nothing from 3A.

**Corollary D1.** If infinitely many elements of A are sums of two positive
elements of A, the answer for A at k = 2 is yes. This supersedes Theorem B and
Conjecture C (section 4 and the old section 5).

### 5a. The remaining case: complete sum-free bases

If S is finite, then P := A′ satisfies P ∩ 2P ⊆ [0, K] and P ∪ 2P ⊇ [N₀, ∞).
So P is a complete sum-free set, and P is determined by its initial segment
(n ∈ P iff n is not a sum of two smaller elements of P). The motivating
example is A = {0} ∪ odd numbers. Every such A is automatically minimal in
Erdős's sense: removing an infinite B ⊆ P leaves each b ∈ B with only the
representation b + 0.

Proved facts in this case:

**Lemma X1 (all large elements are free).** There is β such that no b ≥ β
has a witness over ∅.

*Proof.* Let n be a witness for b, with C = n − b.
- (P1) at t = 0 gives C ∈ A.
- If C is large, (P1) at the smallest element t of P (t ≠ b) gives C − t ∈ P.
  So C ∈ P ∩ 2P, which forces C ≤ K. Hence C is bounded, say C ≤ C₀.
- (P1) also gives A ∩ (C, b + C − N₀] ⊆ {b}.
- A basis of order 2 has no gap (x, y] with x ≥ N₀ and y > 2x + 1: numbers
  in (2x, y] would have no representation.
- So b ≤ 2C₀ + 2. ∎

**Theorem X (bounded gaps; any k).** Let 0 ∈ A, kA ⊇ [N₀, ∞), and suppose
the gaps of A are bounded: every interval (y, y + G] with y ≥ Y₀ meets A.
Then the answer for A is yes. In fact any B ⊆ A with b₁ large and
b_{i+1} > 2bᵢ makes A ∖ B a basis of order k + 1.

*Proof.*

*Single elements.* Suppose n is a witness for b at order k + 1. Take
t ∈ A ∖ {b} with n − b < t ≤ n − N₀. Then n − t ∈ kA, and every k-term
representation of n − t has summands < b, so none of them is b. That puts
n in (k+1)(A ∖ {b}), a contradiction. Hence A ∩ (n − b, n − N₀] ⊆ {b}, a gap of
length b − N₀ − 1, so b ≤ 2G + N₀ + 1.

*Sets.* Let n be large with n ∉ (k+1)(A ∖ B). Let Q ⊆ B ∩ [0, n] be minimal
such that every representation of n by at most k + 1 elements meets Q, and
set q₁ = min Q.
- By the single-element step, |Q| ≥ 2. Lacunarity then gives n ≥ q₂ > 2q₁.
- Let t ∈ A ∖ Q with n − q₁ < t ≤ n − N₀. Then n − t ∈ kA, with all summands
  < q₁, so none lies in Q. Adding t gives a representation avoiding Q, a
  contradiction. So A ∩ (n − q₁, n − N₀] ⊆ Q.
- That window lies in (n/2, n], which holds at most one element of B. But it
  has length q₁ − N₀ ≥ b₁ − N₀ > 2G + 2, so it contains two elements of A. ∎

Theorem X is weak in isolation, since bounded gaps force positive density.
Its role here is to close the periodic part of the complete sum-free case.

Every eventually periodic P has bounded gaps, so Theorem X covers all
periodic complete sum-free bases (and needs only Theorem A, not Lemma X1). On three such sets (periods 40, 8 and 21,
up to 30 000), 150 lacunary choices of B lost nothing.

Further facts used in the analysis:
- **No 3-representation contains a 2-representation summand.** If
  n = b + w with b, w ∈ P, no 3-representation of n contains b or w.
- **Counting.** If D blocks n, then R(n) ≤ |D| and
  Σ_{q∈D} R(n − q) ≥ (π(n) − 3|D|)/2. Here R(m) = #{unordered pairs from P
  summing to m} and π(n) = |P ∩ [0, n]|.
- **Window structure.** A blocked n has P ∩ (n − q₁, n − N′] ⊆ Q. Also, the
  part of P in (n − q₂, n − q₁) lies inside the reflection of P ∩ (0, q₂ − q₁)
  about n − q₁.

**What a blocked n looks like.** Let M be such that, for n ≥ M, n ∈ P iff
n ∉ P + P. Say Q ⊆ P *blocks* n if every representation of n by at most three
elements of P meets Q. Put T = P ∖ Q, R(x) = #{unordered pairs from P with
sum x} and S_m = {t ∈ P : m − t ∈ P}.

**Proposition N.** Let Q block n, with |Q| = j.
- (a) For every t ∈ T with M ≤ t ≤ n − M, either n − t ∈ Q, or n − t ∉ P and
  every pair from P with sum n − t meets Q. In the second case R(n − t) ≤ j.
- (b) (*Dead centres.*) If q ∈ Q and n − q ∈ P, no t ≥ M has n − q − t ∈ P.
  So T ∩ [M, n − M] ⊆ (n − Q) ∪ ⋃ S_{n−q}, the union over q ∈ Q with
  n − q ∉ P ∪ {0}.
- (c) (*Star.*) If t ≠ t′ lie in T, both n − q − t and n − q − t′ lie in P,
  and n − q − t′ ∉ Q, then q + t′ − t ∉ P ∖ Q.

*Proof.* (a) n − t ∈ T would give n = t + (n − t), and a pair from T with sum
n − t would give a 3-representation. A non-member ≥ M is a sum of two
elements. Distinct pairs with the same sum are disjoint, so at most j of them
meet Q. (b) n − q = t + (n − q − t) would put the element n − q ≥ M in P + P.
(c) n − t = (n − q − t′) + (q + t′ − t) would be a pair avoiding Q. ∎

So a blocked n has a small set Q such that the whole reflection n − T
consists of numbers with at most j representations, all through Q.

**Theorem P2 (pairs never block).** There is d₀ = d₀(P) such that no
two-element set {d < b} ⊆ P with d ≥ d₀ blocks any n. No growth condition
on b is needed.

*Proof.* Put κ = 11 + 3|P ∩ [1, M)|. Fix Y with |P ∩ [M, Y]| ≥ κ, and take
d₀ so large that Lemma X1 applies and P has four elements in (Y, d₀ − M].
(A basis of order 2 has an element in every (x, 2x + 1], x ≥ M.) Let
Q = {d, b} block n. If n < b only d matters, which Lemma X1 excludes; so
n ≥ b. Two remarks are used throughout. First, by (a) and (b), each
t ∈ T ∩ [M, n − M] is n − d, n − b, or lies in S_m for a *live* centre
m ∈ {n − d, n − b}, m ∉ P ∪ {0}. Second, if m is a live centre, s ∈ S_m and
s ≥ M, then m + s is not a sum a + a′ with a ∈ S_m or a′ ∈ S_m: if
a′ ∈ S_m then a = (m − a′) + s ≥ M would be an element of P in P + P.

*Case n = b.* The centre m = b − d is not in P, since b ∉ P + P. So
P ∩ [max(m, M), b − M] ⊆ {d} and P ∩ [M, m) ∖ {d} ⊆ S_m. If m ≤ Y this
leaves no element in (Y, d − M], a contradiction. If m > Y, take
s ∈ P ∩ [M, Y]. Then s ∈ S_m and m < m + s ≤ b − M. If m + s ∈ P then
m + s = d. Otherwise m + s = a + a′ with a ≤ a′ outside S_m. If a ≥ M both
equal d. If a < M then a′ > m, so a′ = d. That allows at most
2 + |P ∩ [1, M)| < κ values of s, a contradiction.

For n > b, n is not in P (else n ∈ Q), so n is a sum of two elements and
that pair meets Q: at least one of n − d, n − b is in P.

*Case n > b, both n − d and n − b in P.* No centre is live, so
P ∩ [M, n − M] ⊆ {n − d, n − b, d, b}, contradicting |P ∩ [M, Y]| ≥ κ.

*Case n > b, exactly one of them in P.* Let m be the live centre and E the
set consisting of d, b and the dead centre; |E| = 3. Then
P ∩ [max(m, M), n − M] ⊆ E and P ∩ [M, m) ⊆ S_m ∪ E. If m ≤ Y this leaves
at most three elements in (Y, d₀ − M]. If m > Y, take s ∈ P ∩ [M, Y] ∖ E, so
s ∈ S_m and m + s ≤ n − M. Either m + s ∈ E, or m + s = a + a′ with a, a′
outside S_m: then a, a′ ∈ E, or a < M and a′ ∈ E. That allows at most
3 + 6 + 3|P ∩ [1, M)| = κ − 2 values of s, while at least κ − 1 elements s
are available. ∎

`p2check.py` tests this on five seed sets, for all pairs d < b ≤ 260 and
n ≤ 1400: a pair of elements that are not blockers on their own blocks some
n only when d ≤ 17.

Three-element sets can block when they are clustered: in
P = {3, 4, 5, 11, 12, 13, …} (seed ∅, M = 3) the set {11, 12, 13} blocks
16, 17 and 18. So Theorem P2 does not extend to triples without a spacing
condition.

**Corollary (conditional answer for k = 2).** If P has bounded gaps, Theorem X
gives "yes". Every eventually periodic P has bounded gaps. So #881 holds
for k = 2 for every basis of order 2, provided every complete sum-free set
(in the sense above, finitely many Schur triples allowed) has bounded gaps.

**Census.** `seeds.py` runs every seed S ⊆ [1, M) and tests for an exact
period on [N/3, N]. For all 2047 seeds with M ≤ 11 (423 of
them sum-free), run to N = 120 000, the set is eventually periodic. The
longest period is 179 (seed {3, 7, 10}, M = 11), the latest onset of
periodicity is 49, and no gap exceeds 2M − 1. Results are in
`seeds-M11-N120000.tsv` (columns: M, seed, sum-free flag, period, onset,
largest gap). Larger thresholds behave less tamely: the M = 13 seed below
only becomes periodic at 95787.

**Statements I tested and had to drop.**
- *Gaps are at most 2M − 1.* True for every seed with M ≤ 12 up to 3000, and
  sharp for the empty seed. False in general: the seed
  {1, 2, 7, 8, 10, 11, 12} (M = 13) has a gap of 28 after 2008 and of 32
  after 18476. That set is periodic from 95787 on, with period 2039.
- *Every large non-member has many representations.* False. With the seed
  {3} at M = 8, P is {2, 3 mod 6} from 26 on, plus 3, 8, 9, 10, 14, 15, 21,
  and every x ≡ 1 (mod 6) has the single representation 10 + (x − 10). In
  the period-2039 set above about 3% of non-members have at most two
  representations.
- *If every representation of x passes through q, then x ≤ 2q, once q is
  large.* False: in the period-2039 set, 66486 = 18593 + 47893 is the only
  representation.
- *SAT evidence.* I had treated SAT runs over "all sum-free complete
  configurations on [1, n]" as broad evidence that sets Q with ratios ≥ 2
  and min Q ≥ 2M never block (checked for M ≤ 14, n ≤ 170). A configuration
  is determined by its seed below M, so those runs only cover the few dozen
  sets with M ≤ 14, most of them periodic with a small period. The statement
  is still unrefuted, but the evidence is thin.

**Open.** The only bases of order 2 not covered are {0} ∪ P with P a complete
sum-free set that has unbounded gaps (so aperiodic) and fails Theorems T′, M
and C (section 6). In such a P:
- for some fixed j there are infinitely many n with sets Q_n of size j as in
  Proposition N;
- past some finite stage, every element b that can still be deleted has
  about π(b) partners u for which b + u has no pair outside the deleted set.

I do not know whether any complete sum-free set with unbounded gaps exists,
and I could not prove that none does. That is the whole remaining gap for
k = 2.

## 6. Any k

Throughout, 0 ∈ A and kA ⊇ [N₀, ∞). Write r_h(n) for the number of
multisets of h elements of A (0 allowed) with sum n, and A(x) := |A ∩ [0, x]|.

### 6a. Theorem M (many disjoint representations)

A *representation* of n is a multiset of at most k + 1 positive elements of A
with sum n. Let τ(n) be the least size of a set of positive elements of A
meeting every representation of n, and ν(n) the largest number of pairwise
disjoint representations. Then ν(n) ≤ τ(n) ≤ (k + 1) ν(n).

**Theorem M.** If B ⊆ A ∖ {0} has |B ∩ [1, n]| < τ(n) for all n ≥ N, then
(k+1)(A ∖ B) ⊇ [N, ∞). Hence if τ(n) → ∞ (equivalently ν(n) → ∞), the
answer for A is yes: take b_i > max{n : τ(n) ≤ i}.

*Proof.* If n ≥ N is not in (k+1)(A ∖ B), then B ∩ [1, n] meets every
representation of n. ∎

Since a set of j elements meets at most j · max_q r_k(n − q) representations,
τ(n) ≥ r_{k+1}(n) / max_q r_k(n − q). So Theorem M also covers the bases of
Corollary T below. It is not implied by Theorem T′: it asks nothing of
individual elements.

For k = 2 and A = {0} ∪ P (section 5a) it gives: *if R(x) → ∞ as x → ∞
through non-members of P, the answer is yes.* Indeed, fix j. For large n
either more than j elements t ∈ P have n − t ∉ P, and each such n − t has
more than j disjoint pairs, so no j-set meets all representations through
t; or all but j elements t ≤ n/2 of P have n − t ∈ P, which gives many
disjoint 2-representations. The hypothesis fails for some periodic P
(section 5a), which Theorem X covers.

### 6b. Theorem C (one element at a time)

For a finite D ⊆ A ∖ {0} let E(D) be the set of n ≥ N₀ that are not sums of
k elements of A ∖ D. A ∖ D is still a basis of order k exactly when E(D) is
finite.

**Theorem C.** Let B = {b₁ < b₂ < …} ⊆ A ∖ {0} and D_i = {b₁, …, b_i}. If

  |E(D_i) ∩ [N₀, n]| < A(n − N₀) − i  for every i ≥ 1 and b_i ≤ n < b_{i+1},

then every n ≥ N₀ lies in (k+1)(A ∖ B). In particular this holds when each
E(D_i) is finite with |E(D_i)| < A(b_i − N₀) − i.

*Proof.* Let n ≥ N₀ and i = |B ∩ [1, n]|. If i = 0, a k-representation of n
already avoids B. Otherwise b_i ≤ n < b_{i+1}. Take t ∈ A ∖ D_i with
t ≤ n − N₀. If n − t ∉ E(D_i), then n − t is a sum of k elements of A ∖ D_i,
all at most n and so outside B, and n = t + (n − t) is the representation
wanted. If this fails for every t, then t ↦ n − t maps
(A ∖ D_i) ∩ [0, n − N₀] injectively into E(D_i) ∩ [N₀, n]. The first set has
at least A(n − N₀) − i elements. ∎

So it is enough to delete elements one at a time, keeping order k at every
finite stage, with fewer exceptional integers than basis elements below the
last deleted element. More generally the exceptional set may be infinite, as
long as it stays sparser than A. The infinite set B then loses order k (as it
must for a minimal basis) but keeps order k + 1. No gap condition is
involved.

For k = 2 and A = {0} ∪ P, pairs with a given sum are disjoint. So E(D)
consists of elements of D and of sums d + u (d ∈ D, u ∈ P) with
R(d + u) ≤ |D|. Call b ∈ P *tame* if, for each j, only finitely many u ∈ P
have R(b + u) ≤ j.

**Corollary C2.** If for every j there are arbitrarily large tame b with at
most π(b)/2 elements u such that R(b + u) ≤ j, the answer is yes.

*Proof.* Given tame b₁ < … < b_{i−1}, the number c of pairs (l, u) with
l < i and R(b_l + u) ≤ i is finite. Choose a tame b_i with at most π(b_i)/2
elements u having R(b_i + u) ≤ i, and with π(b_i)/2 > N₀ + 2i + c. Then
|E(D_i)| ≤ i + c + π(b_i)/2 < π(b_i − N₀) + 1 − i. ∎

In an eventually periodic P, with period m from p₀ on, every b ≥ p₀
qualifies: for u ≥ p₀ + (2j + 2)m the pairs {b + mi, u − mi}, 0 ≤ i ≤ 2j + 2,
give more than j representations of b + u. This is a second proof for
periodic sets, and it does not use gaps.

### 6c. Theorem T′ (fractionally free elements)

For b ∈ A ∖ {0} put

  σ(b) := sup_{n ≥ N₀} r_k(n − b) / r_{k+1}(n)  (≤ 1).

**Theorem T′.** If B ⊆ A ∖ {0} satisfies Σ_{b∈B} σ(b) < 1, then every n ≥ N₀
lies in (k+1)(A ∖ B). Hence if liminf σ(b) = 0 as b → ∞ in A, the answer for
A is yes: pick b_j with σ(b_j) < 2^{−j}.

*Proof.* Suppose n ≥ N₀ and every (k+1)-multiset with sum n meets Q := B ∩ [0, n].
Deleting one copy of q maps the (k+1)-multisets that contain q injectively to
k-multisets with sum n − q. So r_{k+1}(n) ≤ Σ_{q∈Q} r_k(n − q) ≤
r_{k+1}(n) Σ_{q∈Q} σ(q) < r_{k+1}(n). Since n ∈ (k+1)A, r_{k+1}(n) > 0, a
contradiction. ∎

**Corollary T (thin bases).** If max_{m ≤ x} r_k(m) = o(A(x)), the answer is
yes.

*Proof.* For each a ∈ A with a ≤ n − N₀, choose a k-representation M_a of
n − a. The multisets {a} + M_a are (k+1)-representations of n, and each
arises from at most k + 1 values of a. So r_{k+1}(n) ≥ A(n − N₀)/(k + 1), and
σ(b) ≤ (k + 1) sup_{n ≥ b} max_{m ≤ n} r_k(m) / A(n − N₀) → 0. ∎

This covers every basis whose representation function grows more slowly
than the basis itself. Examples are random bases (A(x) ≍ (x log x)^{1/k},
r_k = O(log x)) and every basis with bounded r_k. Theorem T′ itself also
holds for A = {0} ∪ odds, for the periodic complete sum-free sets tested and
for random bases. On those, `sigma.py` shows min σ decaying steadily over
q ≤ 2000 at X = 8000. Positional (digit) bases are the exception: σ stays
near 0.1 to 0.17, which is why Theorem D_k is needed.

### 6d. Theorem D_k (multiset shapes)

Call a nonempty multiset μ of positive elements, |μ| ≤ k, *good* if Σμ is a
sum of at most |μ| + 1 elements of A ∖ supp μ.

**Theorem D_k.** If some infinite H ⊆ A ∖ {0} has every multiset μ from H
with |μ| ≤ k good, then some infinite B ⊆ H has A ∖ B a basis of order k + 1.

*Proof.* For each μ fix a witnessing representation W(μ). For S ⊆ H with
|S| ≤ k let f(S) be the union of the supports of W(μ) over all μ with
supp μ = S. Then f(S) ∩ S = ∅ and |f(S)| ≤ c_k.

*Free-set lemma.* Such an f admits an infinite B ⊆ H with f(S) ∩ B = ∅ for
all S ⊆ B. For each s ≤ k, colour (s+1)-sets {t₀ < … < t_s} by the set of
positions i with t_i ∈ f(T ∖ {t_i}), and take an infinite homogeneous set.
If position i occurs, choose S with at least c_k + 1 elements of the
homogeneous set in its i-th gap. Each of them lies in f(S), contradicting
|f(S)| ≤ c_k.

*Checking n.* Take a k-representation n = Σμ + Σρ, where μ is its B-part
and ρ the rest. Then n = ΣW(μ) + Σρ uses at most k + 1 summands, none in B. ∎

By Ramsey's theorem the hypothesis holds as soon as there is an infinite H₀
such that, for each shape (a multiplicity pattern m₁, …, m_s with Σmᵢ ≤ k),
no infinite subset of H₀ has all instances of that shape bad. For k = 2 this
is exactly Theorem D: H₀ is the set of splittable, loop-good elements, and
Lemma 2 handles the pair shape. For k ≥ 4 the singleton shape already fails
for typical thin bases, since almost no element is a sum of two others. Those
bases are covered instead by Corollary T.

### 6e. Order 3: what a blocked n forces

Let k = 3, C := 2A and, for finite D, F₂(D) := {c ∈ C : every pair from A
with sum c meets D} ⊆ D + A. Then 2(A ∖ D) = C ∖ F₂(D), so

  n is blocked by D at order 4  ⟺  n ∉ (C ∖ F₂(D)) + (C ∖ F₂(D)).

**Lemma P (4-poor numbers).** If D blocks n at order 4 and |D| = j, then
|C ∩ (n − C)| ≤ 2j(|A ∩ [0, n]| + 1). So if
|2A ∩ (n − 2A)| / |A ∩ [0, n]| → ∞, the answer is yes at k = 3 (take B sparse
enough).

*Proof.* Each w ∈ C ∩ (n − C) has w ∈ F₂(D) or n − w ∈ F₂(D), and
F₂(D) ∩ [0, n] ⊆ D + (A ∩ [0, n]). ∎

So a counterexample at k = 3 needs infinitely many n that are sums of two
elements of 2A in only O(|A ∩ [0, n]|) ways.

Two swap rules organise the rest. Let B ⊆ A′ and n = y₀ + y₁ + … + y_k.
- *Pair swap.* Two summands b, b′ ∈ B can be replaced when b + b′ ∈ 2(A ∖ B).
- *Donor swap.* A summand b ∈ B and a summand t ∉ B can be replaced when
  t + b is the sum of a pair from A ∖ B.

A blocked n admits no sequence of such swaps that clears B from one of its
representations. Theorem R is "one donor swap, then count". Theorem AP is
"pair swaps are always available".

### 6e′. Theorem R3 (order 3, one more regime)

**Theorem R3.** Let 3A ⊇ [N₀, ∞). Suppose some u ≥ 1 has infinitely many
t ∈ A′ with t − u ∈ A′; let G be the set of these t ("donors") and
N = A′ ∖ G. Suppose only finitely many differences recur in N: the set
Rec_N of v ≥ 1 with infinitely many a ∈ N, a + v ∈ N is finite. Then there is
an infinite B with 4(A ∖ B) ⊇ [N₀, ∞).

*Proof.* Take B = {b₁ < b₂ < …} ⊆ G − u with gaps larger than u, so that
b + u ∈ A′ ∖ B for b ∈ B. Let n be blocked at order 4, D = B ∩ [1, n],
j = |D| ≥ 1. Put c_{pq} = n − b_p − b_q for p ≤ q ≤ j ("centres";
C = j(j+1)/2 of them).

Let t ∈ G with t ≤ n − N₀ and t, t − u ∉ D, and take any representation
n − t = y₁ + y₂ + y₃ with y_i ∈ A. Let d be the number of y_i in D.
- d = 0 is impossible. If d = 1, say y₁ = b_p, then
  (t − u) + (b_p + u) + y₂ + y₃ avoids B. So d ≥ 2.
- If d = 3, then t = n − (a sum of three elements of D): at most j³ values.
- If d = 2, say y₁ = b_p, y₂ = b_q, y₃ = a. If a ∈ G and a − u ∉ D, then
  (t − u) + (b_p + u) + (b_q + u) + (a − u) avoids B. So a = 0, or
  a ∈ D + u, or a ∈ N. The first two allow at most C(j + 1) values of t.

So every such t outside a set of at most E := j³ + C(j + 1) values is
*served* by a centre: c_{pq} − t ∈ N for some p ≤ q.

Call two donors *adjacent* if their difference lies in Rec_N. For Y ≥ 1 let
X(Y) be such that two distinct elements of N whose difference is at most Y
and not in Rec_N both lie below X(Y). If two non-adjacent donors t ≠ t′ ≤ Y
are served by the same centre c, then c − t and c − t′ are such a pair, so
c < Z(Y) := X(Y) + Y.

Let ρ = 2|Rec_N| + 1 and R = C + 1. Define 0 = Z⁰ < Y¹ < Z¹ < Y² < … < Z^R
by: Y^i is least with |G ∩ (Z^{i−1}, Y^i]| ≥ ρ(2j + E + C + 1), and
Z^i = Z(Y^i). Choose B with b_j ≥ Y^R + N₀ (these numbers depend on j only).
In G ∩ (Z^{i−1}, Y^i], discard the at most 2j donors with t ∈ D or t − u ∈ D
and the at most E unserved ones. A greedy choice leaves C + 1 pairwise
non-adjacent served donors. Centres at or above Z^i serve at most one of them
each, and there are C centres, so one of these donors is served by a centre
c < Z^i. Since c − t > 0, also c > Z^{i−1}. That gives a centre in
(Z^{i−1}, Z^i) for each i ≤ R, which is C + 1 distinct centres. ∎

The same "one centre per interval" count gives a shorter proof of Theorem G,
with no condition on the gaps of B.

*Remark (a weaker hypothesis).* The proof only compares donors with each
other. So "Rec_N is finite" can be replaced by: G has an infinite subset G′
such that no difference of two elements of G′ lies in Rec_N. Use G′ as the
donors and drop the factor ρ. By Ramsey's theorem, if this fails then every
infinite subset of G contains an infinite subset all of whose pairwise
differences recur in N.

### 6e″. Theorem U (order 3: a clique of rewritable sums)

Call two distinct elements s, b of A′ *partners* if s + b = c + d for some
c, d ∈ A with {c, d} ≠ {s, b} (c or d may be 0). Say that v ≥ 1 *recurs* if
a and a + v are both in A for infinitely many a.

**Theorem U.** Let 3A ⊇ [N₀, ∞). Suppose there is an infinite K ⊆ A′ such
that (1) any two distinct elements of K are partners, and (2) no difference
of two elements of K recurs. Then there is an infinite B ⊆ K with
4(A ∖ B) ⊇ [N₀, ∞). If no difference recurs in A at all, (2) holds for
every K.

*Proof.* Split K into two disjoint infinite sets Σ ("donors") and H. For a
finite set V of non-recurring differences let X(V) exceed every a + v with
v ∈ V and a, a + v ∈ A. Put C_j = j(j+1)/2 and q_j = C_j + 1 + j³.

*Construction.* Stage j starts from b₁ < … < b_{j−1} in H.
(a) Let Σ′ be Σ without the finitely many s for which s + (b_p − b_l) ∈ A
for some p ≠ l below j. (Each b_p − b_l is a difference of two elements of
K, so it does not recur. Note 0 ∈ A, so this also removes s = b_l − b_p.)
(b) Define 0 = Z⁰ < Y¹ < Z¹ < … < Y^R, R = C_j + 1, as follows. Y^i is least
with |Σ′ ∩ (Z^{i−1}, Y^i]| ≥ q_j. Z^i = X(V_i) + Y^i, where V_i is the set of
differences of two elements of Σ′ ∩ [0, Y^i]. Let Σ_j be the union of the
sets Σ′ ∩ (Z^{i−1}, Y^i].
(c) Choose b_j ∈ H with b_j ≥ Y^R + N₀, b_j > s + b_p for all s ∈ Σ_j and
p < j, and b_j + (s − b_l) ∉ A for all s ∈ Σ_j and l < j. Each s − b_l is a
nonzero difference of two elements of K, so only finitely many b are
excluded.

*Rewrites avoid D.* Let D = {b₁, …, b_j}, s ∈ Σ_j and p ≤ j. By (1),
s + b_p = c + d with {c, d} ≠ {s, b_p}. Neither c nor d is b_p (the other
would be s). Neither is another b_l: for p, l < j this is (a); for p = j it
is the last condition in (c); for l = j it is b_j > s + b_p. So c, d ∈ A ∖ D.

*No n is blocked.* Let n ≥ N₀ with n ∉ 4(A ∖ B), D = B ∩ [1, n], j = |D|.
Then j ≥ 1 and n ≥ b_j ≥ Y^R + N₀. Take t ∈ Σ_j (so t ∉ B) and any
representation n − t = y₁ + y₂ + y₃. Let d be the number of y_i in D.
- d = 0 is impossible.
- d = 1, say y₁ = b_p: write t + b_p = c + e with c, e ∈ A ∖ D. Then
  n = c + e + y₂ + y₃ avoids B. Impossible.
- d = 3: t = n − b_p − b_q − b_r, at most j³ values of t.
- d = 2: y₁ = b_p, y₂ = b_q, and n − b_p − b_q − t = y₃ ∈ A. Say t is
  *served* by the centre c_{pq} = n − b_p − b_q.
There are C_j centres. In Σ′ ∩ (Z^{i−1}, Y^i] at least C_j + 1 donors are
served, so two of them, t ≠ t′, are served by the same centre c. Then c − t
and c − t′ are distinct elements of A whose difference lies in V_i, so both
are below X(V_i) and c < Z^i. Also c ≥ t > Z^{i−1}. This gives a centre in
(Z^{i−1}, Z^i) for each i ≤ R, which is C_j + 1 distinct centres. ∎

**What Theorems R3 and U leave at k = 3.** Colour each pair of elements of
A′ by two bits: are they partners, and does their difference recur. By
Ramsey's theorem every infinite subset of A′ contains an infinite subset on
which both bits are constant. Theorem U settles "partners, difference does
not recur". So in a counterexample every infinite subset of A′ contains an
infinite subset of one of the other three kinds. Together with Theorem R3:
- if no difference recurs, every infinite subset of A′ contains an infinite
  subset U in which no two elements are partners, that is, all sums u + u′
  with u, u′ ∈ U are uniquely represented in A + A (the Sidon-type case);
- if exactly finitely many differences recur, there is no counterexample
  (Theorem R3 when at least one recurs);
- otherwise infinitely many differences recur, and for every recurring u the
  donors of u contain an infinite set whose pairwise differences all recur
  among the non-donors. By Theorem V, in this case every recurring v has at
  most one three-term progression of difference v in A ∪ {0}, no
  parallelogram recurs, and every jointly recurring pair {δ, δ′} has at most
  one donor.

*Remark (M donors per centre).* In the proofs of R3 and U, "two donors
served by one centre are bounded" can be replaced by "M donors served by one
centre are bounded": it is enough that the donor set has, for some M, no
M-element subset F with c − F ⊆ A for infinitely many c. Take
(M − 1)C + 2j + E + 1 donors per interval. So in a counterexample the donor sets
contain infinite subsets all of whose finite subsets F have c − F ⊆ A for
infinitely many c.

### 6f. What is left

For k = 2 nothing is left (Theorem 2). For k ≥ 3 a counterexample must
satisfy the earlier list below and, in addition:
- no u has infinitely many a − u, a, a + u in A (Theorem AP), so A has upper
  Banach density 0;
- there is no infinite B with an anchor t₀ as in Theorem AP′;
- for k = 3, infinitely many 4-poor n (Lemma P).

I tried to build a counterexample from towers: a large element or cluster
that uses up k − 1 summands and leaves a rigid low-order problem. Each
attempt failed at the same point. The integers just below the target need
representations, and shifting those representations gives the target a
representation that avoids the element meant to be essential. The attempts
that survive longest need the low part of A to have unique pair sums.

**Single elements at order 3 (necessary conditions).** Suppose every
representation of n by at most four elements contains a (so a is needed for
n), and write n = a + m. Then:
- A ∩ (m, n − N₀] ⊆ {a};
- m − t ∈ 2A for every t ∈ A ∩ [0, m], t ≠ a (m is a *perfect centre*);
- if a + t = u + v with u, v ∈ A ∖ {a}, then every representation of n − t
  contains a twice, so n − 2a − t ∈ A. In particular, if n < 2a then a + t is
  uniquely represented for every t ∈ A below n − N₀.

So a basis of order 3 in which every large element is needed at order 4
infinitely often has unique pair sums among its large elements and a perfect
centre followed by a gap of length a for every a.

**Lemma RW (rewrites at a needed element).** Let a be needed for n, and let
s ∈ A ∖ {a}, s ≤ n − N₀, be a partner of a: a + s = c + d with c, d ≠ a.
Put z = n − 2a − s, which is in A by the third bullet.
(i) If c is also a partner of a (a + c = e + f with e, f ≠ a), then
n = 3a + s.
(ii) If 2a + s is a sum of at most three elements of A ∖ {a}, then
n = 3a + s.
(iii) If 2a = e + f with e, f ≠ a, there is no such n at all.
(iv) If no difference recurs in A and a has a second partner s′ with
s < s′ ≤ n − N₀, then n ≤ 2a + s + X, where X bounds the elements of A that
occur in a pair at distance s′ − s. In that case A has no element in
(a + s + X, 2a + s − N₀].

*Proof.* n = s + a + a + z. (i) If z ≠ a then n = (a + c) + d + z =
e + f + d + z avoids a. (ii) If z ≠ a then n = (2a + s) + z avoids a.
(iii) If z ≠ a then n = s + e + f + z avoids a; if z = a then
n = (s + a) + (a + a) = c + d + e + f avoids a. (iv) z and
z′ = n − 2a − s′ are elements of A at distance s′ − s, so z ≤ X. The last
claim is the first bullet with m = n − a ≤ a + s + X. ∎

So an element with a partner can only be needed if its sums stay unusually
rigid, and these conditions never go away: once a has a "double rewrite" as
in (i), no later choice of elements makes a needed for any n other than
3a + s. By (iv), in a basis with no recurring difference an element with two
partners is needed for at most a bounded window of n just above 2a, and only
if it sits within a bounded distance of a gap of length about a.

**Unique pair sums.** Suppose in addition that all sums of two elements of A
(0 included) are distinct. Two representations of the same number by three
elements then share no element. So if a is needed for n = a + m, the
representations of m split A ∩ (0, m] ∖ {a} into pairwise disjoint triples
with sum m. Each triple has an element in [m/3, m], so at least a third of
the elements of A below m lie in [m/3, m]. Sidon sets that are bases of order
3 exist (Pilatte, arXiv:2303.09659), so this case is not empty.

**Tower search (`stage.py`, `stage_auto.py`; needs python-sat).** I looked
for such a basis level by level: given a finite L covering [N₀, T] at order 3,
find new elements above T so that the larger set covers a longer interval and
every element of L not yet needed gets an n for which it is needed. The
solver finds second levels for some Sidon first levels, for example
L = {2, 5, 6, 13, 22, 32, 47} extended by {61, 68, 70, 71, 127, 129, 130, 136}
(covering up to 215). The new elements are reflections m − w of small sums w
about a perfect centre m, here m = 76 and m = 140. No third level exists for
the towers I tried (all UNSAT):
- two towers in five window sizes (`stage_auto.py`);
- all six second levels over L with new elements up to 150 and cover up to
  200, each in two window sizes (`sweep.py`);
- a "self-witnessing" level over {1, 4, 5, 16, 17, 20, 21} (the base-4 digit
  set, in which every element is needed), with new elements up to 100 or 130
  that must each be needed within the same level (`stage_self.py`).
**Correction (2026-11-28): these failures are local and are not evidence
about large sets.** In the second level above, each of the eight new elements
already has double rewrites in the sense of Lemma RW(i). For example
61 + 22 = 70 + 13 with 61 + 13 = 68 + 6, and 61 + 13 = 68 + 6 with
61 + 68 = 129. The first allows only n = 3·61 + 22 and the second only
n = 3·61 + 13, so 61 can never be needed. `adm.py` lists
these obstructions for every element, and `single.py` confirms the
consequence: with the fifteen elements fixed, no extension makes 61 or 68
needed, in any of 132 window sizes. Sets this small that cover an interval at
order 3 are always full of such rewrites, so the searches could not have
succeeded, whatever the truth is.

What a tower needs, in the light of Lemma RW: essentially unique pair sums
among the elements that are still waiting to be needed, and for each element
a its own centre m. Two counts, both heuristic:
- If a whole level must become needed inside the next level, a level with |L|
  elements imposes about |L|² independent-looking conditions and has about
  |L| log |L| bits of freedom. Such towers should die out.
- If each element gets its own far-away stage (one needed element per stage,
  which `tower1.py` tries), each stage has one target n to keep out of the
  4-fold sums, and that count does not rule it out. What it does rule out
  is a random-looking set: a set that covers every integer at order 3 by
  chance has about log m representations per integer near m, hence about
  2 log m new partners per waiting element per stage, and each partner is
  fatal with probability close to 1 by Lemma RW(ii). So a tower would have to
  be a structured Sidon-type basis of order 3 with a planted centre for every
  element. I can neither build one nor exclude it.

**Related open problem.** For a basis of order h, Grekos's S(h) is the largest
order that A ∖ {a} can have for infinitely many a. Cassaigne and Plagne proved
h + 1 ≤ S(h) ≤ 2h and S(2) = 3; S(3) was still unknown in 2015 (Lambert, Lê and
Plagne, arXiv:1508.02662). A counterexample to #881 at k = 3 in which every
large element is needed infinitely often would give S(3) ≥ 5.

**Two more cases that work at k = 3.**
- *Free chains (any k).* If b₁ < b₂ < … can be chosen so that each
  D_j = {b₁, …, b_j} leaves A ∖ D_j a basis of order k whose exceptional
  integers all lie below b_j + b_j′ − a₁ − e_{j−1} − N₀ − 1 (b_j′ the largest
  element of A ∖ D_j below b_j − e_{j−1} − N₀, a₁ = min A′, e_{j−1} the
  largest exceptional integer for D_{j−1}), then A ∖ B is a basis of order
  k + 1. Proof: for a blocked n = b_j + m, each t ∈ A′ ∖ D_j below n − N₀ has
  n − t exceptional for D_j, so t ∈ [m − λ, m] or t ≥ n − e_{j−1}, where
  b_j + λ bounds the exceptions. Then a₁ and b_j′ are both in [m − λ, m],
  which is too short.
- *Every element in a pair.* If A′ = H ∪ (H + u) for some u, the order-3
  problem for A reduces to the order-2 covering problem for H that Theorems
  R and G solve, so the answer is yes.

Earlier list. A counterexample for any k ≥ 3 must:
- have unbounded gaps (Theorem X);
- have τ(n) bounded along infinitely many n (Theorem M);
- admit no chain as in Theorem C: from some finite stage on, deleting any
  further element b either destroys order k or costs at least
  A(b − N₀) − i exceptional integers;
- have liminf σ > 0 (Theorem T′). Concretely, there is ε > 0 such that every
  large q has an n with r_k(n − q) ≥ ε r_{k+1}(n), so n − q is a number with
  r_k(n − q) ≥ (ε/(k+1)) A(n);
- contain no infinite set H₀ as in Theorem D_k.


Older notes on k ≥ 3:

The analogue of (P1) only gives C_b − t ∈ (k−1)A, which has no reflection
symmetry, so Theorems A and B have no direct analogue. Witnesses are still
absent in practice: for positional bases of order 3 and 4, only the element
1 ever has one. I tried three routes to "no", and all fail:
- **Positional bases.** Carries plus the extra summand bypass every witness.
- **Residue rigidity.** It is impossible: if an h-fold sum covers residue 0,
  adding it to any element s gives a nontrivial (h+1)-fold representation
  of s.
- **Symmetric block recursions.** Reflected new elements always admit the
  bypass (C_j − C_{j−1}) + s″ + (C_{j−1} − s).

### 6g. A different approach (2026-11-28): study the obstruction itself

Sections 0 to 6f choose B and try to show that nothing is blocked. This
section looks at the simplest thing that could make the answer "no" at k = 3
and asks what it must look like. Call a ∈ A′ **needed for n** if
n ∉ 4(A ∖ {a}). If all but finitely many elements of A are needed for some n
(a *tower*), then no infinite B works, because each b ∈ B loses its own n.

**Proposition S (shape of a witness).** Let 3A ⊇ [N₀, ∞), a ∈ A′, a ≥ N₀,
and let a be needed for n. Put m = n − a and L = A ∩ [0, m]. Then:

1. A ∩ (m, n − N₀] ⊆ {a}. So either a is the only element of A in an
   interval of length about a (*type I*, a > m), or a gap of length at least
   a − N₀ starts above the largest element M of L (*type II*, a ≤ m).
2. For every x ∈ L ∖ {a}: m − x ∈ 2A, and a + (m − x) ∉ 3(A ∖ {a}). So every
   element below m lies in a triple {x, y, z} ⊆ L with x + y + z = m.
3. The set P = 2(A ∖ {a}) satisfies P ∩ (n − P) = ∅, so
   |P ∩ [0, n]| ≤ (n + 1)/2.
4. Conversely, if no element of A other than a lies in (m, n] and
   a + (m − x) ∉ 3(A ∖ {a}) for every x ∈ L ∖ {a}, then a is needed for n.

*Proof.* n ∉ 4(A ∖ {a}) holds exactly when n − x ∉ 3(A ∖ {a}) for every
x ∈ A ∖ {a} with x ≤ n. If x ≤ n − N₀ then n − x ∈ 3A, so every
representation of n − x contains a. Hence n − x ≥ a, which is 1, and
n − x − a = m − x ∈ 2A, which is 2. For 3, p ∈ P ∩ (n − P) would write n as a
sum of four elements other than a. For 4, every x ∈ A ∖ {a} with x ≤ n is
then in L. ∎

Put F_a = {u ≥ 0 : a + u ∉ 3(A ∖ {a})}. Whether u ∈ F_a depends only on
A ∩ [0, a + u], so F_a is fixed from below and never changes when larger
elements are added. Proposition S says: a is needed for a + m when no other
element lies in (m, a + m] and the reflection m − (L ∖ {a}) lies inside F_a,
and, up to the slack N₀ in 1, only then.

**Witnesses can come arbitrarily late.** A tower needs one witness per
element, and nothing bounds how far above a it sits. At the moment of the
witness the whole set below m has to be arranged around m, but between
witnesses there is no constraint. So the share of needed elements among the
first r elements of a tower may tend to 0, and finite data of the kind below
cannot rule a tower out. This also explains the growth of the numbers in the
last table: a tower would have unboundedly many elements waiting at once.

**A sum identity when pair sums are unique.** Suppose in addition that for
every x ∈ L ∖ {a} the number m − x has exactly one representation y + z with
y ≤ z in A, and that x, y, z are distinct and different from a. Then the
triples {x, y, z} partition L ∖ {a} (the unique representation of m − y is
x + z, so y has the same triple), hence 3 divides |L| − 1 and

  Σ_{x ∈ L∖{a}} x = m (|L| − 1) / 3.

So the elements below m average m/3. A set with counting function c·x^γ has
average γm/(γ + 1): that is m/4 for the thinnest possible bases of order 3
(γ = 1/3) and m/3 only for γ = 1/2. A thin, regularly growing set therefore
has no witnesses of this kind. Such a witness needs extra mass just below m,
or a set as dense as a Sidon set can be.

**Digit sets do not work (Moser–de Bruijn).** Let A₄ be the set of sums of
distinct powers of 4. It is a basis of order 3 with unique representations
n = x + 2y. *No element of A₄ with at least four nonzero digits is needed for
any n.* Proof: let S be the set of digit positions of a and d_i ∈ {0, 1, 2, 3}
the base-4 digits of n. A sum of four elements of A₄ with digit counts d_i is
a 4-row 0/1 array with column sums d_i. A row differs from a as soon as it
has a *defect*: a missing position of S or an extra position outside S.
Column i ∈ S has 4 − d_i ≥ 1 defects, and they can be put in any rows. With
four columns of S, give each of the four rows a defect. ∎ The same count
shows why small truncations do work: an element is forced only when
Σ_{i∈S} (4 − c_i) + Σ_{i∉S} c_i ≤ 3 for every digit-count vector c of n, so at
most three positions can be involved. The truncation {1, 4, 5, 16, 17, 20, 21}
is one of the two largest sets in the second table below. I expect the same
for every set built as a direct sum of digit sets: the budget of three
defects does not grow with the number of positions.

**Periodic and symmetric designs do not work either.** If all elements other
than a lie in residue classes R′ mod q and some class ν is not in 4R′, then a
is needed for every n ≡ ν. This is the classical way to make one element
essential. It cannot serve all elements when the classes are filled
periodically: r + qj is then the midpoint of r + q(j − 1) and r + q(j + 1),
and by Lemma RW (iii) a midpoint of two other elements that also has a
partner is never needed; in a periodically filled class every element has
partners, since a + s = (a − q) + (s + q). (Corrected 2026-12-02: the partner
is required. In A = {x : x mod 21 ∈ {0, …, 4}} ∪ {13} the element 13 is a
midpoint, 26 = 1 + 25, has no partner, and is needed for every
n ≡ 17, …, 20 mod 21.) In a
symmetric block (L = M − L) every a has the partner M − a, because
a + (M − a) = x + (M − x), and Lemma RW (ii) pins the witness to n = 2a + M
whenever a + M is a sum of three elements other than a (for instance when a
is a sum of two smaller elements). A later, larger symmetric block would pin
a different witness. So such an a must get its witness inside its first
block, and sets in which every element has its witness stop at 7 elements
(second row of the table below).

**Finite analogues, searched completely.** "Covering" means [0, X] ⊆ 3L with
X ≥ max L, and a witness must be ≤ X.

| question | result | program |
|---|---|---|
| Cyclic: A ⊆ ℤ_p with 3A = ℤ_p and every nonzero a having 4(A∖{a}) ≠ ℤ_p | exist for 3 to 7 nonzero elements: p = 13 (22 of 22 covering sets), p = 19, 23 (4 elements), p = 31, 37 (5), p = 43, 47 (6), p = 67, 73 (7). The examples printed are symmetric (A = c − A), e.g. {0, 1, 3, 14, 23, 51, 60, 71} mod 73 | `cyc.c` |
| Integers: covering L with r elements, every element needed | 9, 22, 22, 13, 3 sets for r = 3, …, 7; **none for r = 8 and r = 9**. Largest: {1,3,6,7,22,26,34} and {1,4,5,16,17,20,21}, both X = 63 | `intlev.c` |
| Integers: largest number of needed elements in a covering L with r elements | r, for r ≤ 7; 7 for r = 8; 8 for r = 9 (e.g. {1,4,7,8,24,26,36,38,61}, X = 114) | `nu.c` |
| Chains a₁ < a₂ < … (a_{k+1} ≤ X_k + 1) with at most T elements still without a witness at every stage | longest chain: 1, 5, 9, 10, 12, 13 elements for T = 0, …, 5 (T = 5: {1,4,7,8,25,26,32,33,54,100,103,121,124}, 2·10⁸ nodes) | `chain.c` |

Reading: with a bounded number of elements waiting, every chain dies, and
the allowed length grows by one to four elements per extra waiting slot. By
the remark on late witnesses this does not exclude a tower. A simulated
annealing search for r = 10 to 16 (`nusa.py`) found at most 7 needed
elements, always the smallest ones; it is a weak optimiser (it finds 6 where
the true maximum at r = 9 is 8), so this is only an indication.

**One-sided arcs: why order 2 differs from order 3, and why arcs still fail.**
Fix a modulus q and 0 < β < 1/(k + 1). Suppose every element other than a has
residue in [0, βq) and a has residue about kβq. Sums of k + 1 other elements
have residues below (k + 1)βq, so a is needed for every n whose residue is at
least (k + 1)βq. Sums of k elements must still reach every residue, which
needs [0, kβq) ∪ [kβq, (2k − 1)βq) to be everything, that is β ≥ 1/(2k − 1).
The window 1/(2k − 1) ≤ β < 1/(k + 1) is empty for k = 2 and nonempty for
every k ≥ 3. For k = 3 an example is q = 21, the others in classes 0 to 4,
a ≡ 13: then a is needed for all n ≡ 17, …, 20 (mod 21) and A ∖ {a} has order
5. This is the classical way to make one element costly, and it shows that
the rigidity behind Theorem 2 really is special to k = 2. It cannot serve all
elements. If a and a′ both have such a regime below T, every t ≤ T with a
high residue for both moduli is a + a′ + w with w ∈ A, and such t have
positive density unless one regime is trivial below the other's witness. So
either A has positive upper density (then Theorem AP applies) or the regimes
are nested by scale, and then each special element is more than twice its
predecessor, which no basis allows for all elements. (Sketch; I have not
written out the count of doubly high t for all pairs of moduli.)

**The cyclic examples are perfect tilings.** Searching symmetric sets
{±x₁, …, ±x_s} in ℤ_N with exact sums (`cycsym.c`): for s = 3 the only
prime modulus from 29 to 53 that works is N = 37, with the single set
{±1, ±10, ±11}.
These are the sixth roots of unity mod 37, that is the six unit vectors of
the hexagonal lattice modulo an ideal of norm 37, and 37 = 1 + 6(1 + 2 + 3)
is the number of lattice points within three steps of the origin: the
three-step ball tiles the plane exactly. For s = 4 the prime moduli are 67
and 73, and no prime from 79 to 113 works. So the finite examples are perfect-code
coincidences, which exist only for small sizes; they are not the start of a
family.

**Where a construction would have to come from.** Rigid witnesses are easy
if one gives up covering: on a paraboloid of lattice points (t, |t|²) the
point 4p is a sum of four points only as p + p + p + p, by strict convexity.
Coding such points as integers k + Ql + Q²(k² + l²) keeps this (all or
nearly all elements are needed for 4a in the examples tried), but the sums
of three such integers cover only 4% to 8% of the range (`parab.py`). Covering forces carries, and the carries produce exactly the rewrites
of Lemma RW. Every construction I tried fails at this point, and every proof
attempt fails because Proposition S has no contradiction in it: counting
alone allows the triples. Over ℤ in place of ℕ I expect that a tower does
exist, by the generic method that gives unique-representation bases of ℤ
(new elements of huge absolute value and both signs create only the planned
relations). I have not written out a proof of this. If it is right, any
proof of "yes" for ℕ has to use the order of ℕ, as Proposition S 1 does.

## 7. Files

- `lean/Erdos881Order2.lean`: Lean 4 proof of Theorem 2 (order 2), with
  `lean/lakefile.toml` and `lean/lean-toolchain`; run `lake exe cache get`
  then `lake build` in `lean/`. `lean/lefttosolve/` holds the same proof in
  the file format of lefttosolve.com (a reduction of the site's open step for
  k ≥ 2 into k = 2 and k ≥ 3, and the proof of the k = 2 step).
- `thmR.py`: numerical check of Theorem R (section 0c). Needs numpy.
- `thmV.py`: numerical check of Theorem V (section 0e). Needs numpy.
- `stage.py`, `stage_auto.py`, `sweep.py`, `stage_self.py`: SAT search for
  towers at order 3 (section 6f).
  Need python-sat.
- `cyc.c`, `cycsym.c`, `intlev.c`, `nu.c`, `chain.c`: the complete finite searches of
  section 6g (C, no dependencies; `gcc -O2`). Usage: `cyc r p1 p2 …`, `cycsym s N1 N2 …`,
  `intlev r M`, `nu r1 r2 …`, `chain T maxdepth nodebudget`.
- `wit.py`: `python3 wit.py 1,4,7,8,…` lists, for each element of a finite
  set, the n it is needed for. `nusa.py r iters seeds`: simulated annealing
  for many needed elements (section 6g). `parab.py d K Q`: the paraboloid
  blocks of section 6g.
- `adm.py`: `python3 adm.py "elements" beta` lists, for each element ≥ beta,
  its partners and the obstructions of Lemma RW (no dependencies).
- `single.py`, `tower1.py`: one needed element per stage (section 6f).
  `single.py "elements" N0 "b1 b2" maxwidth step` asks whether some extension
  makes one given element needed. Need python-sat and `stage.py`.
- `REPORT.md`: this document. `report.html` is the rendered version
  (published as a private artifact).
- `thmd.py`: builds B exactly as in the proof of Theorem D (greedy
  instead of Ramsey) and checks 3(A ∖ B) ⊇ [N₀, X].
- `seeds.py`: `python3 seeds.py N Mmax out.tsv` generates the set of every
  seed S ⊆ [1, M), M ≤ Mmax, up to N, and records its eventual period,
  pre-period and largest gap. `seeds-M11-N120000.tsv` is its output for
  `seeds.py 120000 11`. The numpy scripts were run in a scratch virtualenv.
- `p2check.py`: brute-force check of Theorem P2 (numpy only).
- `satq.py`: `python3 satq.py M J dmin K nlo nhi` (needs `python-sat`) asks
  whether some sum-free complete configuration on [1, n] has a set Q of at
  most J elements ≥ dmin with ratios ≥ K that blocks n.
- `sigma.py`: computes σ(q) from Theorem T′ for several bases of orders 2
  and 3 (`python3 sigma.py 8000`, numpy only).
- `experiments.py`: `python3 experiments.py {free|lemmac|pairs|thmb} X`
  (numpy). `thmb` builds B exactly as in Theorem B and asserts that 3A is
  preserved up to X. It passed at X = 100000. On the random basis, H looks
  finite, so there the check only exercises the construction.
