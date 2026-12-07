# Erdős #881: pushing the counterexample below order 17

Updated: 2026-12-06. Working notes, not a proof. Nothing here is checked by
Lean or by a referee yet.

## Corrections after the referee pass (2026-12-06)

An independent referee (`lower-orders-referee.md`) found the sketch below wrong
in five places and repairable at k = 6 in all of them. The text below is left
as written; the full proof must use these fixes:

1. Type 1 when −c ≡ b (mod Q): "use h = b" is wrong (it needs B_3). Use
   n − c = b + h1 + h2 + Q·(w − 2 planted) with two fresh heads, h1 + h2 ≡ b.
   Groups then have size w − 1 or w − 2, and "one full group" needs
   2(w − 2) > w, that is w ≥ 5. This repair does not exist at w = 4.
2. Fresh heads must also avoid the class of b⁺ modulo Q⁺ (by CRT), or the next
   stage's "b⁺ alone in its class" breaks.
3. Do not interleave heads with filler levels. Filler up to level m0, then all
   heads in one lacunary batch, then filler again with the extra avoidance set
   F, restricted to equations in which an uncancelled head remains.
4. Exponents: γ = 45 fails the P_h count (needs 2γ ≥ (2w − 1)β + 2). Use
   (β, θ, γ) = (8, 9, 8w − 2).
5. "Every residue-trap set is essentially Sidon" is not proved: the forced
   representation may use b twice. It holds for this design only.

## Where things stand

- k = 1, 2: answer yes (k = 2: Bruce Lee, formal-conjectures PR #7858; ours
  independently, `lean/Erdos881Order2.lean`).
- k = 17: answer no (Guillabert and Camelo, github.com/max-otc/crx-erdos-881,
  Lean, rebuilt here at 67e128c). Their Remark "orders k ≥ 13" says the same
  counting is expected to give every k ≥ 13, is not proved, and that "for
  k ≤ 11 the counts do not close".
- So orders 3 to 16 are open, and 3 to 12 have no announced route.

**Claim to prove (target): the answer is no for every k ≥ 6.** Stretch: k = 5.
Orders 3 and 4 need a different idea (reasons at the end).

## Their construction in one page (k = w + 1, they have w = 16)

Theorem shape ("residue trap"): a set A with 0 ∈ A, kA ⊇ [t0, ∞), and for
every nonzero a ∈ A a private target n_a ∉ (k+1)(A ∖ {a}), targets distinct.
This implies the disproof at order k (their Corollary 2; short).

A is a union of finite stages. A stage serves one old element b with a modulus
Q fixed one stage earlier:
- old set O ⊆ [0, v], b the only element of O in its class mod Q, every other
  class holds two "translators" (elements of O, placed lacunarily in the
  previous stage after Q was fixed);
- target n = b + Q·64L, far above v;
- new elements up to n are multiples of Q: QX with X = X1 ∪ X2 ∪ P;
  elements above n (translators for the next modulus Q⁺, then more multiples
  of Q, X3) are irrelevant for n.

Residue argument: a (k+1)-fold sum equal to n in A ∖ {b} has a multiset Γ of
old terms with ΣΓ ≡ b (mod Q), so 2 ≤ |Γ| ≤ k. Hence it is enough that
- H-avoidance: no w-fold sum of X lies in H = {(n − c1 − c2)/Q : c1, c2 ∈ O′};
- T-avoidance: no j-fold sum, j < w, lies in T = {(n − t)/Q : t ∈ (k+1)O}.

Coverage: g = c + Q·(w quotients), c a translator in the class of g, using
that w-fold sums of X cover each level minus H. Two kinds of g are left over
and get "planted" groups of fresh quotients:
- (F4) g = n − c, c ∈ O′: forced to be represented through b;
- class-b holes g = n + b − c1 − c2 with c1 + c2 ≡ b.

The levels are thin random sets: per level about K ≈ E^{1/w} labels per row,
w rows, E the level length. Avoidance is done by filtering labels and
re-covering the damaged targets in later phases (cheap for every w ≥ 2: the
bad events have probability 1/E² and there are about K^{2w−1} of them).

**The only expensive ingredient is the invariant "A is a B_5 set"**, proved by
a first-moment count over pairs of 5-tuples: (|Old| + wK)^10 ≤ E. With
E ≈ K^w this forces w ≥ 11.

## Where B_5 is actually used

Only twice:
1. Coverage lemma: from c1 + c2 + c′ = c3 + c4 + c (c ≠ c′ the two translators
   of one class) conclude c ∈ {c1, c2}. This is B_3.
2. Planting hypothesis (R4): no f1..f4 in S ∖ {b} with
   Σf = b + c + y + y′ (type 1) or Σf + b = c1 + c2 + y + y′ (type 2), where
   y, y′ are "heads" (translators) and the planted group has 14 = w − 2
   quotients. This is B_4 / B_5.

## The changes

**(A) Fresh heads.** At the start of the stage of b, after O is fixed, add one
new element h_r in every class r ≢ b (mod Q), each larger than 6 times
everything created before it ("lacunary"). They are non-multiples of Q below
n, so they join the old-type set: O_ext = O ∪ Heads, and H, T are defined from
O_ext. Place them above a filler level m0 chosen so that |O_ext| is tiny
compared with the level parameter ν from there on. Heads are used only in the
planted representations, which live near n, so they do not need to be small.

**(B) One head, group of w − 1.** Type 1: n − c = b + h + Q·(w − 1 planted),
h the head with h ≡ −c (if −c ≡ b use h = b). Type 2:
n + b − c1 − c2 = h + h′ + Q·(w − 1 planted) with h + h′ ≡ b (k terms exactly).
In the planting count a (k+1)-fold sum with planted multiplicities constant on
groups contains exactly one full group (needs w ≥ 3) and 3 other terms, so
(R4) becomes: no f1, f2, f3 ∈ S ∖ {b} with
- type 1: f1 + f2 + f3 = b + c + h;
- type 2: f1 + f2 + f3 + b = c1 + c2 + h + h′.

**(C) (R4) from B_2 plus lacunarity.** In such an equation at least two f's
are old-type (their sum is ≡ b mod Q), so at most one is a new multiple Qz.
- All terms old-type: the largest head occurs equally often on both sides
  (everything else is below a sixth of it, at most 3 terms a side), cancel,
  repeat. Type 1 ends at f1 + f2 = b + c inside O; B_2 gives b ∈ {f1, f2},
  contradiction. Type 2 ends at f3 + b = c1 + c2; B_2 gives b ∈ {c1, c2},
  contradiction.
- One new multiple Qz created before the largest head: same cancellation,
  ending at a 4-term relation in A; B_2 again (Qz = b is impossible mod Q).
- One new multiple Qz created after the heads: z must avoid a finite set of
  size ≤ |O_ext|^5, which is tiny there by the choice of m0. This is one more
  T-type avoidance set for the existing filter.

**(D) Coverage with B_2.** Replace use 1 by the invariant: for the two
translators c ≠ c′ of a class there are no c1..c4 with
c′ − c = c3 + c4 − c1 − c2 other than the trivial ones. If c1..c4 are all
older than c′ this is impossible by lacunarity; otherwise it is a 4-term
relation with a shift from a set of size ≤ Q⁺ ≤ ν, excluded by the same
first-moment count as B_2 when the youngest term is created.

**(E) Invariant.** "O is B_5" becomes "O is B_2" (two multisets of at most 2
nonzero elements with equal sums are equal; in particular no element is a sum
of two others) plus the shifted relations in (D).

## Counting

First-moment B_2 test: (|Old| + wK + 1)^4 · ν^c ≤ E. With level length
E = 2^{γi}, rows K = 2^{βi}, |Old| ≤ 2^{θi}:
θ ≥ β + 1, γ ≥ 4θ + 1, βw ≥ γ + 2. Chained: β(w − 4) ≥ 7, so **w ≥ 5, k ≥ 6**
(for example β = 10, θ = 11, 45 ≤ γ ≤ 48 at w = 5).
The phase proposition (P_m, P_h, P_t, coll, cong) needs only K ≥ ν^{O(1)}·σ
and βw ≥ γ + 2; no lower bound on w beyond w ≥ 2 was found there.

k = 5 (w = 4): the first moment fails (K^4 ≈ E); needs deletion of the few
colliding labels and re-covering, as in Kiss–Rozgonyi–Sándor for Sidon bases
of order 4. Plausible, not worked out.

## Why 3 and 4 are different

For any residue-trap set of order k: if n_b − c has its forced representation
b + a1 + … with b used once, then b + c ∉ 2(A ∖ {b}). So apart from near-pairs
A is a Sidon set. A Sidon set X cannot have 2X ⊇ an interval of comparable
length, so "one translator + w quotients" needs w ≥ 3, and thin random Sidon
sets cover with w-fold sums only for w ≥ 4 (deletion) or 5 (first moment);
w = 3 is Pilatte's theorem (arXiv:2303.09659) and is not a counting argument.
k = 3 (w = 2) is outside this architecture altogether.

## To do, in order

1. Write the full proof for general w ≥ 5 (state, stage, phase, planting with
   fresh heads), every constant explicit.
2. Independent referee pass on it.
3. Lean: fork crx-erdos-881 (Apache-2.0), parametrise by w, swap B_5 for the
   B_2 invariant, add fresh heads. Statement: `ResidueTrap k` for k ≥ 6.
4. Only then: write-up, credit to Guillabert–Camelo for the method.

## Open checks (things I have not verified)

- That fresh heads interleaved with filler levels keep every hypothesis of the
  phase proposition (sizes of H, T after adding Q − 1 heads: |H| ≤ |O_ext|²).
- The planted labels and the B_2 test when a group has only w − 1 = 4 elements
  (their argument used 14 > 10).
- Whether a served element b may itself be a head or a planted element with no
  extra condition.
- The exact list of "six inequalities" in their Remark; I reconstructed three.
