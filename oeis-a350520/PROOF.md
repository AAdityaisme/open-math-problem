# OEIS A350520 (Pfoertner's conjecture): a proof on paper

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-02 (third version). Written and checked by one agent in one session. **Not
reviewed by anyone else and not formalised in Lean.** Lemmas marked (num) were also tested
numerically (scripts in this folder).

> **Note added 2026-12-02, after this file was written.** Two things have happened since.
> (1) An independent referee pass (a second AI agent, not a human) reproduced every step and
> found no false step; its clarifications: "separable" means derivative non-zero throughout;
> Lemma 2.3 uses simple roots (a common root of u(X) − u(z) and u′(X) would be algebraic over
> F_2, impossible for z of positive degree) and, in its last step, that a solution (A, B) with
> A constant is a multiple of (1, 1); in Lemma B any element of degree Θ can serve as ξ0; the
> induction in section 5 runs over all twisted collisions of a fixed total degree at once.
> Correction to the History paragraph below: x^4 + ax^2 has zero derivative, so it refutes
> only the old version-1 step; the counterexamples to Theorem 1 over F_4 are x^4 + ax^2 + x
> plus constants. (2) The power-of-2 case (H2) is now formalised in Lean 4 and accepted by
> the kernel: `lean/A350520H2.lean`. The header line above ("not reviewed, not formalised")
> describes the state before both.

## 0. Status

Everything is over F_2. A *collision* is a pair f ≠ g of monic polynomials of the same degree n
with f∘f = g∘g. The conjecture says a(n) = 2^n (n odd), 2^n − 2^(n/2−1) (n even), for n ≥ 2.

Machine-checked already, by others:
- merged reduction `reductions/oeis-a350520.R1.lean`: the conjecture follows from
  **H1** (4 | n, n not a power of 2, f' ≠ 0 ⟹ every collision has f − g constant) and
  **H2** (the same for n = 2^k, k ≥ 2). It contains the count, the case f' = 0 and 4 ∤ n.
- open pull request 145773 (CI green, not merged, not mine): a Lean proof of H1.

This file proves, on paper, **Theorem 1** below, which contains H1 and H2. So, if this proof is
right, the conjecture holds for every n ≥ 2; the only part with no Lean proof anywhere is H2.

History of this file: version 1 claimed the result through "P∘P = Q∘Q for the primitive part";
that step was false (over F_4: x^4 + ax^2, a ∈ F_4^*). Version 2 proved n = 2^k and left a
statement "SF" open. SF is trivial: α(P) − α(Q) = 1 forces (P − Q) | 1. I saw this in the Lean
proof of pull request 145773 (its last ten lines); the common-composite lemma 2.1 is also the
one used there.

## Theorem 1

Let P, Q ∈ F_2[T] be monic of the same degree N ≥ 1 and s ∈ F_2[T] non-constant, with
(P∘s)' ≠ 0 and

    P∘s∘P = Q∘s∘Q.                                                        (TC)

Then P − Q is constant.

With s = T: if f, g are monic of degree n, f' ≠ 0 and f∘f = g∘g, then g = f or g = f + 1.
That is H1 and H2.

Call (P, Q, s) as in the theorem a *twisted collision*, N·deg s its *total degree*.
(TC) gives (P∘s∘P)' ≠ 0, hence P', Q', s' ≠ 0.

## 1. Tools

`D^k` is the k-th Hasse derivative: p(a+b) = Σ_k (D^k p)(a) b^k, D^k x^j = C(j,k) x^(j−k),
D^k D^l = C(k+l, k) D^(k+l). Non-zero polynomials over F_2 have leading coefficient 1.

**1.1 The field Ω.** Ω is an algebraic closure of F_2(t), t transcendental, and O ⊂ Ω a
valuation ring dominating the local ring of F_2(t) at infinity. deg : Ω^× → Γ is minus the
valuation; Γ is a totally ordered abelian group (torsion-free); γ := deg t > 0.
deg(ab) = deg a + deg b; deg(a+b) ≤ max(deg a, deg b), with equality if they differ;
deg c = 0 for c ∈ F̄_2^×; if deg z > 0 and p ∈ F_2[T] then deg p(z) = (deg p)·deg z and
p(z) = z^{deg p} + (smaller degree). If G is non-constant and G(z) = G(t) then deg z = γ.
I write degrees in units of γ.

- (V) *Vieta.* If T^m + a_{m−1}T^{m−1} + … + a_0 = Π(T − z_i) with all deg z_i ≤ B, then
  deg a_{m−j} ≤ jB; if exactly r ≥ 1 of the z_i have degree B, then deg a_{m−r} = rB.
- (R) *Root bound.* If deg a_{m−j} ≤ jB for all j ≥ 1, every root has degree ≤ B.

**1.2 Differences and the top slope.** Let u ∈ F_2[T] be separable of degree M ≥ 2 and z ∈ Ω
with deg z > 0. The *u-differences at z* are the M − 1 non-zero roots W of
u(z+W) − u(z) = Σ_{k≥1} (D^k u)(z) W^k. By (V) and (R) the largest value of deg W / deg z is

    Θ_u := max_{1 ≤ k < M} deg(D^k u) / (M − k)  ∈ [0, 1],

independent of z. Θ_u = 1 if M is not a power of 2 (C(M, 2^e) is odd for 2^e ∥ M) and Θ_u < 1 if
M is a power of 2 (C(M,k) is even for 0 < k < M). For fixed M there are finitely many possible
values of Θ_u.

- (S2) Let Θ < 1 and let k ≥ 1 not be a power of 2, 2^i its lowest binary digit. Then
  deg D^k u + kΘ < deg D^{2^i} u + 2^iΘ.
  (C(k, 2^i) is odd, so D^k u = D^{k−2^i} D^{2^i} u and deg D^k u ≤ deg D^{2^i} u − (k − 2^i).)

## 2. Common composites

A *common composite* of (P, Q) is a pair (u, v) with u∘P = v∘Q. By (TC), (P∘s, Q∘s) is one.
Let (α, β) be a common composite with j0 := deg α = deg β ≥ 1 least possible.

**Lemma 2.1.** For every common composite (u, v) there is a with u = a∘α, v = a∘β.

*Proof* (as in pull request 145773). Induction on deg u; constants are clear. Write
u = q·α + ρ, v = q'·β + ρ' with deg ρ, deg ρ' < j0. Then
u∘P = (q∘P)(α∘P) + ρ∘P and v∘Q = (q'∘Q)(β∘Q) + ρ'∘Q are two divisions of the same polynomial by
the same monic polynomial, so q∘P = q'∘Q and ρ∘P = ρ'∘Q. By minimality ρ = ρ' is constant, by
induction q = a1∘α, q' = a1∘β, and u = (a1·T + ρ)∘α, v = (a1·T + ρ)∘β. ∎

So there is c0 with

    P∘s = c0∘α,   Q∘s = c0∘β,   and   α∘c0∘α = α∘P∘s = β∘Q∘s = β∘c0∘β.          (2.2)

c0∘α = P∘s is separable, so α', c0' ≠ 0: **(α, β, c0) is a twisted collision of the same total
degree** (the *dual*).

**Lemma 2.3 (the join is the fibre of r0 := α∘P = β∘Q).** Let 𝒪 ⊂ Ω be the smallest set
containing t such that z ∈ 𝒪 and (P(z') = P(z) or Q(z') = Q(z)) imply z' ∈ 𝒪. Then
𝒪 = {z : r0(z) = r0(t)}.

*Proof.* r0 is constant on 𝒪, so 𝒪 ⊆ {r0 = r0(t)}, a set of N·j0 elements. 𝒪 is a union of
fibres of P, so Π_{z∈𝒪}(T − z) = Π_{Y ∈ P(𝒪)} (P(T) − Y) = A∘P with A ∈ Ω[T] monic of degree
|𝒪|/N; likewise it is B∘Q. The pairs (A, B) of polynomials of degree ≤ j with A∘P = B∘Q form a
vector space given by linear equations with coefficients in F_2, so its dimension over Ω and
over F_2 is the same. Over Ω it contains (1,1) and the non-constant (A,B); hence there is a
non-constant common composite over F_2 of degree ≤ |𝒪|/N. So j0 ≤ |𝒪|/N. ∎

## 3. Symbols (num; the step that uses F_2)

**Lemma B.** Let (P,Q,s) be a twisted collision with N = 2^e ≥ 2. Then Θ_P = Θ_Q =: Θ and, for
1 ≤ j < N,

    deg D^j P = (N−j)Θ  ⟺  deg D^j Q = (N−j)Θ.                                  (3.1)

Consequently, with H := P − Q, deg D^j H < (N − j)Θ for 1 ≤ j < N (whenever D^jH ≠ 0).

*Proof.* Put Θ = max(Θ_P, Θ_Q) < 1, J_P = {1 ≤ j < N : deg D^jP = (N−j)Θ}, a_j = deg D^jP for
j ∈ J_P, a_N = 0. By (S2), J_P consists of powers of 2. Let k = deg s, b_i = deg D^i s,
Λ = max_{i≥1} (b_i + iΘ) ≥ kΘ, I_s = {i : b_i + iΘ = Λ}, again powers of 2 by (S2).
Let y0 = P(t), a0 = s(y0), G = P∘s∘P. Take any ξ ∈ Ω with deg ξ = Θ. Since all leading
coefficients are 1,

    w1 := P(t+ξ) − P(t)  = Σ_{l ∈ J_P ∪ {N}} t^{a_l} ξ^l          + (degree < NΘ),
    w2 := s(y0+w1) − s(y0) = Σ_{i ∈ I_s} t^{N b_i} w1^i           + (degree < NΛ),
    w3 := P(a0+w2) − P(a0) = Σ_{j ∈ J_P ∪ {N}} t^{kN a_j} w2^j     + (degree < kN²Θ)   if Λ = kΘ,
                           = w2^N                                  + (degree < N²Λ)    if Λ > kΘ.

(First line: the terms with l ∉ J_P ∪ {N} are smaller. Second: deg w1 ≤ NΘ, and
(D^i s)(y0) = t^{N b_i} + smaller. Third: deg w2 ≤ NΛ and deg (D^jP)(a0) = kN·deg D^jP; if
Λ > kΘ the bound kN(N−j)Θ + jNΛ is strictly increasing in j.) All exponents are powers of 2, so
powers distribute over the sums. Every monomial t^{…}ξ^{jil} obtained has the same degree
(kN²Θ, resp. N²Λ), so its power of t is determined by jil, and monomials with equal jil cancel
in pairs. Hence

    G(t+ξ) − G(t) = w3 = Σ_m c_m t^{E_m} ξ^{2^m} + (smaller),   E_m + 2^mΘ = const,

where c_m ∈ F_2 is the coefficient of z^m in

    𝒥_P(z)²·𝒮(z)  (if Λ = kΘ)     or     z^e·𝒮(z)·𝒥_P(z)  (if Λ > kΘ),
    𝒥_P(z) := Σ_{j ∈ J_P ∪ {N}} z^{log2 j},   𝒮(z) := Σ_{i ∈ I_s} z^{log2 i}.

The same computation with Q (same Θ, Λ, I_s, base points of the same degrees) gives the same
statement with 𝒥_Q, and G = Q∘s∘Q is the same polynomial. So for every ξ of degree Θ the
difference Δ(ξ) := Σ_m (c_m − c'_m) t^{E_m} ξ^{2^m} has degree < E_m + 2^mΘ.
Suppose Δ ≠ 0 as a polynomial in ξ. Its roots have degree ≤ Θ (for deg ρ > Θ the top term
dominates strictly). Let ξ0 be a P- or Q-difference at t of degree Θ. For each root ρ at most
one c ∈ F̄_2 has deg(cξ0 − ρ) < Θ, so some c ≠ 0 has deg(cξ0 − ρ) = Θ for all roots ρ, and then
deg Δ(cξ0) is the full value E_m + 2^mΘ. Contradiction. So the two polynomials in F_2[z] are
equal; F_2[z] is a domain of characteristic 2, so 𝒥_P = 𝒥_Q, i.e. J_P = J_Q. This set is
non-empty for whichever of P, Q has top slope Θ, so Θ_P = Θ_Q. Where D^jP and D^jQ both have
degree (N−j)Θ their leading terms cancel in D^jH; elsewhere both are smaller. ∎

(With s = T: the symbol of f∘f is the Frobenius square of the symbol of f. Over F_4 the lemma
fails, and so does the theorem.)

## 4. Short steps

**Lemma 4.1.** Let (P,Q,s) be a twisted collision, N ≥ 2, z, z' ∈ Ω of degree γ with
Q(z) = Q(z'). Then deg(P(z) − P(z')) < N·Θ_P.

*Proof.* P(z) − P(z') = H(z) − H(z') = Σ_{j≥1} (D^jH)(z')·(z − z')^j, and z − z' is zero or a
Q-difference at z', so deg(z − z') ≤ Θ_Q. If N is not a power of 2, Θ_P = 1 and every term has
degree ≤ (deg H − j) + j < N. If N is a power of 2, Lemma B gives Θ_Q = Θ_P = Θ and every term
has degree < (N−j)Θ + jΘ. ∎

**Proposition 4.2.** Let (P,Q,s) be a twisted collision with N ≥ 2 and suppose j0 = deg α ≥ 2.
Then Θ_α < Θ_P.

*Proof.* Let Y be a root of α(Y) = α(y0), y0 = P(t). Choose z with P(z) = Y; then
r0(z) = r0(t), so by Lemma 2.3 there is a chain t = z_0, z_1, …, z_m = z in which consecutive
elements have the same P-value or the same Q-value; all z_i have degree γ. By Lemma 4.1 each
P(z_i) − P(z_{i+1}) is zero or of degree < NΘ_P, so deg(Y − y0) < NΘ_P. As deg y0 = N, all
α-differences at y0 have relative degree < Θ_P. ∎

## 5. Proof of Theorem 1

Fix the total degree n and argue by induction on Θ_P, which ranges over a finite set (N = 1 is
trivial, so let N ≥ 2). Take the least common composite (α, β) and the dual twisted collision
(α, β, c0) of §2.

- If j0 = 1: α = T + c, β = T + c', and α∘P = β∘Q says P − Q = c + c'.
- If j0 ≥ 2: Θ_α < Θ_P by Proposition 4.2, so by induction β = α + c1, c1 ∈ F_2. Then
  α(P) − α(Q) = c1. If c1 = 1, then (P − Q) divides α(P) − α(Q) = 1, so P − Q is constant.
  If c1 = 0, then P∘s = c0∘α = c0∘β = Q∘s by (2.2), so P = Q. ∎

(The induction is well founded: Θ_α ≥ 0 always, and Θ_α < Θ_P is impossible at the least
value, so there j0 = 1.)

## 6. Consequences

- H2 and H1 (Theorem 1 with s = T), hence, with the merged reduction R1, the conjecture for all
  n ≥ 2: a(n) = 2^n for odd n, 2^n − 2^(n/2 − 1) for even n, i.e. 8·a(n) = A156232(n+4).
- A collision is never primitive (F_2(f,g) ≠ F_2(x) for n ≥ 2), and more generally every
  twisted collision is trivial.

## 7. Numerical checks

- `selfcomp.py 16`: the conjecture and "g = f + 1" for n ≤ 16, exhaustive.
- `twist.py`: Theorem 1 exhaustively for N ≤ 8 and small twists (all twisted collisions found
  have P − Q ∈ {0, 1}).
- `t1.py`: Lemma B for s = T in coefficient form, 661 random f of degree 4, 8, 16.
- `t2.py`: Lemma B with a twist s of degree 1…6, 256 random (P, s); also
  Θ_{u∘v} = max(Θ_u, Θ_v) on 400 random pairs (not needed any more).
- `gfq.c`: over F_4, F_8, F_16 the collisions with non-constant f − g found (n ≤ 8, 6, 4) are
  affine-additive or Frobenius twists of such; over F_2 none.

## 8. What was tried and failed

- Top-degree comparison in Σ D^i f(y) h^i = h(y+h): ties from 4 | n on.
- Even/odd (Cartier) recursion: the resulting system is not closed.
- Root multiplicities of h | h∘f at finite points: locally consistent.
- "P∘P = Q∘Q for the primitive part" via a semiconjugacy s∘P = P∘ρ: false.
- A product formula for the case β = α + 1 with tame degrees: unnecessary (see §0), and stuck.

## 9. Formalisation

Not done. What a Lean proof of H2 along these lines needs:
1. Lemma 2.1 (already in pull request 145773 as `commonGenerator`), the dual (2.2).
2. An algebraically closed field Ω ⊇ F_2(t) with a valuation extending the degree
   (`LocalSubring.exists_le_valuationSubring` on `AlgebraicClosure (RatFunc (ZMod 2))`),
   with (V), (R) and Taylor expansion (`Polynomial.taylor`, `hasseDeriv`).
3. Lemma 2.3 (finite closure, a product over fibres, and the base-change of a linear system).
4. Lemma B, the longest part: (S2) via `hasseDeriv_comp`, and the three-layer expansion.
5. Lemma 4.1, Proposition 4.2 and the induction on Θ.
My estimate is 1500 to 2500 lines. No Lüroth and no Galois theory is needed.
