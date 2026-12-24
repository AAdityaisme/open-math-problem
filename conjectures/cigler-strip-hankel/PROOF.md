# Proof of Cigler's Conjectures 3.1 and 3.2 (arXiv:1501.04750v6), corrected exponent

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23. Paper proof, all parameters. Lean now proves the whole statement (`CiglerStripHankel.statement`);
its Part 3 route differs in detail from Steps 3–4 here (no Jacobi theorem, no σ_0); see RESULT.md item 4.

## Statement (corrected)

Binomials C(m,i) are 0 when m < 0 or i ∉ [0,m]; this is the reading under which Cigler's
a(n,K,1) count strip paths (we checked his t = 1 counts). For K ≥ 2 put

    a(n,K,t) = Σ_{j∈ℤ} (-1)^j Σ_{ℓ≥|j|} C(⌊(n+(K-2)j)/2⌋, ℓ-j) · C(⌊(n+1-(K-2)j)/2⌋, ℓ+j) · t^ℓ,
    d(n,K,t) = det( a(i+j,K,t) )_{i,j=0..n},
    a(n,t) = Σ_j C(⌊n/2⌋,j) C(⌊(n+1)/2⌋,j) t^j,      D(m,n,t) = det( a(i+j+m,t) )_{i,j=0..n},
    N_n(t) = Narayana polynomial (N_0 = 1, N_n = Σ_k (1/n) C(n,k) C(n,k-1) t^k),
    D_N(m,n,t) = det( N_{i+j+m}(t) )_{i,j=0..n},       D = D_N = 1 for n < 0.

**Theorem.** Let K = 2k or K = 2k+1 with k ≥ 1.
1. d(n,K,t) = t^⌊(n+1)²/4⌋ for 0 ≤ n ≤ k. (Cigler prints ⌊(n+1)²/2⌋; that fails at n = 1, where d = t.)
2. d(n,K,t) = 0 for n ≥ 2k.
3. For 1 ≤ r ≤ k-1:
   (3.3) d(k+r, 2k, t)   = t^(k+r) (t-1)^(r²) D(2r, k-2-r, t);
   (3.4) d(k+r, 2k+1, t) = t^(k+r) (t-1)^(r²) D_N(r, ⌊(k-2-r)/2⌋, t) D_N(r+1, ⌊(k-3-r)/2⌋, t).

Everything is an identity of polynomials in t, so we may work over the field 𝕂 = ℚ(t).
Write μ_n = a(n,K,t), H_n(c) = det(c_{i+j})_{0≤i,j<n} (size n, H_0 = 1), H_n^{(s)}(c) = det(c_{s+i+j}).
So d(n,K,t) = H_{n+1}(μ). Put M = 2k.

## Step 1. The generating function

Let σ = σ(z) ∈ z·𝕂[[z]] be the root of z σ² − (1+(1−t)z²) σ + z = 0 with σ(0) = 0, so
σ + 1/σ = 1/z + (1−t)z and (1−zσ)(1−z/σ) = t z².

**Lemma 1.** Σ_n a(n,t) zⁿ = σ/(z(1−σ)), and with w = t z² σ^K/(1−zσ)²,

    A_K(z) := Σ_n a(n,K,t) zⁿ = (σ − w) / ( z (1−σ)(1+w) ).

*Proof.* Write the j-th summand as T_j(n). With α = ⌊(n+e)/2⌋, β = n−α, e = (K−2)j, substituting
i = ℓ−j (j ≥ 0) or i = ℓ+j (j < 0) gives T_j = t^j F(α,β,2j) for j ≥ 0 and T_j = t^{|j|} F(β,α,2|j|)
for j < 0, where F(α,β,d) = Σ_i C(α,i) C(β,i+d) tⁱ. For d ≥ 0,
Σ_{α,β≥0} F(α,β,d) u^α v^β = (v/(1−v))^d / ((1−u)(1−v) − tuv). Here α−β = e−ε with ε ∈ {0,1}
the parity of n+e, so Σ_n T_j(n) zⁿ (j ≥ 1) is t^j times the sum of the coefficients of s^e and s^{e−1} in
Φ(s) = (z/(s−z))^{2j} / ((1−zs)(1−z/s) − tz²) = −(z/(s−z))^{2j} s / (z (s−σ)(s−1/σ)).
Take t ∈ (0,1) and z ∈ (0,ε) small: everything converges absolutely on |s| = 1, the poles
s = 0, z, σ lie inside and 1/σ outside, and for c + 2j ≥ 0 (true here: c + 2j ≥ Kj−1 ≥ 1 > 0) there is no residue
at ∞, so [s^c]Φ = −Res_{s=1/σ} Φ s^{−c−1} = z^{2j−1} σ^c / ((1/σ−z)^{2j} (1/σ−σ)). The j < 0 terms are the
mirror image (exponents e, e+1). Adding j and −j:
G_j + G_{−j} = w^j (1+σ)/(z(1−σ)). The j = 0 term gives [s⁰] + [s^{−1}] = σ/(z(1−σ)): [s⁰]Φ_0 = σ/(z(1−σ²)), and for c = −1, Φ_0(s) = −z^{−1}s^{−1} + O(s^{−2})
at ∞, so Res_{s=∞} Φ_0 = +1/z and [s^{−1}]Φ_0 = −Res_{1/σ} − Res_∞ = 1/(z(1−σ²)) − 1/z = σ²/(z(1−σ²)).
All terms T_j(n)zⁿ are ≥ 0 for these t, z and Σ_j G_j < ∞, so Fubini justifies swapping Σ_n and Σ_j. Summing Σ_{j≥1} (−w)^j = −w/(1+w) gives the formula. Both
sides are power series in z whose coefficients are polynomials in t that agree on an interval, so the
identity is formal. ∎ (Checked to order z³⁶ for K = 3..13 at t = 3/7 and −5/2: `checks/chk1.py`.)

Since w = O(z^{K+2}), **a(n,K,t) = a(n,t) for n ≤ K.** (Directly: the j ≠ 0 terms vanish unless n ≥ K+1.)

## Step 2. A rational form P_K/Q_K

Put x = 1/z, X = x², and define polynomials in 𝕂[x]:

    E_0 = 1,  E_1 = X − t,  E_{m+1} = (X+1−t) E_m − X E_{m−1};
    K = 2k+1:  P_K = x E_{k−1},               Q_K = E_k − x E_{k−1};
    K = 2k:    P_K = x (E_{k−1} + x E_{k−2}),  Q_K = E_k − X E_{k−2}       (k ≥ 2; k = 1: P = x+1, Q = X−1−t).

Q_K is monic of degree M = 2k, deg P_K = 2k−1, and for K ≥ 3, Q_K(0) = E_k(0) = −t(1−t)^{k−1} ≠ 0
(for K = 2, Q_2(0) = −(1+t) ≠ 0).

**Lemma 2.** f(x) := Σ_n μ_n x^{−n−1} = P_K/Q_K.

*Proof.* Put Φ_K = (x−σ) − σ^K(xσ−1). From Lemma 1 (multiply out, using (1−zσ)(1−z/σ) = tz²),
f = zA_K = N/D with D = (1−σ)(1 − zσ + σ^{K−1}(σ−z)) and N + D = (1−zσ) − σ^K(σ−z), hence
f/(1+f) = σ Φ_{K−2}/Φ_K. The sequence g_m = σ^{−m}Φ_{2m+1} satisfies g_{m+1} = (σ+σ^{−1}) g_m − g_{m−1}
with σ+σ^{−1} = (X+1−t)/x, so x^{m−1} g_m/(1−σ²) satisfies the E-recurrence; checking m = 0, 1 gives
E_m = x^{m−1} σ^{−m} Φ_{2m+1}/(1−σ²), and then E_m + xE_{m−1} = x^{m−1} σ^{−m} Φ_{2m}/(1−σ).
These give P_K/(P_K+Q_K) = σΦ_{K−2}/Φ_K in both parities, i.e. f/(1+f) = P/(P+Q). For K = 2 directly:
Φ_0 = (x+1)(1−σ) and Φ_2/(σ(1−σ)) = X+x−t, so P_2/(P_2+Q_2) = (x+1)/(X+x−t) with P_2 = x+1, Q_2 = X−1−t. ∎

These identities hold for either root σ of σ² − (σ+σ^{−1})σ + 1 = 0; Step 4 uses the root at x = 0.

**Part 2 of the theorem.** Q_K·f = P_K is a polynomial, so Σ_{i=0}^{M} q_i μ_{m+i} = 0 for all m ≥ 0:
columns 0..M of any (n+1)×(n+1) Hankel matrix with n ≥ M are dependent. So d(n,K,t) = 0 for n ≥ 2k. ∎

**Lemma 3 (key congruence).** With Q' = Q_{2k−1} = E_{k−1} − x E_{k−2} (k ≥ 2), in both parities

    P_K · x Q' = t x^{2k−2} + x² E_{k−2} · Q_K.

*Proof.* Casoratian: E_m² − E_{m+1}E_{m−1} = t X^{m−1} (m ≥ 1), by induction (it is multiplied by X
at each step; m = 1 gives (X−t)² − E_2 = t). Odd K: x²E_{k−1}² − x³E_{k−1}E_{k−2}, and xE_{k−1} = E_k − Q_K.
Even K: x²(E_{k−1}² − X E_{k−2}²), and X E_{k−2} = E_k − Q_K. Both reduce to
x²(E_{k−1}² − E_kE_{k−2}) + x²E_{k−2}Q_K. ∎ (Lean: `CiglerStripHankel.congr_odd`, `congr_even`.)

Since x is invertible mod Q_K (Q_K(0) ≠ 0), gcd(P_K, Q_K) = 1.

## Step 3. Duality of complementary Hankel minors

**Lemma 4.** Let Q ∈ 𝕂[x] be monic of degree M, deg P < M, gcd(P,Q) = 1, P/Q = Σ μ_n x^{−n−1},
R the inverse of P mod Q (deg R < M), R/Q = Σ ν_n x^{−n−1}. Then for 0 ≤ n ≤ M,

    H_n(μ) = H_M(μ) · H_{M−n}(ν).

*Proof.* On V = 𝕂[x]/(Q) let ℓ(g) = [x^{−1}](g/Q) (well defined) and B(g,h) = ℓ(Pgh). Its Gram matrix in
the basis e_i = xⁱ is G = (μ_{i+j}), invertible since P is a unit. ℓ(xˢ) = 0 for s < M−1 and 1 for s = M−1.
Let f_j be the B-dual basis; its Gram matrix is G^{−1}, and Jacobi's complementary-minor theorem gives
H_n(μ) = det G · det((G^{−1})_{[n,M)}) = H_M(μ) · det(B(f_i,f_j))_{i,j≥n}. The span W of f_n..f_{M−1} is
{g : ℓ(xⁱPg) = 0, i < n}; with u = Pg mod Q these conditions are triangular and say deg u < M−n, so
W = R·V_{M−n}, with basis R xʲ (j < M−n). In that basis B(Rxⁱ, Rxʲ) = ℓ(R x^{i+j}) = ν_{i+j}, and the change
of basis to (f_i) has entries B(e_i, Rxʲ) = ℓ(x^{i+j}) (i ≥ n): anti-triangular with 1 on the
anti-diagonal, determinant ±1. So det(B(f_i,f_j))_{i,j≥n} = H_{M−n}(ν). ∎

## Step 4. The dual sequence, read off at x = 0

From here on k ≥ 2 (k = 1 has no gap 1 ≤ r ≤ k−1, and Parts 1–2 are already proved).

By Lemma 3, x^{M−2}R ≡ t^{−1} x Q' (mod Q_K), so x^{M−2}·R/Q_K = A + h with h = xQ'/(tQ_K) and A a
polynomial. Expanding at ∞, A = Σ_{n=0}^{M−3} ν_n x^{M−3−n}. R/Q_K has no pole at 0, so A + h = O(x^{M−2})
in 𝕂[[x]], i.e.

    ν_{M−3−i} = ρ_i := −[xⁱ] h   (0 ≤ i ≤ M−3).

Now take σ_0 ∈ x𝕂[[x]], the root at x = 0: x σ² − (1−t+x²) σ + x = 0. With Ψ_m = (x−σ) + σ^{m−1}(xσ−1),
Step 2 gives Q_{2k+1} = x^{k−1}σ^{−k}Ψ_{2k+1}/(1+σ) and Q_{2k} = x^{k−1}σ^{−k}Ψ_{2k}, so
h = σΨ_{2k−1}/(tΨ_{2k+1}) (K odd) or σΨ_{2k−1}/(t(1+σ)Ψ_{2k}) (K even). Since x − σ_0 = x·(unit),
σ_0^{m−1}(xσ_0−1)/(x−σ_0) = O(x^{m−2}), so both Ψ-ratios are 1 + O(x^{2k−3}) and, for i ≤ M−3,

    K odd:  ρ_i = −[xⁱ] σ_0/t,        K even: ρ_i = −[xⁱ] σ_0/(t(1+σ_0)).

*Odd K.* σ_0 = x S(x²) with yS² − (1−t+y)S + 1 = 0, and S(y) = Ñ(y/(1−t)²)/(1−t), where Ñ(u) = Σ N_m uᵐ
satisfies uÑ² − (1+u(1−t))Ñ + 1 = 0 (the Narayana equation F = u(1+F)(t+F), Ñ = 1+F). So
ρ_{2m+1} = N_m/(t(t−1)^{2m+1}) and ρ_{2m} = 0.

*Even K.* σ_0(x) = σ(x/(1−t)) with σ from Step 1, and σ is odd, so with τ = −σ_0 = σ(x/(t−1)):
−σ_0/(1+σ_0) = τ/(1−τ) = z′ Σ a(n,t) z′ⁿ, z′ = x/(t−1) (Lemma 1). So ρ_0 = 0, ρ_i = a(i−1,t)/(t(t−1)^i).

## Step 5. Assembly

Fix 0 ≤ r ≤ k−1, n = k+r+1, L = M−n = k−r−1. Lemma 4: d(k+r) = H_M(μ)·H_L(ν). Reversing the order of rows
and columns, H_L(ν) = det(ν_{2L−2−i−j}) = H_L^{(2r+1)}(ρ), using ρ_{2r+1} .. ρ_{2k−3}, all inside the range
of Step 4. Pull t^{−1}(t−1)^{−(2r+1)−i−j} out of entry (i,j): the factor is t^{−L}(t−1)^{−L(2r+L)}.

* K even: H_L^{(2r+1)}(ρ) = t^{−L}(t−1)^{−L(2r+L)} D(2r, k−2−r).
* K odd: the remaining matrix (γ_{i+j}) has γ_{2p} = N_{r+p} and γ_odd = 0. Ordering even indices first
  makes it block diagonal: det = D_N(r, ⌈L/2⌉−1)·D_N(r+1, ⌊L/2⌋−1) = D_N(r, ⌊(k−2−r)/2⌋)·D_N(r+1, ⌊(k−3−r)/2⌋).

**Part 1.** For n ≤ k the entries a(i+j,K,t) have i+j ≤ 2k ≤ K, so they equal a(i+j,t) (Step 1), and
d(n,K,t) = D(0,n,t). By Lemma 1, Σ a(n,t)zⁿ = 1/(1 − z − tz²U) with U = 1/(1−zσ), and U = 1/(1 − z²/(1 − tz²U)).
So the J-fraction has b_0 = 1, b_i = 0 (i ≥ 1), λ = t,1,t,1,…, and Heilermann's formula gives
D(0,n,t) = Π_{i=1}^{n} λ_i^{n+1−i} = t^{n + (n−2) + …} = t^⌊(n+1)²/4⌋. ∎ (Lean: `CiglerStripHankel.part1`, which
proves the J-fraction through an explicit Stieltjes table rather than through Lemma 1.)

**H_M(μ).** At r = 0, part 1 gives d(k) = t^⌊(k+1)²/4⌋. Then H_{k−1}(ν) is t^{−(k−1)}(t−1)^{−(k−1)²} times
D(0,k−2) = t^⌊(k−1)²/4⌋ (K even), or times D_N(0,⌈(k−1)/2⌉−1)·D_N(1,⌊(k−1)/2⌋−1) (K odd). The Narayana
S-fraction (α = t,1,t,1,…) gives H_p^{(0)}(N) = t^{p(p−1)/2} and H_q^{(1)}(N) = t^{q(q+1)/2}. In both cases the
t-exponents differ by exactly k, so

    H_M(μ) = d(2k−1, K, t) = t^{2k−1} (t−1)^{(k−1)²}.

**Part 3.** For 1 ≤ r ≤ k−1: d(k+r) = t^{2k−1}(t−1)^{(k−1)²} · t^{−(k−r−1)}(t−1)^{−(k−r−1)(k+r−1)} · [D or D_N·D_N]
= t^{k+r}(t−1)^{r²} · [D(2r,k−2−r) or D_N(r,⌊(k−2−r)/2⌋)·D_N(r+1,⌊(k−3−r)/2⌋)],
because (k−1)² − (k−1−r)(k−1+r) = r². This is (3.3) and (3.4). ∎

## Checks

* `checks/verify.py 26`: all three parts, K = 4..26, two random t mod 2⁶¹−1, n = 2k..2k+3 for part 2: 0 failures.
* `checks/chk1.py`: Lemma 1 to order 36. Lemma 3 and the form of ν for K = 4..9 were also checked by a sympy script (`dual3.py`) not kept in `checks/`; the Lean file proves Lemma 3 for all K.

## How light is this?

It is not a one-liner. Steps 2–5 are pure algebra and easy to check. Step 1 is the only analytic step:
a residue computation, done carefully and checked to high order. Step 3 is a classical fact (Hankel/Bezoutian
inverse, Jacobi minors) with a full proof given here. Heilermann's formula and the Narayana S-fraction are
textbook (e.g. Krattenthaler, *Advanced determinant calculus: a complement*, Thm 29; Flajolet 1980).
