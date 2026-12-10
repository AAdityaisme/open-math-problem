# Referee notes: Yan, "Infinite deletions from asymptotic bases", arXiv:2612.11282v1

Read 2026-12-09 from the TeX source (`scratch (not in this repository): erdos-881-order-4/dl-2612.11282/Yan_Infinite_Deletions.tex`, line numbers below refer to it). Each entry says what the paper claims, what I re-derived, and the verdict. "OK" means I re-derived the step myself and it holds as written.

Conventions of the paper: ℕ = positive integers; hA = sums of exactly h elements; Σ≤h(A) = sums of between 1 and h elements; "asymptotic basis of order h" means Σ≤h(A) contains all large integers.

## Section 2

**Lemma 2.1 (translation), l. 236.** S_A = {1} ∪ (A + 1); n ∈ Σ≤j(A ∖ D) ⟺ n + j ∈ j(S_A ∖ (D + 1)).
OK. D + 1 ⊆ [2, ∞), so 1 survives; a term ≠ 1 of S_A ∖ (D+1) is a + 1 with a ∈ A ∖ D; at least one such term since n > 0. Brute force: 140,000 cases pass.

**Nontrivial solutions, N_S(a), separated triples, l. 267–282.** OK. If x₁ = x₃ then x₂ = x₄, so a nontrivial solution has no common term. N_S is symmetric.

**Lemma 2.2, l. 284.**
- Existence of a separated triple in any infinite subset when every N_S(a) is finite: OK. After picking a, discard ⋃_{x ∈ N_S(a)} N_S(x) (finite, contains a). If y ∈ N_S(b) ∩ N_S(a) then b ∈ N_S(y) with y ∈ N_S(a), so b was discarded.
- (i) for each x at most one a ∈ D has a + x doubly represented: OK (a second representation puts x in N_S(a)).
- (ii) for each t at most two a ∈ D have t − a ∈ S: OK. Three distinct a_i with t = a_i + x_i cannot give three equal unordered pairs, so two pairs differ and give a nontrivial solution linking two elements of D.
- Brute force on 14,174 separated triples: (i) and (ii) pass.

**Lemma 2.3 (selection), l. 320.** V = multiples of m above 1.1U, containing all above 2U, each multiple L ≥ 3.9U having ≥ L/(100m) balanced pairs; ≤ K equations x = c, x − y = c, x + y = c with |c| ≥ M. Output Y ⊆ V with (i) V ∩ [1, √M] ⊆ Y, (ii) no equation solvable in Y, (iii) every L ≥ 3.9U, L ∉ 𝓗 has a balanced pair in Y.
OK. Checks made:
- Deleting c (for x = c) and c/2 (for x + y = c) handles the x = y cases; x − y = c has no x = y solution as c ≠ 0.
- Degree: at most 2 neighbours per difference equation, 1 per sum equation, so ≤ 2K ≤ 3K.
- F = V ∩ [1, √M] is untouched and independent because every equation has |c| ≥ M > 2√M. Neighbours of F are ≥ M − √M, at most 3K√M of them.
- Count of surviving pairs for L > √M: L/(100m) − K (deleted points) − K (a difference equation fixes one pair of sum L) − 3K√M·[L ≥ M − √M] ≥ L/(200m) for M large. A pair of sum L has members ≤ 0.6L, so neighbours of F only matter for L > M − √M. OK.
- Greedy choice of pairs with disjoint closed-neighbourhood unions: ball of radius 2 has ≤ 1 + 9K² vertices, pairs are disjoint, so ≥ L/(400m(1 + 9K²)) pairs. OK.
- Random selection with p = 1/(10K + 10), Y = F ∪ {selected with no selected neighbour}: Y is independent in the graph, so (ii). Per-pair success ≥ p²(1 − p)^{6K}, independent across the chosen pairs of one L, union bound over L > √M converges and is < 1 for M large. For L ≤ √M all pairs lie in F. OK.
- Last sentence (no difference equations ⇒ Y can contain all large multiples): vertices above max |c| are then isolated and undeleted; adding them keeps (ii) and (iii). OK.
- The threshold for M depends on m, U, K only, not on V or on the equations. This matters later, where the equations are chosen after M. OK.

**Remark after Lemma 2.3, l. 409.** V = multiples of m above 1.1U minus ≤ s classes mod Q up to 2U, with gcd(m, Q) = 1, Q > 1000(s + 1), U > 10⁴mQ. Count: 0.1L/m − 1 − 2s(0.1L/(mQ) + 1) ≥ L/(100m). OK: 2s/Q < 0.002 and L/m > 3.9·10⁷(s + 1).

## Section 3

**Admissible triple (A₀, Q, H), l. 438.** (i) large x ∈ A₀ ⟺ Q | x; A₀ meets every class mod Q; 3A₀ = [3, ∞). (ii) Q > 1000(|H| + 1); each h ∈ H has nonzero residue, alone in its class; finitely many nontrivial solutions in A₀ involve H.

**Lemma 3.2 (base) from Lemma 3.1 (step), l. 474–561.**
- (S₀, Q₀, ∅) with S₀ = [1, Q₀] ∪ Q₀ℕ is admissible: OK (g = 1 + 1 + (g − 2) or g = 1 + r + tQ₀).
- S ∩ [1, X_s] = H_s for all s: OK by induction from H_s = S_{s−1} ∩ [1, X_s] = S_s ∩ [1, X_s] and X_s increasing.
- 3S = [3, ∞): OK, a representation of g ≤ X_s in 3S_s has all terms in H_s.
- N_S(a) = N_{S_t}(a) for t ≥ s, a ∈ H_s, finite: OK, uses the "moreover" clause of Lemma 3.1 at every later stage and admissibility (ii) of (S_s, Q_s, H_s).
- For infinite B: separated D ⊆ B, the stages s with D_s = D and s large prescribe D; n_s ∉ 4(S_s ∖ D) and S ∩ [1, n_s] = S_s ∩ [1, n_s] because X_{s+1} > R > n_s. OK.
- ℕ ∖ 2S infinite (not needed for #881, only for "least order"): OK. A nonzero difference has finitely many representations; four t_i ∈ 2(S ∖ D), pigeonhole on d_i ∈ D.

Verdict for Sections 2 and 3: no gap. Everything rests on Lemma 3.1.

## Section 4: Lemma 3.1 (one stage)

Statement (l. 455): from an admissible (A₀, Q, H) and R, get an admissible (A′, q, P) and X > R with H ⊆ P = A₀ ∩ [1, X] = A′ ∩ [1, X], the same nontrivial solutions involving H in A₀ and A′, and, if a triple D ⊆ H separated in A₀ is prescribed, some n > X with n ∉ 4(A′ ∖ D).

**Step 1 (new modulus), l. 616–703.** X large; P = A₀ ∩ [1, X] holds H and every entry of every nontrivial solution involving H; prime q > 10⁶Q(X + 1); representatives e_j (e_j = j for j ∈ P; otherwise lacunary, > 10X, each > 10× the last, with e_j mod Q outside H ∪ (−H) ∪ {0}, spread evenly over the allowed classes); T = multiples of Q above X whose residue mod q is outside P; F = {e_j : j ∉ P}; A₁ = P ∪ F ∪ (T ∖ T₀).
- Allowed classes mod Q exist: Q − 2|H| − 1 > 0. OK.
- Solutions h + x = y + z involving F. T on both sides ⇒ the remaining right term ≡ h mod Q ⇒ equals h (h alone in its class in A₀; F avoids the class of h; T is ≡ 0) ⇒ trivial. y, z ∈ T ⇒ x ≡ −h mod Q, excluded for x ∈ F. No T term ⇒ the largest F term f beats the other side (no common term, other terms ≤ max(X, f/10)). OK.
- Exactly one T term: it is determined, |T₀| ≤ 3|H|(|P| + q)², and t ≥ 0.9f ≥ 0.8 min F. I checked all positions of t and f (t beside h; t opposite h with f beside h; t and f on the same side opposite h is impossible by size). OK.
- Solutions involving h without an F term live in P ∪ T ⊆ A₀, hence in P by the choice of X. So the nontrivial solutions involving H are the same in A₀ and A₁. OK.
- Every p ∈ P is alone in its class mod q in A₁. OK.
- 3A₁ = [3, ∞): for g > X, L = g − e, ≥ 0.1L/Q − 1 balanced pairs of multiples of Q; loss from the classes of P mod q is 0 when L < q/2 and < 10⁻⁵L/Q otherwise; loss from T₀ is < 0.01L/Q and only when L ≥ 0.8 min F. Arithmetic re-done: (0.2 + 4Q)X/q < 4.2·10⁻⁶, and 0.008/0.8 = 0.01. OK.
- U > 10⁴Qq with X, all e_j, T₀ below U/100; E₀ = A₁ ∩ [1, U]; [3, 1.4U] ⊆ 3E₀ since 0.6·1.4 < 1; elements of E₀ above U/100 are multiples of Q; E₀ holds every multiple of Q in [U/10, U/5] with residue mod q outside P. OK.

**Step 2 (multiples of q), l. 705–757.** V = multiples of q above 1.1U, minus those ≤ 2U whose class mod Q is in −H.
- (4.3) [3, 4U] ⊆ 3(E₀ ∪ (V ∩ [1, 4U])): choice of j ∉ P with (g − j) mod q ∉ P and (g − e_j) mod Q ∉ −H; failures ≤ |P| + |H|(1 + q/(Q − 2|H| − 1)) < q − |P|. Then w ∈ [U/10, U/5], a multiple of Q with w ≡ g − e_j mod q, lies in E₀, and g − e_j − w ∈ (1.19U, 4U] is in V. OK.
- Nontrivial p + x = f + g with a V term: V on both sides forces the other right term to be p (trivial); so x ∈ V, f, g ∈ E₀ ∩ (U/100, U], both multiples of Q, x ≤ 2U, x ≡ −p mod Q, so p ∉ H. OK.
- No triple prescribed: A′ = E₀ ∪ V. Coverage above 4U by the Remark with m = q, s = |H| (its hypotheses gcd(q, Q) = 1, Q > 1000(|H| + 1), U > 10⁴qQ hold). Admissibility of (A′, q, P): large elements are exactly the multiples of q; all classes met by the e_j; q > 1000(|P| + 1); p alone in its class and nonzero mod q; finitely many solutions involve P; A′ ∩ [1, X] = P because F > 10X and T > X. OK.

**Step 3 (a triple D is prescribed; b = min D), l. 758–905.** W = two lacunary representatives (> 100(M + U), ratio > 10) of every class mod q outside P; E = E₀ ∪ W; Y ⊆ V to be chosen; V₀ = (E ∪ Y) ∖ D.
- Observation: a signed sum of ≤ 8 elements of E with a W term left after cancellation has absolute value > M (≥ 0.3w > 30(M + U)). OK. So no nontrivial solution in E involves W.
- Claim 1 (solutions involving H stay inside P). With a Y term and no W term: Step 2. With a W term: Y on both sides forces the other right term to be h; so one variable (its value is a signed sum of 3 fixed terms with a W term left, so |c| > M) or f, g ∈ Y with f + g = h + x ∈ 2E, x ∈ W, c > M. OK.
- Claim 2 (first exceptional case). Choice of a(x):
  - x ∈ P: condition (b − a − x) mod q ∉ P is automatic (the residue lies in (q − 2X, q) and q > 3X); uniqueness of a + x in 2E fails for at most one a by Lemma 2.2(i), using that solutions involving H in E are solutions in A₀. OK.
  - x ∈ E ∖ P: uniqueness automatic; the residue condition fails only if a + p equals the one integer in [2, 2X] congruent to b − x, at most two a by Lemma 2.2(ii). OK.
  - x ∈ Y: a(x) = b, class 0 ∉ P, one common y₀ ∈ W. OK.
  - f + g = a(x) + x in E ∪ Y only trivially (Claim 1). OK.
  - a(x) + x + y(x) = r₁ + r₂ + r₃ in V₀: at most one r_i in Y (two would force the third to be b ∉ V₀; three contradicts ≡ b ≠ 0); no r_i equals y(x) (uniqueness); so a W term survives cancellation. All fixed: impossible. One variable: exclude z = c. Two variables (x and one r_i): exclude z₁ − z₂ = r_j + r_k − b − y₀. Every constant has |c| > M.
  - The point I pressed hardest: x ranges over the infinite, not yet chosen set Y, but the excluded equations do not depend on x when x ∈ Y (a(x) = b and y(x) = y₀ are the same for all of Y), so the family is finite and fixed before Y. OK.
- Claim 3 (second exceptional case). u_j ≠ v_j in W with classes i and j − i, i ∉ P ∪ (j − P). In (4.6): c₁, c₂ ∉ Y (else the other is b); r₁ + r₂ + r₃ ≡ b so at most one r_i ∈ Y; if u_j or v_j is missing from the r_i, a W term survives (e_j ∈ E₀), the 8-term relation is impossible when all fixed and gives one excluded value otherwise. OK. The distinctness of u_j and v_j is used later and holds.

**Step 4 (the finite set O), l. 906–956.**
- K = r + |H|(r + 1)³ + (r + 1)⁴ + qr²(r + 1)³ with r = |E| = |E₀| + 2(q − |P|): each pattern of fixed/variable positions gives at most one equation. K does not depend on M, the constants are > M in absolute value, and the threshold for M in Lemma 2.3 depends only on (q, U, K). So the order "choose M, then W, then the equations, then Y" is legitimate. OK.
- Y ⊇ V ∩ [1, 4U] as √M > 10U; 3(E ∪ Y) = [3, ∞): below 4U by (4.3), above by Lemma 2.3(iii), and when g − e_j is an excluded sum it lies in 2E (only Claim 1 excludes sums). OK.
- C > 100 max{U, max E}, O = (E ∪ Y) ∩ [1, C], [3, 1.4C] ⊆ 3O (0.6·1.4 = 0.84 < 1). Elements of O above C/100 are multiples of q. OK.
- (4.5) a(x) + x + y(x) ∉ 3O′ for x ∈ O, and (4.8): c₁ + c₂ + u_j + v_j − e_j ∈ 3O′ ⇒ c₁ + c₂ − e_j ∈ O′. OK.

**Step 5 (the target n), l. 958–1005.** n ≡ b (mod q), chosen after O. Lemma 2.3 again with m = q, C for U, V = all multiples of q above 1.1C, equations x = c (c ∈ n − 3O′) and x + y = c (c ∈ n − 2O′), parameter M_Z = n − 3C.
- Hypotheses of Lemma 2.3: C > 1000q; balanced-pair count by the last line of the Remark (no class deleted). The lemma asks |c| ≥ M and every constant is ≥ n − 3C. K = |O|³ + |O|² is fixed before n. OK.
- No difference equations, so Z may contain all large multiples of q (last sentence of Lemma 2.3, checked above). Z ⊇ multiples of q in (1.1C, 5C] because √M_Z > 5C. OK.
- n ∉ 4(O′ ∪ Z): four terms of O′ sum to ≤ 4C < n; one or two Z terms are the excluded equations (x = y included); three Z terms force the fourth to be ≡ b, hence b ∉ O′; four force q | n. OK.
- Adjoined elements z_x = n − a(x) − x − y(x) (x ∈ O) and z_{j,c₁,c₂} = n + e_j − c₁ − c₂ − u_j − v_j (c₁ + c₂ ≡ b, c₁ + c₂ − e_j ∉ O′): both ≡ 0 mod q (the class of y(x) is b − a(x) − x; classes of u_j, v_j sum to j), both ≥ n − 4C > 1.1C. OK.
- n ∉ 4(A′ ∖ D): a representation must use an adjoined z; then n − z < 1.1C (c₁, c₂ ∈ E because neither can be a multiple of q), so the other three terms are in O′; first kind contradicts (4.5), second kind contradicts (4.8) plus the defining condition c₁ + c₂ − e_j ∉ O′. Two adjoined terms are impossible by size. OK.
- This is the whole trick, and it is where the paper avoids the wall our design hit: every planted element is within 4C of n, so a 4-fold representation of n that uses one is completed inside the finite set O′, where finitely many lacunary helpers control it. The large set Z only has to avoid finitely many values and pair sums near n. It never has to be B₂.

**Step 6 (admissibility of (A′, q, P)), l. 1007–1052.**
- 3A′ = [3, ∞): [3, 1.4C] by (4.7); (1.4C, 4C] as e_j + w + z with w a multiple of q in [3U, 4U] (in Y, hence in O) and z ∈ Z ∩ (1.1C, 4C]; above 4C as e_j + 2Z unless g − e_j ∈ n − 2O′, and then g = a(x) + y(x) + z_x or g = u_j + v_j + z_{j,c₁,c₂}. The first uses a(x) ∈ D, which is allowed: D is removed only when n is tested. OK.
- n itself is covered (it must be, as 3A′ = [3, ∞)): n − b is a multiple of q, and either lies in 2Z or falls under the two exceptional cases. Consistent with n ∉ 4(A′ ∖ D) because those representations use an element of D. OK.
- Nontrivial solutions p + x = f + g with p ∈ P lie in O: three cases by which side holds an element of A′ ∖ O (all multiples of q above 1.1C). OK.
- A′ ∩ [1, X] = P, q > 1000(|P| + 1), each p alone in a nonzero class mod q, A′ eventually equals the multiples of q, all classes met. OK.

Verdict for Section 4: no gap found. Two cosmetic points: the degree bound 3K could be 2K, and Step 5 says "at least n − 3C" where the lemma's hypothesis is |c| ≥ M (consistent as written).

## Section 5: Theorem 1.1, and order 4 in particular

- k = 3: A = {s − 1 : s ∈ S, s ≥ 2}, S_A = S because 1, 2 ∈ S. Lemma 2.1 turns 3S = [3, ∞) into Σ≤3(A) = ℕ and n ∉ 4(S ∖ (D + 1)) into n − 4 ∉ Σ≤4(A ∖ D). OK.
- k ≥ 4, m = k − 2: A_k = {1} ∪ m·A. Σ≤k(A_k) = ℕ by n = mq + r, at most 3 + (m − 1) = k terms. OK.
- (5.1) lift: mu + m − 1 ∈ Σ≤m−1+j({1} ∪ m·C) ⟺ u ∈ Σ≤j(C) when 1 ∈ C. Re-derived: with s terms of m·C and t ones, t = m − 1 + ℓm, so u = Σc_i + ℓ with s + ℓ ≤ j − (m − 1)ℓ ≤ j, and ℓ is ℓ copies of 1 ∈ C. Brute force: 360,000 cases pass.
- Infinite B ⊆ A_k gives infinite B₀ = {a ∈ A : ma ∈ B} ∖ {1}; D₀ ⊆ B₀ from k = 3; D = m·D₀ ⊆ B; A_k ∖ D = {1} ∪ m·(A ∖ D₀) with 1 ∈ A ∖ D₀. Lift with j = 4 gives infinitely many integers outside Σ≤k+1(A_k ∖ D). OK.
- **Order 4 is the case m = 2:** A₄ = {1} ∪ 2·A₃. Every positive integer is a sum of at most 4 elements, and for every infinite B there is a triple D ⊆ B with infinitely many odd integers 2u + 1 outside Σ≤5(A₄ ∖ D).

## From Theorem 1.1 at k = 4 to the statement in the brief (0 ∈ A, exact sums)

Put G = A₄ ∪ {0}. Then 4G ⊇ ℕ ∪ {0}, so G is an asymptotic basis of order 4 with exact sums. For infinite B ⊆ G take the triple D ⊆ B ∖ {0}. Then G ∖ B ⊆ (A₄ ∖ D) ∪ {0}, so 5(G ∖ B) ⊆ {0} ∪ Σ≤5(A₄ ∖ D) and 4(G ∖ B) ⊆ {0} ∪ Σ≤4(A₄ ∖ D) both miss infinitely many integers. So G is minimal in the sense of #881 at order 4, and no infinite B leaves a basis of order 5. Brute force of the chain "n ∉ 4(S ∖ D′) ⟺ 2(n − 4) + 1 ∉ Σ≤5(A₄ ∖ 2D)" on random finite sets: 16,800 cases pass (`yan_checks.py`).

The paper's closing remark gives the exact-sum version without 0 as well (S = {1} ∪ (A_k + 1)).

## Overall verdict

I found no gap in any step. The proof is elementary (one probabilistic lemma with a union bound, the rest is residues and size comparisons), about 20 pages, and every parameter is chosen in a legal order. What I did not do: I did not build a numerical instance of a stage (the constants put q above 10⁶·Q·X, out of reach), nothing is machine-checked, and nobody else has refereed it that I can find. My confidence that Theorem 1.1 is correct as stated: about 90%. Most of the remaining doubt is the usual risk of one reader on a long case analysis (Step 1's T₀ cases and Claim 2), not any specific suspicion.

## Second pass (same day) on the parts I trusted least

Re-read and re-derived from the source, independently of the first pass: Step 1 (all positions of the single T term and of the largest F term; the pair count with the 10⁻⁵ and 0.01 losses), Step 2 (the count of bad j; the class of g − e_j − w mod Q), Claim 2 and Claim 3. Same verdict.

One reading the paper leaves implicit, and which I checked is harmless: the two representatives of class 0 in W are multiples of q above 2U, so they lie in V and may or may not land in Y. The "each term is fixed or a variable" bookkeeping has to treat a term that lies in E as fixed even if it is also in Y. With that reading every pattern is still enumerated, and the congruence arguments ("at most one r_i is in Y") only use divisibility by q, where they hold for every multiple of q in E ∪ Y (two such r_i force the third to be b). Nothing changes.
