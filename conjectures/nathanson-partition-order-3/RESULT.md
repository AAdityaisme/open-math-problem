**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

settled: order 3 only. Full paper proof below. **Both directions are now checked in Lean** (2026-12-10 late evening: `lean/NathansonOrder3Main.lean`, theorem `nathanson_order_three`, 1,644 lines over five files, standard axioms only, re-run by the orchestrator; see section 10). An earlier version of this line said the minimal direction was on paper only. Refereed once by a different model (Gemini 4 Hydrogen, `REFEREE.md`, 2026-12-10: no error found, two wording fixes applied). Part of the result was already published (section 9); one related paper is still unread.

# Nathanson's partition problem for minimal asymptotic bases, order 3

Updated: 2026-12-10 21:45 PST (an earlier version of this line said "2026-12-11 01:30 PST"; that time was not read from the clock and was wrong). Drafted by a research sub-agent (Claude Fable 5.2), directed by Aadi. Scripts: `checks/` in this folder (copies; they were run in `/Users/aadi/code/conjectures-scratch/round2-edge/nath/`, where the scan outputs also are). Lean: `lean/NathansonOrder3.lean`.

Claim labels: **proved here** (full argument below), **computed** (command given), **cited** (source and theorem).

## 1. The problem

ℕ = {0, 1, 2, …}. For W ⊆ ℕ let A(W) be the set of positive integers all of whose binary digits 1 sit at positions in W. Let ℕ = W₁ ⊔ W₂ ⊔ W₃ be a partition into three infinite sets and A = A(W₁) ∪ A(W₂) ∪ A(W₃).

A is an asymptotic basis of order 3 (every n ≥ 3 is a sum of three elements of A; Nathanson 1988, proof in 3.1). It is *minimal* if for every a ∈ A the set A ∖ {a} is no longer one.

**Nathanson's problem (1988), order 3:** for which partitions is A minimal?

- Source that calls it open (read): Min Tang, arXiv:2610.23152, 16 Oct 2026, Problem 1 and the lines after it: Chen and Chen "completely characterized the binary problem for h = 2 … A general characterization is still open." Also Chen, Sándor, Yang, C. R. Math. 362 (2024) 71–76, arXiv:2301.11148, Problem 1.
- Known at order 3 before this note (read in arXiv:2301.11148): minimal if every class contains two consecutive integers; minimal if 0 ∈ W₁ and W₂, W₃ each contain two consecutive integers; minimal under a counting condition; some explicit periodic partitions. Order 2 was settled by Chen and Chen (2011).

## 2. Result

Call the three classes *colours*. For two different classes X, Y write **Y ◁ X** if Y − 1 ⊆ X, that is: 0 ∉ Y and every element of Y is immediately preceded by an element of X.

A **witness** for a pair with Y ◁ X is an integer p ∈ X such that either p + 1 ∈ X, or p ≥ 1 and p + 1 is in the third class.

> **Theorem (proved here).** Let ℕ = W₁ ⊔ W₂ ⊔ W₃ with all three classes infinite. Then A is **not** a minimal asymptotic basis of order 3 if and only if some pair of classes with Y ◁ X has a witness.
>
> Equivalently, A is minimal if and only if for every pair with Y − 1 ⊆ X: every p ≥ 1 in X has p + 1 ∈ Y, and 0, 1 are not both in X.
>
> Moreover, if p is a witness for Y ◁ X, then every n > 2^(p+3) is a sum of three elements of A ∖ {2^(p+1)}.

Consequences (each one line from the theorem):

1. If no class is contained in (another class) + 1, A is minimal. This contains both earlier order-3 theorems quoted above, because a class with two consecutive integers, or containing 0, is never the Y of a relation.
2. If Y ◁ X and X contains two consecutive integers, A is not minimal. This is the order-3 form of the Chen–Chen obstruction.
3. New minimal examples: any colouring that is a concatenation of blocks "x y" and "z z", both used infinitely often, whose first block is "x y" (wording fixed 2026-12-10 after the referee: an extra leading x, or a leading "z z", creates a witness) (the only relation is y ◁ x and it has no witness). The simplest is period x y z z; none of the earlier theorems quoted in section 1 covers it (only one class has two consecutive integers, and the counting condition holds for t = 1 only).
4. A non-minimal example in which no class has two consecutive integers: period x z x y. Here W_x is the even numbers, both other classes are shifts of it, p = 2 is a witness, and 8 is removable.
5. Position 0 matters: x z (x y z)(x y z)… is minimal, while z x z (x y z)(x y z)… is not (witness p = 1, 4 is removable), and z z (x y z)(x y z)… is not (x ◁ z with witness p = 0, 2 is removable).

Items 3 to 5 were also confirmed by brute force (`examples.py`, section 4).

## 3. Proof

### 3.1 Setup

χ(b) is the colour of position b; W_c the class of colour c; A_c = A(W_c). The three A_c are disjoint. For n ≥ 0 and a colour c, the *colour part* n_c is the sum of 2^b over the binary digits b of n with χ(b) = c. supp(m) is the set of positions of the binary digits 1 of m.

A *representation* of n is a multiset {e₁, e₂, e₃} of elements of A with sum n; its *type* is the multiset of colours of e₁, e₂, e₃. For a ∈ A, E_a is the set of n that have a representation and all of whose representations contain a. A is minimal iff E_a is infinite for every a ∈ A.

**Fact 0 (Nathanson; proved here).** Every n ≥ 3 has a representation. Proof: the nonzero colour parts of n are k ≤ 3 elements of A with sum n. Any element of A other than 1 is a sum of two elements of A (split its digits into two nonempty sets, or write 2^b = 2^(b−1) + 2^(b−1)). Splitting raises the count by one and is possible until all elements equal 1, so for n ≥ 3 the count reaches 3. ∎

**Digits and carries.** For a representation let m_c be the number of summands of colour c and d_b the number of summands having digit 1 at position b. Define c₀ = 0 and c_(b+1) = ⌊(d_b + c_b)/2⌋. Then for every b:

- (F1) the digit n_b of n satisfies n_b ≡ d_b + c_b (mod 2);
- (F2) d_b ≤ m_χ(b); in particular d_b = 0 if the colour of b does not occur in the type;
- (F3) if the type has two different colours then all d_b ≤ 2 and all c_b ≤ 1; if it has one colour then d_b ≤ 3 and c_b ≤ 2 (induction on b);
- (F4) a representation whose type has three different colours has all d_b ≤ 1, hence no carries, hence its summands are the colour parts of n. So there is at most one such representation; it exists iff all three colour parts are nonzero. Call it *canonical*.

**Lemma T (two-colour types).** Consider a representation whose type has exactly two colours; let e be the missing colour.

- (T1) If b ∈ W_e and n_b = 1 then b ≥ 1 and c_b = 1.
- (T2) If c_(b+1) = 1 then d_b + c_b ≥ 2, so d_b ≥ 1 and χ(b) ≠ e. If moreover n_b = 1 then d_b = 2 and c_b = 1. If instead the colour of b occurs only once in the type then d_b = 1, c_b = 1 and n_b = 0.
- (T3) Let b ∈ W_e with n_b = 1, and suppose n_q = 1 for every q in the maximal run of consecutive positions of colour ≠ e immediately below b. Then no such representation exists.

Proof. (T1): d_b = 0, so n_b = c_b by (F1) and (F3); c₀ = 0 gives b ≥ 1. (T2): the definition of c_(b+1) with c_b ≤ 1, d_b ≤ 2; if n_b = 1 the sum d_b + c_b is odd and ≥ 2, so it is 3; if d_b ≤ 1 the sum is 2. (T3): c_b = 1 by (T1). Going down the run, (T2) gives c_q = 1 for each q in it. Let q* be the lowest position reached (q* = b if the run is empty). From c_(q*) = 1 we get q* ≥ 1 and, by (T2), χ(q* − 1) ≠ e, so q* − 1 belongs to the run, a contradiction. ∎

**Lemma O (one-colour types).** Consider a representation of type {c, c, c}.

- (O1) If b ∉ W_c and n_b = 1 then c_b = 1 and b ≥ 1.
- (O2) If b ≥ 1, b ∉ W_c, b − 1 ∉ W_c and n_b = 1, then c_(b−1) = 2 and n_(b−1) = 0.
- (O3) If W_c contains no two consecutive integers, then all carries are ≤ 1, and every b ∉ W_c with n_b = 1 satisfies b ≥ 1 and b − 1 ∈ W_c.

Proof. (O1): d_b = 0, so c_b is odd and ≤ 2. (O2): by (O1) 1 = c_b = ⌊c_(b−1)/2⌋, so c_(b−1) = 2, and n_(b−1) ≡ 0 + 2. (O3): suppose some carry equals 2 and let m be least with c_m = 2. Then m ≥ 1 and d_(m−1) + c_(m−1) ≥ 4, so m − 1 ∈ W_c and c_(m−1) ≥ 1. Hence m − 1 ≥ 1, and m − 2 ∉ W_c, so c_(m−1) = ⌊c_(m−2)/2⌋ ≥ 1 forces c_(m−2) = 2, against the choice of m. For the second statement, c_b = 1 by (O1), so d_(b−1) + c_(b−1) ≥ 2; if b − 1 ∉ W_c this sum is c_(b−1) ≤ 1. ∎

**Lemma R (shape of the relation; proved here).** (i) For a given Y there is at most one X with Y ◁ X. (ii) Y ◁ X and X ◁ Y never both hold. (iii) Hence the set of relations is empty, a single relation, a *fork* (Y ◁ X and Z ◁ X) or a *chain* (Y ◁ X and Z ◁ Y).

Proof. (i) Y − 1 would lie in two disjoint classes while Y ≠ ∅. (ii) Then 0 ∉ X ∪ Y and the least element m of X ∪ Y would have m − 1 ∈ X ∪ Y. (iii) By (i) each class is the left side of at most one relation; three relations would put 0 in no class; for two relations the right sides are the third class twice (fork) or form a chain, a 2-cycle being excluded by (ii). ∎

### 3.2 Non-minimal direction

**Theorem N (proved here).** Let Y ◁ X with witness p, put q = p + 1 and a = 2^q. Then every n > 2^(q+2) has a representation not containing a.

Write x, y for the colours of X, Y and z for the third colour. By the definition of a witness, either (N1) q ∈ W_x, or (N3) q ∈ W_z and p ≥ 1. In both cases q ∉ W_y. Let c₀ = χ(q) ∈ {x, z}. Note 2^p ∈ A_x and a = 2^p + 2^p.

Let n > 2^(q+2), and let ℓ be the number of binary digits 1 of n. A *split* of n is a partition of supp(n) into three nonempty sets, each inside one colour class; it gives a representation, and that representation avoids a unless {q} is one of the three sets.

**(A) q ∉ supp(n).** If ℓ ≥ 3, any split works (refine the at most three colour parts). If ℓ = 2, n = 2^r + 2^s with r > s; then r ≥ q + 2 and n = 2^(r−1) + 2^(r−1) + 2^s, where r − 1 > q and s ≠ q. If ℓ = 1, n = 2^r with r ≥ q + 3 and n = 2^(r−1) + 2^(r−2) + 2^(r−2).

**(B) q ∈ supp(n) and the colour part n_c₀ has at least two digits.**

- ℓ ≥ 4: there is a split in which the set containing q has two elements. (If all three colour parts are nonzero, take them. If two are nonzero, split the other part if it has two digits, and otherwise split n_c₀, which then has at least three digits, into {q, one more} and the rest. If only n_c₀ is nonzero it has at least four digits.)
- ℓ = 2: n = 2^q + 2^s with s ≠ q, and n = 2^p + 2^p + 2^s.
- ℓ = 3: n = 2^q + 2^s + 2^r with s ∈ W_c₀, s ≠ q, and r ∉ {q, s}. Since n > 2^(q+2), t = max(r, s) ≥ q + 2 (three digits at positions ≤ q + 1 sum to less than 2^(q+2)). Let o be the other one of r, s.
  - If χ(o) = c₀: n = (2^q + 2^o) + 2^(t−1) + 2^(t−1), and t − 1 > q.
  - Otherwise o = r, t = s and χ(r) ≠ c₀. If r ≥ 1 and r − 1 ≠ q: n = (2^q + 2^s) + 2^(r−1) + 2^(r−1). So let r ∈ {0, q + 1}.
    - Case (N1), c₀ = x: n = (2^s + 2^p) + 2^p + 2^r; here s ∈ W_x, s ≠ p, and r ≠ q.
    - Case (N3), c₀ = z: χ(r) = y is impossible, because 0 ∉ W_y and r = q + 1 ∈ W_y would give q ∈ W_x. So χ(r) = x, and r ≠ p because p ≥ 1 and p ≠ p + 2. Then n = (2^r + 2^p) + 2^p + 2^s with s ≠ q.

**(C) n_c₀ = a.** Then n = a + n′ where n′ > 0 is the sum of the other two colour parts.

- Exactly one of them, n_c, is nonzero: n = 2^p + 2^p + n_c.
- Both are nonzero. One of them is n_y. Since Y ◁ X, m = n_y/2 lies in A_x, and p ∉ supp(m) because q ∉ W_y. So 2^p + m ∈ A_x, it has at least two digits, and a + n_y = (2^p + m) + (2^p + m). The third summand is the remaining colour part (n_z in case (N1), n_x in case (N3)); it is not a (in case (N3) it has colour x ≠ χ(q)).

(A), (B), (C) cover all n, and in each case the three summands are in A ∖ {a}. ∎

The only place where p ≥ 1 is used is the last line of (B); for p = 0 with 1 ∈ W_z the numbers n = 3 + 2^s, s ∈ W_z, really are exceptions (Propositions D2 and D4 below). The relation Y ◁ X is used only in (C).

### 3.3 Minimal direction, no relation involved

**Proposition C (proved here).** Let {i, j, k} be the three colours and a ∈ A_i. Suppose none of j ◁ i, k ◁ i, k ◁ j, j ◁ k holds. Then infinitely many n have exactly one representation, and it contains a.

Proof. Let b₀ = min supp(a). The four failed relations give positions

- b₁ ∈ W_j with b₁ = 0 or b₁ − 1 ∉ W_i;  b₂ ∈ W_k with b₂ = 0 or b₂ − 1 ∉ W_i;
- b₃ ∈ W_k with b₃ = 0 or b₃ − 1 ∉ W_j;  b₄ ∈ W_j with b₄ = 0 or b₄ − 1 ∉ W_k.

Let R consist of: b₁, b₂, b₃, b₄; the maximal run of positions of colour ≠ i immediately below b₀; b₁ − 1 and b₂ − 1 (when ≥ 0); the k-positions in the maximal run of non-j positions immediately below b₁; the j-positions in the maximal run of non-k positions immediately below b₂; for b₃ ≥ 1: b₃ − 1 if it has colour k, and if it has colour i the maximal run of j-positions immediately below b₃ − 1; the same for b₄ with j and k exchanged. No position of R has colour i.

Let u ∈ A_j and v ∈ A_k be any elements with supp(u) ⊇ R ∩ W_j and supp(v) ⊇ R ∩ W_k (both are nonempty), and n = a + u + v. Then {a, u, v} is the canonical representation of n. We show that the other nine types are impossible; since u, v can be chosen in infinitely many ways this proves the proposition. Recall n_b = 1 for all b ∈ R and all b ∈ supp(a).

1. {j, j, k}, {j, k, k} (missing i): (T3) at b₀.
2. {i, i, k}, {i, k, k} (missing j): by (T1) at b₁, b₁ ≥ 1 and c_(b₁) = 1; by (T2), χ(b₁ − 1) ≠ j, so b₁ − 1 ∈ W_k, and as n_(b₁−1) = 1, d_(b₁−1) = 2 and c_(b₁−1) = 1. So the type is {i, k, k} and colour i occurs once. Go down the maximal run of non-j positions below b₁: if c_(q+1) = 1 and q is in the run, (T2) gives c_q = 1 (for q ∈ W_k because n_q = 1; for q ∈ W_i because i occurs once). At the lowest position q* of the run, c_(q*) = 1 gives q* ≥ 1 and χ(q* − 1) ≠ j, against maximality.
3. {i, i, j}, {i, j, j} (missing k): the same with b₂.
4. {i, i, i}: (O2) at b₁ (b₁ = 0 is excluded by (O1)): n_(b₁−1) = 0, but b₁ − 1 ∈ R.
5. {j, j, j}: by (O1) at b₃, b₃ ≥ 1; by (O2), c_(b₃−1) = 2 and n_(b₃−1) = 0. So b₃ − 1 ∉ R, hence b₃ − 1 ∈ W_i. From c_(b₃−1) = 2: b₃ − 1 ≥ 1 and d_(b₃−2) + c_(b₃−2) ≥ 4, so b₃ − 2 ∈ W_j. Go down the maximal run of j-positions below b₃ − 1: at each q in it, d_q + c_q ≥ 4 and n_q = 1 give d_q + c_q = 5, so c_q = 2, so q ≥ 1 and d_(q−1) + c_(q−1) ≥ 4, so q − 1 ∈ W_j. The run never ends, a contradiction.
6. {k, k, k}: the same with b₄. ∎

### 3.4 Minimal direction, one relation

Throughout this subsection y ◁ x and the pair has no witness; z is the third colour.

**Lemma W (proved here).** (S1) every p ≥ 1 in W_x has p + 1 ∈ W_y; (S2) 0 and 1 are not both in W_x; (S3) neither W_x nor W_y contains two consecutive integers; (S4) if a ∈ A_x has no digit p with p + 1 ∈ W_y, then a = 1, 0 ∈ W_x and 1 ∈ W_z.

Proof. (S1), (S2): otherwise p, respectively 0, is a witness. (S3): for W_x by (S1), (S2); for W_y because b + 1 ∈ W_y forces b ∈ W_x. (S4): by (S1) the only possible digit is 0, and 1 ∉ W_y by assumption, 1 ∉ W_x by (S2). ∎

**Proposition D1 (proved here).** Assume also that z ◁ x and z ◁ y fail. Let a ∈ A_x have a digit p with p + 1 ∈ W_y. Then infinitely many n have exactly one representation, and it contains a.

Proof. Let b₀ = min supp(a). Choose b_e ∈ W_z with b_e = 0 or b_e − 1 ∉ W_x, and b_p ∈ W_z with b_p = 0 or b_p − 1 ∉ W_y. Let R consist of p + 1, b_e, b_p; the maximal run of non-x positions immediately below b₀; p − 1 if p ≥ 1 and p − 1 ∈ W_z; b_e − 1 if b_e ≥ 1; the y-positions in the maximal run of non-z positions immediately below b_e. No position of R has colour x. Take u ∈ A_y, v ∈ A_z with supports containing R ∩ W_y, R ∩ W_z and n = a + u + v.

1. {y, y, z}, {y, z, z}: (T3) at b₀.
2. {x, x, z}, {x, z, z} (missing y): (T1) at p + 1 gives c_(p+1) = 1; (T2) at p (n_p = 1) gives d_p = 2, c_p = 1. So z occurs once, p ≥ 1, and (T2) at p − 1 gives χ(p − 1) ≠ y; also p − 1 ∉ W_x by (S3). So p − 1 ∈ W_z, and (T2) gives n_(p−1) = 0, but p − 1 ∈ R.
3. {x, x, y}, {x, y, y} (missing z): (T1) at b_e gives b_e ≥ 1, c_(b_e) = 1; by (T2) χ(b_e − 1) ≠ z, so b_e − 1 ∈ W_y; as n_(b_e−1) = 1, d = 2 there and c_(b_e−1) = 1, so x occurs once. Go down the maximal run of non-z positions below b_e: (T2) gives c_q = 1 at each q (for q ∈ W_y because n_q = 1, for q ∈ W_x because x occurs once). At the lowest position q*, c_(q*) = 1 gives q* ≥ 1 and χ(q* − 1) ≠ z, against maximality.
4. {x, x, x}: (O1), (O2) at b_e: n_(b_e−1) = 0, but b_e − 1 ∈ R.
5. {y, y, y}: W_y has no two consecutive integers (S3), and b_p ∉ W_y has b_p = 0 or b_p − 1 ∉ W_y, against (O3).
6. {z, z, z}: (O2) at p + 1 (both p + 1 and p are outside W_z): n_p = 0, but p ∈ supp(a). ∎

**Proposition D2 (proved here).** Let 0 ∈ W_x and 1 ∈ W_z. Then for every r ≥ 2 in W_z every representation of n = 3 + 2^r contains 1. (n = 1 + 2 + 2^r is one.)

Proof. Take a representation without the summand 1. n is odd, so d₀ ∈ {1, 3}. An odd summand lies in A_x, is not 1, and by (S2), (S1) its other digits s satisfy s ≥ 2, s + 1 ∈ W_y.

d₀ = 3: all three summands are 1 + f_i with f_i ≠ 0 of colour x, and f₁ + f₂ + f₃ = 2^r. Let s be the lowest digit position occurring in the f_i; s ≠ r because χ(r) = z. The digit s of the sum is 0, so exactly two f_i have it and a carry enters s + 1 ∈ W_y, where no f_i has a digit; the sum has digit 1 at s + 1, so s + 1 = r, impossible as χ(r) = z.

d₀ = 1: the summands are e₁ = 1 + f (f ≠ 0, colour x), and since c₁ = 0 and n₁ = 1 with 1 ∈ W_z, exactly one summand e₂ = 2 + g has digit 1 (g ≥ 0 of colour z), and e₃ has neither digit 0 nor 1. So f + g + e₃ = 2^r with f, e₃ ≠ 0 and all digits at positions ≥ 2. Let s be the lowest digit position occurring in f, g, e₃. If s ≥ r the sum is at least 2·2^r. So s < r, the sum has digit 0 at s, and exactly two of f, g, e₃ have digit s; they have the same colour χ(s).

- χ(s) = x: they are f and e₃; a carry enters s + 1 ∈ W_y, where none of the three has a digit, so s + 1 = r, impossible.
- χ(s) = y: impossible, only e₃ can have colour y.
- χ(s) = z: they are g and e₃. The lowest digit s′ of f has s′ > s, s′ ≠ r, and only f has a digit there (the others have colour z), so the sum's digit 0 at s′ needs a carry into s′ and produces a carry into s′ + 1 ∈ W_y, where nobody has a digit: s′ + 1 = r, impossible. ∎

**Proposition D3 (proved here).** Assume also that x ◁ z fails. Let a ∈ A_z, and exclude the case a = 2 with 0 ∈ W_x. Then infinitely many n have exactly one representation, and it contains a.

Proof. Let b₀ = min supp(a), b_y = min W_y (so b_y − 1 ∈ W_x) and μ = min W_x. Because x ◁ z fails there is b_e ∈ W_x with b_e = 0 or b_e − 1 ∉ W_z; in the second case b_e − 1 ∈ W_y by (S3). Let R consist of: the maximal run of non-z positions immediately below b₀; b_y, b_y − 1, b_e, μ; 0 if 0 ∈ W_x; b_e − 1 if b_e ≥ 1. No position of R has colour z. Take u ∈ A_x, v ∈ A_y with supports containing R ∩ W_x, R ∩ W_y and n = a + u + v.

1. {x, x, y}, {x, y, y}: (T3) at b₀.
2. {x, x, z}, {x, z, z} (missing y): (T1) at b_y and (T2) at b_y − 1 (digit 1) give d = 2 and c_(b_y−1) = 1; so z occurs once. Every position q < b_y − 1 has colour z, except that 0 may have colour x (no y below b_y; an x at q ≥ 1 would be followed by a y by (S1)). Going down from b_y − 1, (T2) gives c_q = 1 for every q ≥ 0 (for q ∈ W_z because z occurs once; for q = 0 ∈ W_x because n₀ = 1). So c₀ = 1, a contradiction.
3. {y, y, z}, {y, z, z} (missing x): (T1) at b_e gives b_e ≥ 1 and c_(b_e) = 1; (T2) at b_e − 1 ∈ W_y (digit 1) gives c_(b_e−1) = 1; (T2) once more gives χ(b_e − 2) ≠ x, but b_e − 2 ∈ W_x since y ◁ x.
4. {x, x, x}: by (S3) and (O3), every digit b of a has b ≥ 1 and b − 1 ∈ W_x; by (S1) b − 1 = 0. So a = 2 and 0 ∈ W_x, the excluded case.
5. {y, y, y}: by (S3) and (O3) the digit μ of n needs μ ≥ 1 and μ − 1 ∈ W_y, contradicting μ < b_y = min W_y.
6. {z, z, z}: (O2) at b_y: n_(b_y−1) = 0, but b_y − 1 ∈ R. ∎

**Proposition D4 (proved here).** Let 0 ∈ W_x and 1 ∈ W_z. Then for every r ≥ 2 with r ∈ W_z and r − 1 ∉ W_z, every representation of n = 3 + 2^r contains 2. There are infinitely many such r, because W_z and its complement are infinite.

Proof. As in D2, d₀ ∈ {1, 3}. If d₀ = 3 the summands are 1 + f_i with f_i ≥ 0 of colour x and f₁ + f₂ + f₃ = 2^r; not all f_i are 0, and the argument of D2 (lowest digit s, carry into s + 1 ∈ W_y) gives a contradiction. If d₀ = 1 write the summands as 1 + f, 2 + g, e₃ as in D2 (now f ≥ 0, g ≥ 0, e₃ ≠ 0) with f + g + e₃ = 2^r. Suppose g ≠ 0. The lowest digit position s of f, g, e₃ is < r (otherwise the sum is ≥ 2·2^r) and exactly two of them have digit s. If χ(s) = x they are f and e₃ and s + 1 = r as before, impossible; χ(s) = y is impossible; if χ(s) = z they are g and e₃, and f = 0 by the argument of D2. Then g + e₃ = 2^r with g, e₃ < 2^r of colour z: the digit r of the sum comes from a carry out of position r − 1, where neither has a digit because r − 1 ∉ W_z; a carry into r − 1 alone cannot produce one. Contradiction. So g = 0 and the summand 2 occurs. ∎

### 3.5 Minimal direction, the chain

**Proposition E (proved here; the statement is Nathanson's 1988 theorem for h = 3).** Let W_c = {b : b ≡ c (mod 3)}, a ∈ A, b₀ = min supp(a), R = {b₀ − 2, b₀ − 1, b₀ + 1, b₀ + 2} ∩ ℕ. Let u, v be elements of A of the two colours other than χ(b₀) whose supports together contain R, and n = a + u + v. Then n has exactly one representation.

Proof. R contains positions of both other colours, so the canonical representation exists. One-colour types: no class has two consecutive integers, so by (O3) all digits of n would lie in W_c ∪ (W_c + 1), two residues mod 3, while n has digits in all three. Two-colour types missing e: apply (T3) at b = b₀, b₀ + 1 or b₀ + 2, whichever has colour e; the run of non-e positions below b is {b − 1, b − 2} ∩ ℕ, and all of these are in R ∪ {b₀}. ∎

### 3.6 Proof of the Theorem

If some pair has a witness, Theorem N shows A ∖ {2^(p+1)} is still an asymptotic basis of order 3, with the stated bound.

Suppose no pair has a witness, and let a ∈ A. By Lemma R:

- **No relation.** Proposition C applies to every a.
- **Exactly one relation y ◁ x.** Then x ◁ y, z ◁ y, z ◁ x, x ◁ z, y ◁ z all fail. If a ∈ A_y use Proposition C with i = y. If a ∈ A_x use D1, or by (S4) a = 1 and D2 applies (W_z is infinite). If a ∈ A_z use D3, or a = 2 with 0 ∈ W_x (so 1 ∈ W_z) and D4 applies.
- **Fork y ◁ x, z ◁ x.** Impossible here: 0 ∈ W_x; if 1 ∈ W_x then 0 is a witness; otherwise say 1 ∈ W_y, then 2 ∈ W_x (a y or z at 2 would need an x at 1), and 3 lies in at most one of W_y, W_z, so 2 is a witness for one of the two pairs.
- **Chain y ◁ x, z ◁ y.** Then 0 ∈ W_x. No witness for (x, y) and for (y, z) gives: 1 ∉ W_x; 1 ∉ W_z (it would need a y at 0); so 1 ∈ W_y, 2 ∈ W_z; 3 can be neither y nor z, so 3 ∈ W_x, 4 ∈ W_y, 5 ∈ W_z, and so on. The partition is the residue classes mod 3 and Proposition E applies.

In every case E_a is infinite, so A is minimal. ∎

## 4. Computations

All commands were run from `/Users/aadi/code/conjectures-scratch/round2-edge/nath/` (the scripts are copied in `checks/`) with `uv run --no-project --with numpy python …`. `nath.py` counts ordered representations exactly (integer FFT convolution, rounded) and computes E_a below 2^L from the identity (f − δ_a)^{*3}.

| What | Command | Result |
|---|---|---|
| Calculator validated against Chen–Chen (order 2) | `nath.py 2 16` | agrees on all period ≤ 5 colourings (one apparent mismatch is a range artefact, checked at 2^17) |
| Rule against brute force, prefix ≤ 2, period ≤ 6, a < 512, n < 2^17 | `scan3b.py 2 6 > scan_p2_m6.txt; rule.py scan_p2_m6.txt` | 1,089 colourings: 587 non-minimal, 502 minimal, 0 mismatches |
| Same, removable powers of two only, n < 2^19 | `scanpow.py 2 6 > pow_p2_m6.txt; rule.py pow_p2_m6.txt` | 0 mismatches |
| Rule against brute force, prefix ≤ 4, period ≤ 5 | `scan3b.py 4 5 > scan_p4_m5.txt; rule.py scan_p4_m5.txt` | 2,592 colourings, 7 flagged; all 7 have their smallest witness at p = 8, so the removable element 512 is outside the scan's a < 512; `mism.py` confirms E_512 ⊆ [0, 1025] in each |
| Examples of section 2, items 3–5, all a < 256, n < 2^19 | `examples.py` | x y z z, x y x y z z, x z (x y z)…: no removable element; x z x y: 2, 4, 8, 16 and more are removable; z x z (x y z)…: 2 and 4; z z (x y z)…: 2; x y x y z: 2, 4, 64, 66 and more |
| Constructions of Props C, D1–D4, E and Theorem N's bound, as written above | `verify_final.py 11 150 150`, `verify_final.py 12 200 200` | 350 minimal colourings: 3,589 + 1,748 + 4,722 elements a (C, D1, D3) each with 3 choices of extra digits, exactly 6 ordered representations every time; D2, D4 on 128 colourings; E on 21 elements. 350 non-minimal colourings, 1,198 witnesses: max E_a ≤ 2^(p+3) always, with equality attained |

The scans are evidence for the statement; the proof does not depend on them.

**Lean (Theorem N only).** `lean/NathansonOrder3.lean` (467 lines, Lean 4 with Mathlib), checked with `lake env lean Conj/NathansonOrder3.lean` in `/Users/aadi/code/conjectures-lean`: exit 0, no warnings, output in `lean/NathansonOrder3.check.log`. `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`, no `native_decide`.

- Statement proved (`not_minimal_of_witness`): for any colouring χ : ℕ → Fin 3 (classes need not be infinite), colours x ≠ y with "χ b = y implies b ≥ 1 and χ (b − 1) = x", and p with χ p = x and (χ (p + 1) = x, or p ≥ 1 and χ (p + 1) ≠ y): 2^(p+1) ∈ A χ, and every n > 2^(p+3) is a sum of three elements of A χ other than 2^(p+1).
- `A χ` is defined there as the set of sums of 2^i over a nonempty finite set of positions of one colour, which is A(W₁) ∪ A(W₂) ∪ A(W₃).
- `example_period_four`: the instance "period x z x y, 8 is removable", so the hypotheses are satisfiable.
- The Lean proof follows cases (A), (B), (C) above, with two simplifications: in (B) with three digits it uses n = (2^q + 2^s) + 2^(r−1) + 2^(r−1) whenever r ≥ 1 and r ≠ q + 1, whatever the colour of r; and (C) is one construction (2^p + m) + (2^p + m) + (rest), with m = 0 allowed.
- Not in Lean: Lemmas T, O, R, W, Propositions C, D1–D4, E, and the assembly in 3.6.

## 5. What failed or misled

- Sorting colourings by which classes contain consecutive integers does not decide minimality when fewer than two classes do. The relation Y − 1 ⊆ X and the special role of position 0 only showed up after listing which powers of two are removable (`pow_p2_m6.txt`, `rem2.txt`).
- A first guess "non-minimal iff some Y ◁ X where X has two consecutive integers" is wrong (period x z x y is non-minimal).
- I could not open three papers (section 7).

## 6. Smallest open gap

- Order h ≥ 4. The two-colour and one-colour carry lemmas generalise, but with h summands carries reach h − 1 and the relation Y − 1 ⊆ X is no longer the only obstruction (Chen–Tang 2018 show that runs of length t ≤ log₂ h can fail). No attempt made.
- The minimal direction is not in Lean. It needs a formal carry calculus for sums of three numbers (facts F1–F4), then Lemmas T and O and the six propositions; my estimate is 1,500 to 2,500 lines.
- No second referee has read the proof.

## 7. Prior art checked (all on 2026-12-10 PST) and not checked

- arXiv API, `abs:"minimal asymptotic"`, `ti:"asymptotic bases"`, `abs:"asymptotic bas" AND abs:Nathanson`, sorted by date: all 2025–26 entries read by title and abstract. None claims the order-3 characterization. Chen–Yan arXiv:2610.15416 (read: introduction) settles the different notion "strongly minimal" for every h.
- zbMATH `ti:"minimal asymptotic bas*" py:2018-2026`; web searches for "minimal asymptotic basis of order three" with "necessary and sufficient"; `gh search` on lefttosolve2/open-math-agents and google-deepmind/formal-conjectures. Nothing.
- **Unread:** Ling and Tang, "Some remarks on minimal asymptotic bases of order three", Bull. Aust. Math. Soc. 102 (2020) (paywalled; Tang's 2026 preprint still calls the characterization open); Fang, "On minimal asymptotic bases", J. Number Theory 287 (2026) (Tang cites it under the g-adic problem); Chen 2025 (cited by Chen–Yan as their Theorem C, strongly minimal). If one of them contains this theorem, this note is a rediscovery.

## 8. My probability that each claim is correct

- Theorem N (non-minimal direction, with the bound 2^(p+3)): checked in Lean, so the remaining risk is only that the Lean statement misstates the problem; I compared the definitions line by line (section 4) and put that risk under 1%.
- Propositions C, D1–D4, E as stated: 93%. Each is a nine-type case check; every construction was machine-checked on thousands of elements, which guards the statements but not each written step. After writing, I re-read every step of 3.1 and 3.3–3.6 once more as a referee (same model, so not independent) and re-derived each; no gap found.
- The Theorem as a whole (the two directions are exhaustive, Lemma R, the assembly): 90%.
- That it is new: 75%, limited by the three unread papers.

## 9. Prior art found after the proof was written (added 2026-12-10, orchestrator)

Correction to sections 1 and 7: two published partial cases were missed. Details and quotes are in `PRIOR-ART.md`.

- **Bai and Sun**, "On a problem of Nathanson related to minimal asymptotic bases", Bull. Korean Math. Soc. 62 (2025) 1547–1561, doi 10.4134/BKMS.b240209 (abstract read by the orchestrator at the journal page). If W₀ and W₁ contain consecutive integers and W₂ does not, A is minimal iff W₂ − 1 ⊄ W₀ and W₂ − 1 ⊄ W₁. This is the Theorem of section 2 restricted to that case, so in that case the result here is **not new**. It is also an independent check: the two statements agree.
- **Ling and Tang**, Bull. Aust. Math. Soc. 102 (2020) 21–30 (read by the prior-art agent): minimal families mod 6 and a non-minimality theorem when one class has consecutive integers and another is contained in it shifted by one. With Bai–Sun this already gives Consequence 2 and the third example of Consequence 5.
- Chen and Chen (2011): minimal whenever all three classes contain consecutive integers.

What was **not found** in the literature read: the case where no class contains consecutive integers, the rest of the case where exactly one does, and so the full characterization, Consequence 3 (period x y z z), Consequence 4 (period x z x y) and the first two examples of Consequence 5.

Still **unread**: Fang, J. Number Theory 287 (2026) 16–30 (paywalled; no open copy found). The claim of novelty for the full theorem stands or falls with that paper.

## 10. Full Lean proof (added 2026-12-10, orchestrator)

A second agent (Claude Opus 5.5) formalised the minimal direction and the final equivalence. Files in `lean/`: `NathansonOrder3.lean` (definitions and the non-minimal direction, unchanged), `NathansonOrder3Carry.lean`, `NathansonOrder3Master.lean`, `NathansonOrder3Sparse.lean`, `NathansonOrder3Main.lean`; log in `lean/LEAN-NOTES.md`.

```lean
theorem nathanson_order_three (χ : ℕ → Fin 3) (hinf : ∀ c, {b | χ b = c}.Infinite) :
    (∃ a ∈ A χ, IsAsymptoticBasis3 (A χ \ {a})) ↔
      ∃ x y, x ≠ y ∧ (∀ b, χ b = y → 1 ≤ b ∧ χ (b - 1) = x) ∧
        ∃ p, χ p = x ∧ (χ (p + 1) = x ∨ (1 ≤ p ∧ χ (p + 1) ≠ y))
theorem basis_A (χ : ℕ → Fin 3) : IsAsymptoticBasis3 (A χ)
```

Checked by the orchestrator: the five files in `lean/` are byte-identical to the ones compiled; `lake env lean Conj/NathansonOrder3Main.lean` exits 0 and prints `[propext, Classical.choice, Quot.sound]` for `basis_A`, `minimal_of_noWit` and `nathanson_order_three`; no `sorry`, `admit`, `native_decide`, `axiom`, `set_option` or custom syntax in any file; the definitions `val`, `A`, `IsAsymptoticBasis3` read against section 1. The Lean route differs from the paper's in places (one test number for Propositions C, D1, D3, E; see LEAN-NOTES.md); the statement is the same.

What Lean does not settle: whether the result is new (section 9). On that, one more data point read by the orchestrator in the TeX of Tang, arXiv:2610.23152 (16 Oct 2026): it cites Fang 2026 only under the g-adic analogue ("For related results, see ...") and says of the binary problem "A general characterization is still open." Fang's paper itself is still unread.
