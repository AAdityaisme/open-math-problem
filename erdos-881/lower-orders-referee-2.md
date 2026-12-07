# Referee report 2: lower-orders-proof.tex (Erdős #881, every k ≥ 6)

Updated: 2026-12-07. Independent second referee. I judged the .tex alone, and read the order-17 paper (max-otc/crx-erdos-881, `paper/erdos-881-paper.tex`) only to compare. I opened no other notes in the folder.

## Verdict

**I found no FATAL or MAJOR error.** I checked every lemma, case and subcase line by line, plus every numbered inequality for all w ≥ 5 (by hand, and numerically with exact integers). The theorem follows from the document once the minor slips below are fixed. None of the fixes changes the range k ≥ 6.

- Confidence the theorem as stated is true: **0.85**.
- Confidence this document proves it (after the minor fixes listed below, none of which needs a new idea): **0.78**.

The gap between those two numbers and 1 is my own error rate on a long construction checked once. No specific doubt remains.

## Findings

Severity scale: FATAL / MAJOR / MINOR / NOTE. Line numbers refer to `lower-orders-proof.tex`.

| # | Location | Severity | Short |
|---|---|---|---|
| 1 | l.751, proof of Prop. one stage, (S1); also l.125, l.131 (overview) | MINOR | Claims Q(X₁∪X₂∪P) lies below n_b. That is false for X₂. The conclusion (S1) still holds. |
| 2 | l.739, Lemma coverage, case g ≡ b | MINOR | Applies (F2) with c = b and justifies it by "4b < 3v". (F2) needs 4c ≤ v, which holds anyway. |
| 3 | l.197, Lemma shift-codes proof | MINOR | Sign slip: the pairs as written give val(p) − val(p′) = c − c′, not c′ − c. Fix by swapping p and p′. |
| 4 | l.665, Type 2 groups | NOTE | "each pair c₁, c₂" must include c₁ = c₂ (multisets), because H allows c₁ = c₂. The bound \|K\| ≤ \|O_ext\| + \|O_ext\|² already covers it. |
| 5 | throughout | NOTE | Symbol clashes: (F1)–(F3) filter vs (F1)–(F4) coverage facts; r₁, r₂ (class list vs residues of h₁*, h₂*); c (residue-count bound vs elements); d (P₂ difference vector vs stage d); β (exponent vs coefficient vector); B₂ (property vs event). |
| 6 | §7 item 1, Remark k5 (l.832, l.839) | NOTE | The heuristics are loose. "K⁴ is of the same order as hi(i) when w = 4" is not literally true for β = 8. The real obstruction is the exponent chain γ ≥ 4θ+1, θ ≥ β+1, wβ ≥ γ+2. "(or 4θ+2 when σ ≤ ν)" is unclear. The proof does not depend on any of this. |
| 7 | l.103 | NOTE | Says B₅ restricts the method to w ≥ 11 (k ≥ 12). The order-17 paper itself only says "expected to extend to every k ≥ 13". This is a claim about prior work, not part of the proof. Soften or source it. |

### 1. (S1) justification is false for X₂ (MINOR)

- **Claim (l.751):** "elements of Heads ∪ Q(X₁∪X₂∪P) ∪ Tr are at most max Tr < v⁺ (since Heads and Q(X₁∪X₂∪P) lie below n_b < min Tr)".
- **Why it fails:** X₂ comes from Prop. one level at level m+1. So z ∈ X₂ only satisfies z ≤ hi(m+1) = ΛL, while n_b/Q = DL + b/Q. Since Λ ≫ D, many elements of QX₂ exceed n_b, and some may exceed max Tr. The overview makes the same slip: l.125 says X₂ gives multiples "below n_b", and l.131 leaves the large elements of QX₂ out of regime 3.
- **Repair:** Qz ≤ Q·hi(m+1) ≤ Q·hi(i₂) = v⁺ for every z ∈ X₁∪X₂∪X₃. So (S1) holds as stated.
- **Places that look like they depend on this, and why they do not:**
  - (e) only needs every element of O⁺ that is ≤ n_b to lie in S₃. QX₂ ⊂ S₃, so that holds.
  - Claim 1 in the assembly uses only (c), and (c) is proved correctly for Qz.
- **Range of k:** unchanged.

### 2. Coverage, case g ≡ b (MINOR)

- **Claim (l.739):** "Apply (F2) with c = b (since 4b < 3v)".
- **Why it is unjustified as written:** (F2) is stated for 4c ≤ v.
- **Repair:** from (S7), 4Q·lo(i_a) ≤ 3v and lo(i_a) ≥ 2, so 4b < 4Q ≤ 3v/lo(i_a) ≤ v. One line fixes it.

### 3. Sign in Lemma shift-codes (MINOR)

- **Claim (l.197):** with p = (a₁,a₂) and p′ = (a₃,a₄), "val(p) − val(p′) = c′ − c".
- **Why it is wrong:** from c₁+c₂+c′ = c₃+c₄+c we get val(p) − val(p′) = c − c′.
- **Repair:** the hypothesis quantifies over all ordered (p, p′), so swap the roles of p and p′. The case analysis that follows is symmetric and stays correct.

## What I verified (line by line)

**Tools (§3).** These all hold as stated, with no hidden extra hypotheses:
- Lemma padding.
- Lemma B₂ toolkit (a), (b), (c).
- Lemma lacunarity cancellation (maximal-differing-head argument). B lies below h₁ because h₁ > r·max B.
- Lemma shift-codes, all three cases u ∈ {0, 1, 2}, including s₁ = 0 and s₂ = 0 (sign slip in finding 3 aside).
- Lemma translators (iii) and (iv), cases m = 1, 2, 3, using that c′ is the maximum of B_{≤c′}.
- Lemma allowed-density, both the real-endpoint and integer versions.

**Prop. one phase.**
- Ranges: u − y_z(ρ) ∈ (4wE, hi(i)], and M_Q·z > lo(i) because D_E = 2M_Q.
- The counting facts (C1)–(C5).
- B₁: both sub-events, the counts (|Old|+wK+1)⁴ and (|Old|+wK)⁴·σ, and the coefficient Q·d_l ≠ 0.
- B₂ and B₃: Markov with M = N/4 and M = N²/16 against (N2) and (N3).
- The candidate lower bound: e² ≤ cong, and Σ(m_x − 1) ≤ coll.
- P_m: conditioning on the small labels, then (C4).
- P_h and P_t: all three minor cases. The constant-β case forces t = 1, then u = h ∈ H. For P_t that case is impossible because ∅ fills at least one slot of c′.
- B₄: Markov with M = ⌊|U|/ν⌋ + 1.
- (i)–(vi), including that a code c′ with ∅ appears exactly when the violation is against T.

**Prop. one level.**
- γ+1 phases suffice: |U₀| ≤ hi(i) < ν^{γ+1} because i ≥ i₀ > γ.
- The size hypotheses at every step: |G_j| ≤ 2A₁K, and |Old_j| ≤ ν⁹ via 2A₁ ≤ ν.

**Prop. run of levels.**
- The bounds on |G_j| and 2|Old_j| at each level.
- The coverage chaining via hi(j−1) = lo(j).
- That the shifted-relation property Bsh(·, P) and FF(∅, T, ·) are carried through every level.

**Prop. planting.**
- Ranges for g = w−1 and g = w−2: P_z ⊂ (L, DL), in fact ⊂ (3L/2, DL).
- P₁: one free label suffices, since g − 1 ≥ 2.
- P₂: a nonzero difference d that is constant on a group would force Σc or Σc′ ≥ g ≥ 3 > 2. The substitution coefficient is Q·(d(η,j) − d(η,g)).
- P₃: n₁ ≥ 2 by the residue argument, so n₂ ≤ w−1 and n₃ ≤ w. If M is constant on every group, then 2(w−2) > w leaves exactly one full group, and (R4) applies to it with exactly w+2−g₀ summands. So **(R4) is exactly what P₃ needs.**
- The code count matches (N8).

**The stage (§5).**
- **Order of choices is not circular.** m₀ depends only on |O|. Then X₁^{≤m₀}, then the heads, then F (whose size bound uses only |O_ext| < 2|O|). Then m, then n_b, then H and T_stage. The second run needs F but not H or T_stage; FF(H, T_stage, X₁) holds by size, since X₁ ≤ L < (D−1)L < min(H ∪ T_stage).
- **Heads.** Head properties 1–5 hold. The shifted-relation property Bsh(O_ext, P) holds via lacunarity with r = 3, then B₂ or Bsh(O, P). |O| ≥ 2Q − 1 gives |O_ext| < (3/2)|O|. The choice of h₁*, h₂* is valid.
- **Filter F.** |F| ≤ 2|O_ext|⁴ + 2|O_ext|³ ≤ |O_ext|⁵, and FF(∅, F, X₁^{≤m₀}) holds by size.
- **Residue trap.** Holds as stated.
- **Group values.** κ is an integer in all three types, and |κ − DL| ≤ 4h_max/Q ≤ L/2.
- **Lemma R4, every case:**
  - Case I, Types 1, 1′ and 2: whether c is a head or not, c = h(c), c equal to h_i*, f_j = 0, c = 0, c₁ = c₂, and both c's heads (4 heads on the right against at most 3 on the left).
  - Case II: IIa, IIb, IIc are exhaustive given at least two f_j in O_ext′. The three head-comparison outcomes are exhaustive. In outcome 3, each type's expression matches an F-clause: F1 for Type 1, F2's first form for Type 1′ IIa, F2's second form for Type 1′ IIb/IIc, F3 for Type 2. The lower bound y > 2w·hi(m₀) comes from h_{r₁} > 6wQ·hi(m₀).
  - Inequality (qz2v) holds.
  - I found no configuration of f's, heads, zeros, repeated terms or multiples of Q that escapes these cases.
- **Planting application.** All hypotheses hold: 64|K| ≤ lo(i_a) < Q⁺ (via St2 and (S7)), the condition from (eq:m), and |X_s| ≤ A₂K.
- **Translators and X₃.** Hypotheses hold, and Qz > (D+1)QL > n_b.
- **Lemma coverage.** (F1) has no gaps between the three runs, using hi(m₀) = lo(m₀+1), hi(m) = L and hi(m+1) = lo(m+2). (F2)–(F4) give exactly k terms. In the case g ≢ b, the shifted relation forces c ∈ {c₁, c₂}, and then (F4) applies. Every integer in (v, v⁺] is covered.
- **Next state.** (S1)–(S9) hold (finding 1 aside), and so do (a)–(e).

**Assembly.**
- The initial state satisfies (S1)–(S9), with Q = 1 a legal case of §3–4.
- The Cantor-pairing schedule eventually serves every nonzero element.
- Claim 1 holds via (c) and (d).
- (iii) and (iv) hold.
- Corollary: holds in both conventions.

## Numerical verification

The script is `lower-orders-check-ineq.py`. It is plain `python3`, uses only exact integers and Fractions, and plugs in the worst-case parameter values each hypothesis allows.

What it checks:
- **(N1)–(N8), (St1)(i)–(vi) and (St2)** at w ∈ {5, 6, 7, 16} and i ∈ {i₀, i₀+1, i₀+5, 2i₀}. (N8) is tested in three forms: the bound form, o at its maximum with κ = 0, and κ at its maximum with o = 0.
- **Every constant-factor claim** (D_E range, step (b), the N1/N5/N7/N8 constants against C₁, the planting range fractions, 2(w−2) > w, i₀ > γ) for every w from 5 to 300.
- **The ν-exponent ordering of each inequality** for every w from 5 to 10000.
- **(St3)**, with the level j actually constructed, for several (Q, q) at w = 5 and 6.
- **Toy brute force:**
  - Lemma translators (B₂ and the shifted relation).
  - The heads' lacunarity preserving B₂ and Bsh(O_ext, P).
  - Lemma R4 Case I with no X: zero representations exist for Types 1, 1′ and 2.

Output:
```
w=5: i0=135, sampled i in {i0, i0+1, i0+5, 2*i0} done
w=6: i0=176, sampled i in {i0, i0+1, i0+5, 2*i0} done
w=7: i0=223, sampled i in {i0, i0+1, i0+5, 2*i0} done
w=16: i0=916, sampled i in {i0, i0+1, i0+5, 2*i0} done
tightest nu-exponent slack at w=5: {'N1': 1, 'N2': 6, 'N4': 1, 'N5': 2, 'N7': 5, 'N8': 5}
checks: 6288, failures: 0
```

**Asymptotic bookkeeping (by hand).** Each inequality has the form const(w)·ν^a ≤ ν^b.
- **Exponents:**

  | Inequality | a | b | Slack b − a |
  |---|---|---|---|
  | N1 | 37 | 8w − 2 | 8w − 39 ≥ 1 |
  | N4 | 8w − 1 | 8w | 1 |
  | N5 | 16w − 6 | 16w − 4 | 2 |
  | N7 | 33 | 8w − 2 | ≥ 5 |
  | N8 | 8w − 7 | 8w − 2 | 5 |

  So the slack is at least ν¹ for every w ≥ 5.
- **Constants:** every const(w) is at most 2^{2w²+5w+9}, which is below C₁ = 2^{3w²+8w+20} ≤ ν.
- **Monotonicity:** the right-hand sides grow faster in ν than the left-hand sides, so checking at i = i₀ covers all larger i.
- **Tightness:** N1 and N4 have exactly one power of ν to spare at w = 5. That is where the B₂ exponent balance pins w ≥ 5, consistent with §7.

## Verified vs. only believed

- **Verified by hand:** everything listed above.
- **Verified numerically:** the appendix inequalities at the sampled (w, i), the constant claims for w ≤ 300, the exponent ordering for w ≤ 10000, and the toy brute force.
- **Only believed:**
  1. The general-w hand proofs of (N1)–(N8) and (St1)–(St3). I re-derived each and the script agrees at the sampled points, but I did not formalize them.
  2. That no exotic coincidence (a planted value equal to a head, an X₂ value equal to a translator, and so on) escapes the B₂ code events. I checked that each such coincidence is an instance of B₁ or P₂, but I argued this case by case, not exhaustively.

## Ordered fixes

1. **(S1), l.751:** replace the justification with "Qz ≤ Q·hi(i₂) = v⁺ for all quotients". Also fix l.125 and l.131 so they say that X₂ reaches up to Q·hi(m+1), above n_b (finding 1).
2. **Coverage case g ≡ b, l.739:** justify 4b ≤ v from (S7) (finding 2).
3. **Lemma shift-codes, l.197:** swap p and p′ (finding 3).
4. **Type 2 groups:** say "multiset {c₁, c₂} (c₁ = c₂ allowed)" (finding 4).
5. **Cosmetic:** rename the clashing symbols, tighten §7 and Remark k5, and soften the l.103 claim about prior work (findings 5–7).
