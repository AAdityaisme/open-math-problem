# The last five of Kimberling's 21 gap conjectures: paper proofs

Updated: 2026-12-09 17:10 PST. Written by Claude Fable 5.2 for Aadi. **Status: paper proofs, refereed by a different model (Gemini 4 Hydrogen, `REFEREE.md`: all five correct, minor fixes, applied below). Lean: all five formalised and re-run, `lean/`.** Every lemma below was checked numerically for all x ≤ 6,000,000 by `check-last-five.py` (output `check-last-five.out`, 0 exceptions).

Entries: [A325494](https://oeis.org/A325494), [A325495](https://oeis.org/A325495), [A325532](https://oeis.org/A325532), [A325533](https://oeis.org/A325533), [A325519](https://oeis.org/A325519). Guide: [A325417](https://oeis.org/A325417).

## 0. Setup

Two maps f, g are fixed. S is the greedy set: a(n) is the least positive integer that is not an earlier term and not f or g of an earlier term. The only fact used about S is the membership rule (Lean, `Avoid.mem_range_iff` in the sixteen existing files):

> **Rule.** x ∈ S exactly when x ≥ 1 and no y ∈ S with y < x has f(y) = x or g(y) = x.

Such a y is a **preimage** of x. Write P(x) for "x ∈ S". v₂ and v₃ are the exponents of 2 and 3 in a number. All proofs are by strong induction on x: a claim about x may use every claim about smaller numbers.

A number with no smaller candidate preimage is a member; in particular 1 ∈ S in all three sets. A number whose only candidate preimage is y is a member exactly when y is not.

In each section S and its complement are infinite (each contains a whole residue class) and are listed in increasing order, so "every gap is at most m" is the same as "every difference is in {1, …, m}".

## 1. Set A = A325419 (avoid 3y and 2y + 1): A325494 and A325495

**Preimages of x.** x/3 if 3 | x. (x − 1)/2 if x is odd and x ≥ 3.

**Lemma A.** For x ≥ 2:

| x mod 6 | Membership |
|---|---|
| 2, 4 | member |
| 0 | member iff v₃(x) is even |
| 5 | member iff v₂(x + 1) is even |
| 3 | never a member |
| 1, with x ≡ 7 (mod 12) | member |
| 1, with x ≡ 1 (mod 12) | member iff v₃(x − 1) is odd |

*Proof.*

- **x ≡ 2, 4.** Even and prime to 3: no preimage.
- **x ≡ 0.** Even, so the only preimage is x/3, which is even. If 3 ∤ x/3 then x/3 ≡ 2 or 4 is a member, x is not, and v₃(x) = 1. Otherwise x/3 ≡ 0 and by induction P(x/3) = [v₃(x) − 1 even], so P(x) = [v₃(x) even].
- **x ≡ 5.** Odd and prime to 3, so the only preimage is y = (x − 1)/2, and y ≡ 2 (mod 3), y + 1 = (x + 1)/2. If v₂(x + 1) = 1 then y is even, y ≡ 2 (mod 6), a member, so x is not. If v₂(x + 1) ≥ 2 then y ≡ 5 (mod 6) and P(y) = [v₂(x + 1) − 1 even], so P(x) = [v₂(x + 1) even].
- **x ≡ 1, x = 6j + 1, j ≥ 1.** Odd and prime to 3, so the only preimage is 3j. If j is odd, 3j ≡ 3 (mod 6) is not a member (induction, row "3"), so x is a member; this is x ≡ 7 (mod 12). If j is even, 3j ≡ 0 (mod 6), P(3j) = [v₃(3j) even], and v₃(3j) = v₃(x − 1). So P(x) = [v₃(x − 1) odd].
- **x ≡ 3, x = 6k + 3.** The preimages are 2k + 1 and 3k + 1. It is enough that one is a member.
  - k = 0: x = 3 and 1 is a member.
  - k odd: 3k + 1 is even and ≡ 1 (mod 3), so ≡ 4 (mod 6), a member.
  - k = 2j, j odd: 3k + 1 = 6j + 1 ≡ 7 (mod 12), a member.
  - k = 4i, i ≥ 1: 3k + 1 = 12i + 1 is a member iff v₃(12i) is odd. Suppose it is even. Then 3 | i; write i = 3t. Now v₃(36t) = 2 + v₃(t) is even, so v₃(t) is even. The other preimage is 2k + 1 = 24t + 1 ≡ 1 (mod 12), a member iff v₃(24t) = 1 + v₃(t) is odd, which holds. ∎

**Key step.** Let n ≡ 0 (mod 6), n ≥ 6. If v₃(n) is odd then n + 1 ∈ S: n + 1 ≡ 7 (mod 12) is a member, and n + 1 ≡ 1 (mod 12) is a member iff v₃(n) is odd.

**A325494: every gap of S is at most 3.** S contains 1, 2 and every x ≡ 2, 4 (mod 6). So it is enough that for every k ≥ 0 one of 6k + 5, 6k + 6, 6k + 7 is a member. Put n = 6k + 6. If v₃(n) is even, n ∈ S. If odd, n + 1 ∈ S by the key step. ∎

**A325495: every gap of the complement is at most 4.** The complement contains every x ≡ 3 (mod 6) and its first term is 3. Between 6k + 3 and 6k + 9 the numbers 6k + 4 and 6k + 8 are members. If one of 6k + 5, 6k + 6, 6k + 7 is a non-member, both gaps it makes are at most 4. Suppose all three are members, n = 6k + 6. Then v₃(n) is even, and n − 1 ∈ S gives v₂(n) even; n is even, so 4 | n and n + 1 ≡ 1 (mod 12). Then n + 1 ∈ S needs v₃(n) odd. Contradiction. ∎

## 2. Set B = A325442 (avoid 2y − 1 and 3y): A325532 and A325533

The mirror image of section 1.

**Preimages of x.** x/3 if 3 | x. (x + 1)/2 if x is odd and x ≥ 3.

**Lemma B.** For x ≥ 2:

| x mod 6 | Membership |
|---|---|
| 2, 4 | member |
| 0 | member iff v₃(x) is even |
| 1 | member iff v₂(x − 1) is even |
| 3 | never a member |
| 5, with x ≡ 5 (mod 12) | member |
| 5, with x ≡ 11 (mod 12) | member iff v₃(x + 1) is odd |

*Proof.*

- **x ≡ 2, 4** and **x ≡ 0:** as in Lemma A.
- **x ≡ 1, x ≥ 7.** The only preimage is y = (x + 1)/2, with y ≡ 1 (mod 3) and y − 1 = (x − 1)/2. If v₂(x − 1) = 1, y is even, y ≡ 4 (mod 6), a member, so x is not. If v₂(x − 1) ≥ 2, y ≡ 1 (mod 6), y ≥ 7, and P(y) = [v₂(x − 1) − 1 even], so P(x) = [v₂(x − 1) even].
- **x ≡ 5, x = 6j + 5, j ≥ 0.** The only preimage is 3j + 3. If j is even it is ≡ 3 (mod 6), not a member, so x is; this is x ≡ 5 (mod 12). If j is odd it is ≡ 0 (mod 6), P(3j + 3) = [v₃(3j + 3) even] and v₃(3j + 3) = v₃(x + 1). So P(x) = [v₃(x + 1) odd].
- **x ≡ 3, x = 6k + 3.** The preimages are 2k + 1 and 3k + 2.
  - k even: 3k + 2 ≡ 2 (mod 6), a member (for k = 0 it is 2; 1 is also a preimage of 3).
  - k = 2j + 1, j even: 3k + 2 = 6j + 5 ≡ 5 (mod 12), a member.
  - k = 4i + 3: 3k + 2 = 12i + 11 is a member iff v₃(12i + 12) is odd. Suppose it is even. Then 3 | i + 1; write i + 1 = 3t. v₃(36t) = 2 + v₃(t) even gives v₃(t) even. The other preimage is 2k + 1 = 8i + 7 = 24t − 1 ≡ 11 (mod 12), a member iff v₃(24t) = 1 + v₃(t) is odd, which holds. ∎

**Key step.** Let n ≡ 0 (mod 6), n ≥ 6. If v₃(n) is odd then n − 1 ∈ S: n − 1 ≡ 5 (mod 12) is a member, and n − 1 ≡ 11 (mod 12) is a member iff v₃(n) is odd.

**A325532: every gap of S is at most 3.** S contains 1, 2 and every x ≡ 2, 4 (mod 6). For k ≥ 0 put n = 6k + 6. Either n ∈ S (v₃ even) or n − 1 ∈ S (v₃ odd). A member at 6k + 6 cuts the stretch from 6k + 4 to 6k + 8 into gaps 2, 2; a member at 6k + 5 cuts it into 1, 3. ∎

**A325533: every gap of the complement is at most 4.** As for A325495: the complement contains every x ≡ 3 (mod 6), its first term is 3, and a non-member among 6k + 5, 6k + 6, 6k + 7 (k ≥ 0) is enough. Suppose 6k + 5, 6k + 6, 6k + 7 are all members, n = 6k + 6. Then v₃(n) is even, and n + 1 ∈ S gives v₂(n) even; n is even, so 4 | n and n − 1 ≡ 11 (mod 12), and n − 1 ∈ S needs v₃(n) odd. Contradiction. ∎

## 3. Set C = A325425 (avoid 2y and ⌊3y/2⌋): A325519

⌊3y/2⌋ sends 2t to 3t and 2t + 1 to 3t + 1.

**Preimages of x.** x/2 if x is even. 2x/3 if x ≡ 0 (mod 3). (2x + 1)/3 if x ≡ 1 (mod 3) and x > 1. So x ≡ 2 (mod 3) has no preimage through the second map.

**C1.** Every x ≡ 5 (mod 6) is a member. (No preimage.)

**C2.** x ∈ S iff 3x ∈ S.

*Proof.* Strong induction on x.
- **x ∈ S.** The preimages of 3x are 2x, and 3x/2 when x is even. 2x = f(x) is not a member. For x even, 3x/2 = g(x) is not a member. So 3x ∈ S.
- **x ∉ S.** Some preimage p of x is a member.
  - x = 2p. By induction 3p ∈ S, and f(3p) = 3x. So 3x ∉ S.
  - x = 3t, p = 2t. By induction 6t ∈ S, and g(6t) = 9t = 3x. So 3x ∉ S.
  - x = 3t + 1, p = 2t + 1. 2x = 6t + 2 ≡ 2 (mod 3), so its only preimage is x, which is not a member. So 2x ∈ S, and g(2x) = 3x. So 3x ∉ S. ∎

**C3.** x ≡ 7 (mod 9), x ≡ 10 (mod 12) and x ≡ 30 (mod 36) are non-members.

*Proof.* 9s + 7 has preimage (2x + 1)/3 = 6s + 5 ∈ S. 12s + 10 = 2(6s + 5). 36s + 30 = 3(12s + 10), then C2. ∎

**C3′.** x ≡ 14 (mod 18) is a member. (18r + 14 ≡ 2 (mod 3), so its only preimage is 9r + 7, a non-member by C3.)

**C4.** x ≡ 10 (mod 18) is a non-member.

*Proof.* x = 18s + 10 has preimage 9s + 5. For s even it is ≡ 5 (mod 6), a member. For s = 2r + 1 it is 18r + 14, a member by C3′. ∎

**C5.** x ≡ 16 (mod 24) is a non-member.

*Proof.* x = 24s + 16 has preimages 12s + 8 and 16s + 11. Since 12s + 8 ≡ 2 (mod 3), P(12s + 8) = ¬P(6s + 4), and 6s + 4 has preimages 3s + 2 and 4s + 3.
- s odd: 3s + 2 ≡ 5 (mod 6) is a member, so 6s + 4 is not, so 12s + 8 is, so x is not.
- s = 2r, r ≡ 0 (mod 3): 16s + 11 = 32r + 11 ≡ 5 (mod 6) is a member, so x is not.
- s = 2r, r ≡ 1 (mod 3): 4s + 3 = 8r + 3 ≡ 5 (mod 6) is a member, so 6s + 4 is not, so 12s + 8 is, so x is not.
- s = 2r, r = 3q + 2: 3s + 2 = 18q + 14 is a member by C3′, so 6s + 4 is not, so 12s + 8 is, so x is not. ∎

**C6.** Let M ≥ 2 be even with 3 ∤ M, and c ≥ 0. Then P(1 + 3ᶜM) = P(1 + 2ᶜM) xor [c odd].

*Proof.* For c ≥ 1, x = 1 + 3ᶜM is odd and ≡ 1 (mod 3), so its only preimage is (2x + 1)/3 = 1 + 3ᶜ⁻¹·(2M). So P(1 + 3ᶜM) = ¬P(1 + 3ᶜ⁻¹·2M). Induct on c, with 2M in place of M. ∎

**C7.** There is no k ≥ 1 with 4k ∈ S, 8k + 1 ∉ S and 9k + 1 ∈ S.

*Proof.* Suppose there is.
1. **k is even.** For k odd, 9k + 1 ≡ 10 (mod 18), a non-member by C4.
2. **4k + 1 ∈ S.** 6k + 1 is a preimage of 9k + 1, so 6k + 1 ∉ S. 6k + 1 is odd and ≡ 1 (mod 3), so its only preimage is 4k + 1, which is therefore a member.
3. **Write k = 3ᵇu with 3 ∤ u.** u is even. By C2, P(4u) = P(4k) = 1. If u ≡ 1 (mod 3) then 4u ≡ 16 (mod 24), a non-member by C5. So u ≡ 2 (mod 3).
4. **C6 with M = 4u and M = 8u, c = b:** P(4k + 1) = P(1 + 2ᵇ⁺²u) xor [b odd] and P(8k + 1) = P(1 + 2ᵇ⁺³u) xor [b odd].
   - b even: 2ᵇ⁺³u ≡ 2·2 ≡ 1 (mod 3), so 1 + 2ᵇ⁺³u ≡ 5 (mod 6) is a member and P(8k + 1) = 1. This contradicts 8k + 1 ∉ S.
   - b odd: 2ᵇ⁺²u ≡ 2·2 ≡ 1 (mod 3), so 1 + 2ᵇ⁺²u ≡ 5 (mod 6) is a member and P(4k + 1) = 1 xor 1 = 0. This contradicts step 2. ∎

**C8.** For k ≥ 1, the numbers 36k, 36k + 3, 36k + 4 are not all members.

*Proof.* P(36k) = P(4k) by C2. P(36k + 3) = P(12k + 1) by C2, and 12k + 1 is odd and ≡ 1 (mod 3) with only preimage 8k + 1, so P(36k + 3) = ¬P(8k + 1). If 36k + 4 ∈ S then its preimage 18k + 2 ∉ S; 18k + 2 ≡ 2 (mod 3) has only preimage 9k + 1, so 9k + 1 ∈ S. All three members would give 4k ∈ S, 8k + 1 ∉ S, 9k + 1 ∈ S, against C7. ∎

**A325519: every gap of the complement is at most 7.** By C3 and C4 every x with x mod 36 in {7, 10, 16, 22, 25, 28, 30, 34} is a non-member. Consecutive residues in this list differ by 3, 6, 6, 3, 3, 2, 4, and then by 9 from 34 to 43. So the only place a gap above 7 could occur is between 36k − 2 and 36k + 7, for k ≥ 1. A non-member anywhere in 36k, …, 36k + 5 cuts that into two gaps of at most 7. C8 gives one among 36k, 36k + 3, 36k + 4. At the start: 1 ∈ S, so 2 = f(1) is the first non-member, and 7 is a non-member by C3, so every gap below 7 is at most 5. ∎

## 4. Why the earlier attempts stopped

- **Sets A and B.** The earlier chain lemmas covered the classes with one preimage. The class x ≡ 3 (mod 6) has two, and was read as needing base-2 and base-3 digits together. It does not: it is simply never a member, and the proof is a mutual induction with the class next to it.
- **Set C.** The statement is not local (the corruption test in `all-21-gap-conjectures.md` breaks in 3 of 20 runs), and there is no closed form for S: for odd x, membership follows a Collatz-like walk x − 1 = 3ᶜM → 1 + 2ᶜM. The proof never needs the closed form. It needs two relations between members (C2, C6) and two fixed residue facts (C4, C5).

## 5. Not done

- Lean: done, see `lean/` (five files, each re-run by a second session; standard axioms only).
- A new web or arXiv search for these five entries. The family search of `../route2/PRIOR-ART.md` found nothing; Left to Solve has no entry for them.
