# Referee Report: Five Kimberling Gap Conjectures

Refereed document: [conjectures/kimberling/last-five-proofs.md](last-five-proofs.md)
Entries: A325494, A325495 (Set A = A325419), A325532, A325533 (Set B = A325442), A325519 (Set C = A325425).

---

## Summary Verdicts

- **A325494** (gaps of A325419): **correct with minor fixes**
- **A325495** (gaps of complement of A325419): **correct with minor fixes**
- **A325532** (gaps of A325442): **correct with minor fixes**
- **A325533** (gaps of complement of A325442): **correct with minor fixes**
- **A325519** (gaps of complement of A325425): **correct with minor fixes**

**Bottom line:** Every theorem and core proof strategy is mathematically sound, mutual induction in Lemmas A and B is well-founded (`2 ≤ y < x`), Section 3's reduction modulo 36 and C1–C8 are exact, initial gaps are bounded as claimed, and every OEIS entry's `%N`, `%C` conjectured set, and `%O` offset match what is proved. There are **no theorem-breaking gaps**, only **two minor omitted hypotheses in intermediate lemmas** (`n ≥ 6` in Section 2's Key step; `M > 0` in C6) plus **minor wording and completeness omissions** (`1 ∈ S`, `x ≥ 1` / `k ≥ 0` bounds, `2 | n` in `v₂(n)` even `⇒ 4 | n`, `2 ≤ y < x` checks, and noting infinitude of `S` and `S^c`).

---

## Global / Setup Issues (Section 0)

*(Wording / completeness issues affecting all five entries)*

1. **Ambiguous definition of "preimage" vs. candidate preimage** *(wording)*
   - *Quote (lines 11–13):* `"x ∈ S exactly when x ≥ 1 and no y ∈ S with y < x has f(y) = x or g(y) = x. Such a y is a preimage of x."`
   - *Problem:* Requiring `y ∈ S` in the definition of `"preimage"` conflicts with lines 15, 19, 54, 87, and the proofs (e.g., `"no preimage at all"`, `"only preimage is y"`, `"the preimages are 2k + 1 and 3k + 1"`), where `"preimage"` means any positive integer `y < x` with `f(y) = x` or `g(y) = x` regardless of whether `y ∈ S`.
   - *Fix:* Define a *preimage* of `x` as a positive integer `y < x` with `f(y) = x` or `g(y) = x`, and restate the Rule as: `x ∈ S` iff `x ≥ 1` and no preimage of `x` lies in `S`.

2. **Missing positivity condition `x ≥ 1` in summary rule** *(wording)*
   - *Quote (line 15):* `"A number with no preimage at all is a member."`
   - *Problem:* Literally false for `x = 0` (`0` has no positive preimage `< 0`, yet `0 ∉ S`).
   - *Fix:* Write `"A positive integer x ≥ 1 with no preimage at all is a member."`

3. **Infinitude and strict monotonicity of `S` and `S^c` left implicit** *(completeness)*
   - *Quote (lines 46, 48, 79, 81, 136):* `"every gap of S is at most 3"`, `"every gap of the complement is at most 4"`, `"every gap of the complement is at most 7"`.
   - *Problem:* Each OEIS entry conjectures that every term of the infinite difference sequence lies in `{1, …, M}`. Proving `"every gap is at most M"` yields `"every difference term is in {1, …, M}"` only because `S` and `S^c` are infinite (proved immediately by the arithmetic progressions `6k+2 ∈ S`, `6k+3 ∈ S^c`, `6k+5 ∈ S_C`, `36k+7 ∈ S_C^c`) and strictly increasing (so differences are `≥ 1`).
   - *Fix:* State explicitly that `S` and `S^c` are infinite and strictly increasing, so `a(n+1) - a(n) ≥ 1` for all `n ≥ 1`.

---

## 1. A325494 (Gaps of A325419)

**Verdict: correct with minor fixes**

- **Real gaps:** None.
- **Wording / minor completeness issues:**

1. **`1 ∈ S` is used without explicit proof** *(completeness)*
   - *Quote (line 39):* `"k = 0: x = 3 and 1 is a member."` *(also line 46: `"S contains 1, 2 and every x ≡ 2, 4 (mod 6)."`)*
   - *Problem:* Lemma A is stated for `x ≥ 2`, so `1 ∈ S` does not follow from Lemma A and is used twice without an explicit justification.
   - *Fix:* Add one sentence before Lemma A: `"For x = 1, neither 3 | 1 nor 1 ≥ 3 holds, so 1 has no preimages and 1 ∈ S."`

2. **Implicit `2 ≤ y < x` domain checks and valuation identity in Lemma A** *(wording)*
   - *Quote (lines 35, 37, 42):* `"Otherwise x/3 ≡ 0 and by induction P(x/3) = [v₃(x) − 1 even]"` / `"If j is odd, 3j ≡ 3 (mod 6) is not a member (induction, row \"3\")"` / `"Suppose it is even. Then 3 | i; write i = 3t."`
   - *Problem:* Every inductive call on a preimage `y` requires `2 ≤ y < x` (true in all cases: `x/3 ≥ 2` for `x ≥ 6`; `(x-1)/2 ≥ 2` for `x ≥ 5`; `3j ≥ 3`; `3k+1 ≥ 4` for `k ≥ 1`; `2k+1 ≥ 25` for `k = 4i ≥ 4`), and line 42 skips the one-line step `v₃(12i) = 1 + v₃(i)` explaining why `v₃(12i)` even forces `3 | i`.
   - *Fix:* Note `2 ≤ y < x` at inductive steps and write `v₃(12i) = 1 + v₃(i)` before concluding `3 | i`.

3. **Initial gaps and reduction to `{1, 2, 3}` compressed** *(wording)*
   - *Quote (line 46):* `"S contains 1, 2 and every x ≡ 2, 4 (mod 6). So it is enough that for every k ≥ 0 one of 6k + 5, 6k + 6, 6k + 7 is a member."`
   - *Problem:* The link from this statement to every consecutive difference `a(n+1) - a(n)` (`n ≥ 1`, OEIS `%O 1,2`, `%C Conjecture: every term is in {1,2,3}.`) skips the explicit check of `a(1)=1, a(2)=2, a(3)=4` (gaps `1, 2`) and the case check for arbitrary `x ∈ S` (`x ≡ 4 (mod 6)` hits `{6k+5, 6k+6, 6k+7}` within `3`; `x ∈ {6k+5, 6k+6, 6k+7}` hits `6k+8` within `3`; `x ≡ 0, 1, 2 (mod 6)` hits `6k+2` or `6k+4` within `2`).
   - *Fix:* Add a two-line explicit verification of the initial gaps and residue cases.

---

## 2. A325495 (Gaps of complement of A325419)

**Verdict: correct with minor fixes**

- **Real gaps:** None.
- **Wording / minor completeness issues:**

1. **First term `3` of complement relies on unproved `1 ∈ S`** *(completeness)*
   - *Quote (line 48):* `"The complement contains every x ≡ 3 (mod 6) and its first term is 3."`
   - *Problem:* Lemma A gives `2 ∈ S` and `3 ∉ S`, while `1 ∈ S` (needed to rule out `1, 2` from the complement so `c(1) = 3`) is not explicitly proved in Section 1.
   - *Fix:* Explicitly prove `1 ∈ S` before Lemma A as in A325494.

2. **Missing range `k ≥ 0` and justification of `4 | n` from `v₂(n)` even** *(wording / minor gap in step)*
   - *Quote (line 48):* `"Between 6k + 3 and 6k + 9 the numbers 6k + 4 and 6k + 8 are members. ... Suppose all three are members, n = 6k + 6. Then v₃(n) is even, and n − 1 ∈ S gives v₂(n) even, so 4 | n and n + 1 ≡ 1 (mod 12)."`
   - *Problem:* (a) `k ≥ 0` is unstated (needed for `6k + 3 ≥ 3`, `n ≥ 6`, `n − 1 ≥ 5 ≥ 2`, `n + 1 ≥ 7 ≥ 2`). (b) `v₂(n)` being even by itself allows `v₂(n) = 0`; `4 | n` follows only because `n = 6k + 6` is even (`2 | n => v₂(n) ≥ 1 => v₂(n) ≥ 2`). (c) Does not state `S^c` is infinite (`6k+3 ∈ S^c`) and strictly increasing, matching A325495 (`%O 1,1`, `%C Conjecture: every term is in {1,2,3,4}.`).
   - *Fix:* Specify `k ≥ 0` and write `"since 2 | n and v₂(n) is even, v₂(n) ≥ 2, so 4 | n"`.

---

## 3. A325532 (Gaps of A325442)

**Verdict: correct with minor fixes**

- **Real (minor) gaps:**

1. **Missing hypothesis `n ≥ 6` (and omitted proof) in Key step** *(minor gap in lemma statement)*
   - *Quote (line 77):* `"Key step. Let n ≡ 0 (mod 6). If v₃(n) is odd then n − 1 ∈ S."`
   - *Problem:* Unlike Section 1's Key step (`n ≥ 6` in line 44), `n ≥ 6` is omitted here. For `n = 0`, `n ≡ 0 (mod 6)` holds, `v₃(0)` is undefined, and `n − 1 = −1 ∉ S`. Also the one-line proof from Lemma B (rows `5` mod 12 and `11` mod 12, requiring `n − 1 ≥ 5 ≥ 2`) is omitted.
   - *Fix:* State `"Let n ≡ 0 (mod 6), n ≥ 6. If v₃(n) is odd then n − 1 ∈ S: n − 1 ≡ 5 (mod 12) is a member, and n − 1 ≡ 11 (mod 12) is a member iff v₃(n) is odd."`

- **Wording / minor completeness issues:**

2. **Missing `v₃(12i + 12) = 1 + v₃(i + 1)` and `2 ≤ y < x` checks in Lemma B** *(wording)*
   - *Quote (line 75):* `"Suppose it is even. Then 3 | i + 1; write i + 1 = 3t."`
   - *Problem:* Omits why `v₃(12i + 12)` even implies `3 | (i + 1)` (namely `v₃(12(i + 1)) = 1 + v₃(i + 1)`) and leaves `2 ≤ y < x` implicit in all inductive appeals (`(x+1)/2 ≥ 7` when `4 | (x−1)` and `x ≥ 7`, `3j+3 ≥ 3`, `3k+2 ≥ 2`, `24t−1 ≥ 23` for `t ≥ 1`).
   - *Fix:* Add `v₃(12(i + 1)) = 1 + v₃(i + 1)` and note `2 ≤ y < x`.

3. **`1 ∈ S` unstated and `"As for A325494"` slightly misleading** *(wording / completeness)*
   - *Quote (line 79):* `"A325532: every gap of S is at most 3. As for A325494: with n = 6k + 6, either n ∈ S (v₃ even) or n − 1 ∈ S (v₃ odd)."`
   - *Problem:* (a) `1 ∈ S` (`1` has no preimage `< 1`, since `(1+1)/2 = 1 ≮ 1` and `3 ∤ 1`), `6k+2, 6k+4 ∈ S`, and `k ≥ 0` are omitted. (b) In A325494 the Key step gives a member in `{6k+6, 6k+7}`, so the max gap `3` falls between `6k+4` and `6k+7`; here we get a member in `{6k+5, 6k+6}`, so the max gap `3` falls on the right, between `6k+5` and `6k+8`.
   - *Fix:* State `k ≥ 0`, `1 ∈ S`, `6k+2, 6k+4 ∈ S`, and note explicitly that `6k+5 ∈ S` gives gap `3` up to `6k+8` while `6k+6 ∈ S` gives gaps `2, 2` across `[6k+4, 6k+8]`.

---

## 4. A325533 (Gaps of complement of A325442)

**Verdict: correct with minor fixes**

- **Real gaps:** None.
- **Wording / minor completeness issues:**

1. **First term `3` of complement relies on unproved `1 ∈ S`** *(completeness)*
   - *Quote (line 81):* `"A325533: every gap of the complement is at most 4. As for A325495."`
   - *Problem:* Concluding that the complement starts at `3` (matching A325443 `3, 6, 7, ...` and A325533 `%O 1,1`, `%C Conjecture: every term is in {1,2,3,4}.`) requires `1 ∈ S`, which is not explicitly proved in Section 2 (Lemma B starts at `x ≥ 2`).
   - *Fix:* Prove `1 ∈ S` explicitly (no preimage `< 1`) so `S^c` begins at `3`.

2. **Missing `k ≥ 0` and justification of `4 | n` from `v₂(n)` even** *(wording)*
   - *Quote (line 81):* `"Suppose 6k + 5, 6k + 6, 6k + 7 are all members, n = 6k + 6. Then v₃(n) is even, and n + 1 ∈ S gives v₂(n) even, so n − 1 ≡ 11 (mod 12), and n − 1 ∈ S needs v₃(n) odd."`
   - *Problem:* Leaves `k ≥ 0` unstated (`n ≥ 6`, `n − 1 ≥ 5 ≥ 2`, `n + 1 ≥ 7 ≥ 2`), and omits `2 | n => v₂(n) ≥ 1 => v₂(n) ≥ 2 => 4 | n => 12 | n`.
   - *Fix:* State `k ≥ 0` and justify `v₂(n) ≥ 2` from `2 | n`.

---

## 5. A325519 (Gaps of complement of A325425)

**Verdict: correct with minor fixes**

- **Real (minor) gaps:**

1. **Missing positivity hypothesis `M > 0` in C6** *(minor gap in lemma statement)*
   - *Quote (line 118):* `"C6. Let M be even with 3 ∤ M, and c ≥ 0. Then P(1 + 3ᶜM) = P(1 + 2ᶜM) xor [c odd]."`
   - *Problem:* Without `M > 0`, negative even integers with `3 ∤ M` (e.g. `M = −2`) satisfy the stated hypothesis, yet for `c = 1, M = −2` we get `P(−5) = 0 ≠ 1 = P(−3) xor 1`, and `"x = 1 + 3ᶜM > 1"` in the proof fails. (In C7, C6 is applied only to `M = 4u, 8u` with `u ≥ 2`, so `M > 0` holds when C6 is invoked.)
   - *Fix:* Require `M ≥ 2` (or `"Let M be a positive even integer with 3 ∤ M"`).

- **Wording / minor completeness issues:**

2. **Missing positivity qualifier `x ≥ 1` (and `s, r, q ≥ 0`) in C1–C5** *(wording)*
   - *Quote (lines 89, 91, 100, 104, 106, 110):* `"C1. Every x ≡ 5 (mod 6) is a member."`, `"C2. x ∈ S iff 3x ∈ S."`, `"C3. x ≡ 7 (mod 9), x ≡ 10 (mod 12) and x ≡ 30 (mod 36) are non-members."`, etc.
   - *Problem:* Each of C1–C5 implicitly assumes `x ≥ 1` (`s, r, q ≥ 0`); e.g., C2 uses `x ≥ 1` for `x < 2x` and `t ≥ 1` in `x = 3t`, and C1/C3'/C4/C5 fail for negative integers.
   - *Fix:* Prefix C1–C5 with `"For x ≥ 1"` (and take `s, r, q ≥ 0`).

3. **Unstated `1 ∈ S`, `2 ∈ S^c`, and `7 ∈ S^c` in the initial-gap bound** *(completeness)*
   - *Quote (line 136):* `"Below 7 the complement starts at 2, so the first gaps are at most 5."`
   - *Problem:* Does not explicitly justify why the complement starts at `2` (`1 ∈ S` has no preimage by line 87, so `2 = f(1) ∉ S`) or cite `7 ∈ S^c` (from C3) as the right endpoint bounding every gap below `7` by `7 − 2 = 5`.
   - *Fix:* Add `"Since 1 has no preimage, 1 ∈ S and 2 = f(1) ∈ S^c; by C3, 7 ∈ S^c, so every gap below 7 is at most 7 − 2 = 5."`

4. **Note on OEIS entry A325426's `%C` line (OEIS discrepancy, not a proof bug)**
   - In [scratch (not in this repository): oeisdata/seq/A325/A325426.seq](scratch (not in this repository): oeisdata/seq/A325/A325426.seq), `%N` defines A325426 as `"Complement of A325425"`, `%S` begins `2,4,6,7,10,...`, and the Mathematica code uses `Complement[Range[Last[a]], a]`, matching the paper proof. However, `%C` of A325426 inaccurately says `"These are the numbers 2x and floor(3x/2) as x ranges through the numbers x > 1 in A325425"`, which would omit `2 = 2·1`. This does not affect the proof of A325519.

---

## Independent Numerical Verification

- **Script:** [referee/verify_referee.py](referee/verify_referee.py) (written independently without reading `check-last-five.py`)
- **Output file:** [referee/verify_referee.out](referee/verify_referee.out)
- **Command:** `python3 referee/verify_referee.py | tee referee/verify_referee.out`
- **Scope & results (`1 ≤ x ≤ 2,000,000`, built directly from the greedy definition):**
  - **Preimage formulas & Rule:** Matched brute-force preimages for `1 ≤ x < 5000`, and `Avoid` Rule verified for all `1 ≤ x ≤ 2,000,000` on Sets A, B, C.
  - **OEIS `.seq` term-by-term match:** Matched 100% of `%S/%T/%U` terms in all 11 OEIS files (`A325419`: 64, `A325420`: 61, `A325494`: 86, `A325495`: 86, `A325442`: 64, `A325443`: 61, `A325532`: 86, `A325533`: 86, `A325425`: 63, `A325426`: 61, `A325519`: 86).
  - **Set A:** Lemma A + every intermediate step (`2 ≤ x ≤ 2,000,000`), Key step (`n ≥ 6`): **0 exceptions**.
    - `A325494` (`1,152,775` gaps): `{1: 472220, 2: 513886, 3: 166669}`
    - `A325495` (`847,223` gaps): `{1: 166669, 2: 277779, 3: 333332, 4: 69443}`
  - **Set B:** Lemma B + every intermediate step (`2 ≤ x ≤ 2,000,000`), Key step (`n ≥ 6`): **0 exceptions**.
    - `A325532` (`1,152,775` gaps): `{1: 472220, 2: 513886, 3: 166669}`
    - `A325533` (`847,223` gaps): `{1: 166669, 2: 277778, 3: 333333, 4: 69443}`
  - **Set C:** `C1`, `C2` + intermediate preimage checks (`1 ≤ x ≤ 666,666`), `C3`, `C3'`, `C4`, `C5` + all 4 subcases, `C6` (`999,999` pairs `(M, c)` with `M > 0`), `C7` + steps 1–2 (`1 ≤ k ≤ 222,222`), `C8` + intermediate equivalences (`1 ≤ k ≤ 55,555`), mod 36 non-member list: **0 exceptions**.
    - `A325519` (`913,146` gaps): `{1: 305242, 2: 232819, 3: 296640, 4: 63452, 5: 8239, 6: 3084, 7: 3670}`

---

## What I Did Not Check

- **Lean formalisations** (`the Lean workspace`) and the Rule's proof (`Avoid.mem_range_iff`), which the brief asked to take as given.
- **Author's Python script** (`check-last-five.py`, `check-last-five.out`) — intentionally unread so the numerical verification was independent.
- **OEIS `b*.txt` files** in `oeisdata/files/A325/` — present only as git-lfs pointer stubs locally, so only the `%S/%T/%U` terms in the `.seq` files were compared.
- **Numerical checks above `x = 2,000,000`**.
