# The records of A229830 are the partial sums of the little Schröder numbers

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Setup.** σ(k) = 1 2 … k+1 k … 2 for k ≥ 1, extended to words. A229830 is the limit of σⁿ(1): since σ(1) = 1 2, σⁿ(1) is a prefix of σⁿ⁺¹(1).
S = S(x) is the g.f. of the large Schröder numbers 1, 2, 6, 22, …, so S = 1 + xS + xS².
s = s(x) is the g.f. of the little ones 1, 1, 3, 11, 45, …, so 2s = 1 + S.
A104858 (offset 0) has g.f. T = s/(1−x).

**Theorem.** The records of A229830 are exactly at positions A104858(0) < A104858(1) < …, and the record at A104858(m) has value m+1.

## 1. Lengths: |σⁿ(k)| = [xⁿ] S^k
From S − 1 = x(S + S²), S^j − S^(j−1) = x(S^j + S^(j+1)). Sum over j = 1..k:

S^k = 1 + x[(S + … + S^(k+1)) + (S² + … + S^k)] = 1 + x Σ_{a ∈ σ(k)} S^a.

Lengths satisfy the same recursion: |σ⁰(k)| = 1 and |σⁿ⁺¹(k)| = Σ_{a ∈ σ(k)} |σⁿ(a)|. Induct on n.

## 2. The prefix before the first m+1
Let P₀ be empty and P_{m+1} = σ(P_m) · 1 2 … (m+1). By induction on m:

- every letter of P_m is ≤ m (σ raises the maximum by at most 1);
- P_m · (m+1) is a prefix of σᵐ(1): apply σ to P_m · (m+1) and use σ(m+1) = 1 2 … (m+1) (m+2) ….

So m+1 first appears right after P_m, at position |P_m| + 1, and everything before it is ≤ m.

## 3. Counting P_m
Unrolling, P_m is the concatenation of σ^(m−i)(1 2 … i) for i = 1..m. By step 1, |P_m| = [xᵐ] U with

U = Σ_{i≥1} xⁱ Q_i, where Q_i = S + S² + … + Sⁱ.

Since Q_{i+1} = S + S·Q_i (and Q₀ = 0), U = xS/(1−x) + xS·U. So V = 1/(1−x) + U satisfies

V = 1/(1−x) + xS·V.

Also 2s = 1 + S = 2 + xS(1 + S) = 2 + 2xS·s, so s = 1 + xS·s, and T = s/(1−x) satisfies the same equation as V.
That equation determines its coefficients one at a time, so V = T. Hence |P_m| + 1 = [xᵐ] T = A104858(m).

## 4. Records
By 2 and 3 the letter at A104858(m) is m+1 and all earlier letters are ≤ m, so it is a record. Conversely, let p be a record with value v ≥ 1.
The first v is at q = A104858(v−1). If p < q, the letter at p is ≤ v−1; if p > q, position q already holds v. Both are impossible, so p = q. ∎

In Lean, U and 1/(1−x) are truncated at xᵐ (`U m`, `E m`), and V = T is replaced by coefficient agreement up to degree m (`coeff_EU`).
