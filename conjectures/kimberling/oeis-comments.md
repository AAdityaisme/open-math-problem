# OEIS updates for the 21 gap conjectures and three tour formulas

Updated: 2026-12-10. **Not submitted.**

Correction, 2026-12-10: the earlier version of this file drafted a full proof-sketch comment for each entry. The OEIS policy on AI use (https://oeis.org/wiki/Use_of_AI_for_OEIS_Submissions, revision of 5 December 2026) does not allow that. It forbids "Using AI to generate the full text of comments" and bulk or serial AI submissions without prior permission, and it sets the format for an AI-assisted proof: leave the conjecture line intact, append "[Proved in Jones (2026). - ~~~~]", add one link, and include a formal verification. This file now follows that format. New accounts have one editing slot, so these go in one at a time, by Aadi, under the account "Aaditya Sharma".

The policy also says the submitter is responsible for correctness and must understand what is submitted. The "Proof idea" under each entry is for reading before submitting; it is not text to paste.

For each entry: (1) append the bracket to the end of the existing conjecture line in the Comments section; (2) add the link line to the Links section.

## A325444

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325444/A325444.lean">Lean 4 proof that every term is in {1,2,3,4}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): The numbers congruent to 3 or 5 mod 6 are never 2y or 3y+1, so all of them are terms of A325417; consecutive such numbers are at most 4 apart.

## A325445

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/frontier/lean/A325445.lean">Lean 4 proof that every term is in {1,2,3,4,6}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): A number n == 0 (mod 6) is a term of A325417 iff the 2-adic valuation of n is even; with this, a case split mod 36 bounds the gaps of the complement and excludes 5.

## A325494

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/kimberling/lean/A325494.lean">Lean 4 proof that every term is in {1,2,3}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): Numbers == 2, 4 (mod 6) are terms of A325419; n == 0 (mod 6) is a term iff the 3-adic valuation of n is even, and if it is odd then n+1 is a term.

## A325495

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/kimberling/lean/A325495.lean">Lean 4 proof that every term is in {1,2,3,4}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): Numbers == 3 (mod 6) are never terms of A325419, and for n == 0 (mod 6) the numbers n-1, n, n+1 are never all terms.

## A325496

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325496/A325496.lean">Lean 4 proof that every term is in {1,2,3,4}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): The numbers congruent to 0 or 2 mod 6 are never 2y+1 or 3y+1, so all of them are terms of A077477.

## A325497

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/frontier/lean/A325497.lean">Lean 4 proof that every term is in {1,2,3,4,6}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): A number n == 5 (mod 6) is a term of A077477 iff the 2-adic valuation of n+1 is even; with this, a case split mod 36 gives the result.

## A325518

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325518/A325518.lean">Lean 4 proof that every term is in {1,2,3,4,5,6}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): The numbers congruent to 5 mod 6 are never 2y or floor(3y/2), so all of them are terms of A325425.

## A325519

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/kimberling/lean/A325519.lean">Lean 4 proof that every term is in {1,2,3,4,5,6,7}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): x is a term of A325425 iff 3x is; for even M, 1+3^c*M is a term iff (1+2^c*M is a term) xor (c is odd). Hence 36k, 36k+3, 36k+4 are never all terms, which is the only way a gap above 7 could occur.

## A325520

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325520/A325520.lean">Lean 4 proof that every term is in {1,2,3,4,5,6}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): The numbers congruent to 2 mod 6 are never 2y+1 or floor(3y/2), so all of them are terms of A325427.

## A325522

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325522/A325522.lean">Lean 4 proof that every term is in {1,2,3}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): The numbers congruent to 2 or 5 mod 6 are never 3y or floor(3y/2), so all of them are terms of A325429.

## A325523

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325523/A325523.lean">Lean 4 proof that every term is in {1,2,3,5}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): Case split mod 36 on the free residue classes 2 and 5 mod 6 of A325429 and their images; a gap of 4 is excluded class by class.

## A325526

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325526/A325526.lean">Lean 4 proof that every term is in {1,2,3,4}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): The numbers congruent to 1 or 3 mod 6 are never 2y or 3y-1, so all of them are terms of A325462.

## A325527

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/frontier/lean/A325527.lean">Lean 4 proof that every term is in {1,2,3,4,6}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): A number n == 0 (mod 6) is a term of A325462 iff the 2-adic valuation of n is even; with this, a case split mod 36 gives the result.

## A325528

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325528/A325528.lean">Lean 4 proof that every term is in {1,2,3,4}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): The numbers congruent to 3 or 5 mod 6 are never 2y or 3y-2, so all of them are terms of A325464.

## A325529

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/frontier/lean/A325529.lean">Lean 4 proof that every term is in {1,2,3,4,5}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): n == 0 (mod 6) is a term of A325464 iff the 2-adic valuation of n is even, and n == 1 (mod 6) iff the 3-adic valuation of n-1 is even; a case split mod 12 then gives the result.

## A325530

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325530/A325530.lean">Lean 4 proof that every term is in {1,2,3,4}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): The numbers congruent to 0 or 4 mod 6 are never 2y-1 or 3y-1, so all of them are terms of A325440.

## A325531

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/frontier/lean/A325531.lean">Lean 4 proof that every term is in {1,2,3,4,6}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): A number n == 1 (mod 6) is a term of A325440 iff the 2-adic valuation of n-1 is even; with this, a case split mod 36 gives the result.

## A325532

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/kimberling/lean/A325532.lean">Lean 4 proof that every term is in {1,2,3}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): Numbers == 2, 4 (mod 6) are terms of A325442; n == 0 (mod 6) is a term iff the 3-adic valuation of n is even, and if it is odd then n-1 is a term.

## A325533

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/kimberling/lean/A325533.lean">Lean 4 proof that every term is in {1,2,3,4}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): Numbers == 3 (mod 6) are never terms of A325442, and for n == 0 (mod 6) the numbers n-1, n, n+1 are never all terms.

## A325541

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325541/A325541.lean">Lean 4 proof that every term is in {1,2,3,4}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): The numbers congruent to 0 or 4 mod 6 are never 2y+1 or 3y+2, so all of them are terms of A325539.

## A325542

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325542/A325542.lean">Lean 4 proof that every term is in {1,2,3,4,5,6,7}</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): Case split mod 36 on the free residue classes 0 and 4 mod 6 of A325539 and their images.

## A187028

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/frontier/lean/Tours3.lean">Lean 4 proof of the formula</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): The empirical formula is true: a(n) = 240*n^2 - 936*n + 912 for n > 3. It is an instance of a general count: the number of placements of a translation-invariant pattern in an n X n box is the sum over pattern shapes of (n - width)*(n - height), each factor taken as 0 when negative.

## A187047

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/frontier/lean/Tours3.lean">Lean 4 proof of the formula</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): The empirical formula is true: a(n) = 56*n^2 - 280*n + 360 for n > 3. It is an instance of a general count: the number of placements of a translation-invariant pattern in an n X n box is the sum over pattern shapes of (n - width)*(n - height), each factor taken as 0 when negative.

## A187508

```
[Proved in Sharma (2026), see Links. - ~~~~]
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/frontier/lean/Tours3.lean">Lean 4 proof of the formula</a>, GitHub, Dec 2026. Formal verification in Lean 4 with Mathlib.
```

Proof idea (not for pasting): The empirical formula is true: a(n) = 9*n^2 - 20*n + 10 for n > 1. It is an instance of a general count: the number of placements of a translation-invariant pattern in an n X n box is the sum over pattern shapes of (n - width)*(n - height), each factor taken as 0 when negative.
