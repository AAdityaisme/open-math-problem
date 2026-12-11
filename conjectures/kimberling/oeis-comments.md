# Proposed OEIS comments for the 21 gap conjectures and three tour formulas

Updated: 2026-12-09. **Not submitted.** OEIS edits need a registered account and are reviewed by OEIS editors; these are drafts for Aadi to submit under his own account. The name is the one chosen for the OEIS account (Aaditya Sharma, 2026-12-09). Each sketch is a summary of the Lean proof at the link; the Lean file is the proof.

Before submitting, read the sketch against the Lean file once more: the sketches were written from the proof notes and have not been refereed separately.

OEIS format: the first line goes in the Comments section, the second in the Links section.

## A325444

```
The conjecture is true: every term is in {1,2,3,4}. Sketch: The numbers congruent to 3 or 5 mod 6 are never 2y or 3y+1, so all of them are terms of A325417; consecutive such numbers are at most 4 apart. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325444/A325444.lean">Lean 4 proof that every term is in {1,2,3,4}</a>, 2026.
```

## A325445

```
The conjecture is true: every term is in {1,2,3,4,6}. Sketch: A number n == 0 (mod 6) is a term of A325417 iff the 2-adic valuation of n is even; with this, a case split mod 36 bounds the gaps of the complement and excludes 5. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/frontier/lean/A325445.lean">Lean 4 proof that every term is in {1,2,3,4,6}</a>, 2026.
```

## A325494

```
The conjecture is true: every term is in {1,2,3}. Sketch: Numbers == 2, 4 (mod 6) are terms of A325419; n == 0 (mod 6) is a term iff the 3-adic valuation of n is even, and if it is odd then n+1 is a term. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/kimberling/lean/A325494.lean">Lean 4 proof that every term is in {1,2,3}</a>, 2026.
```

## A325495

```
The conjecture is true: every term is in {1,2,3,4}. Sketch: Numbers == 3 (mod 6) are never terms of A325419, and for n == 0 (mod 6) the numbers n-1, n, n+1 are never all terms. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/kimberling/lean/A325495.lean">Lean 4 proof that every term is in {1,2,3,4}</a>, 2026.
```

## A325496

```
The conjecture is true: every term is in {1,2,3,4}. Sketch: The numbers congruent to 0 or 2 mod 6 are never 2y+1 or 3y+1, so all of them are terms of A077477. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325496/A325496.lean">Lean 4 proof that every term is in {1,2,3,4}</a>, 2026.
```

## A325497

```
The conjecture is true: every term is in {1,2,3,4,6}. Sketch: A number n == 5 (mod 6) is a term of A077477 iff the 2-adic valuation of n+1 is even; with this, a case split mod 36 gives the result. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/frontier/lean/A325497.lean">Lean 4 proof that every term is in {1,2,3,4,6}</a>, 2026.
```

## A325518

```
The conjecture is true: every term is in {1,2,3,4,5,6}. Sketch: The numbers congruent to 5 mod 6 are never 2y or floor(3y/2), so all of them are terms of A325425. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325518/A325518.lean">Lean 4 proof that every term is in {1,2,3,4,5,6}</a>, 2026.
```

## A325519

```
The conjecture is true: every term is in {1,2,3,4,5,6,7}. Sketch: x is a term of A325425 iff 3x is; for even M, 1+3^c*M is a term iff (1+2^c*M is a term) xor (c is odd). Hence 36k, 36k+3, 36k+4 are never all terms, which is the only way a gap above 7 could occur. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/kimberling/lean/A325519.lean">Lean 4 proof that every term is in {1,2,3,4,5,6,7}</a>, 2026.
```

## A325520

```
The conjecture is true: every term is in {1,2,3,4,5,6}. Sketch: The numbers congruent to 2 mod 6 are never 2y+1 or floor(3y/2), so all of them are terms of A325427. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325520/A325520.lean">Lean 4 proof that every term is in {1,2,3,4,5,6}</a>, 2026.
```

## A325522

```
The conjecture is true: every term is in {1,2,3}. Sketch: The numbers congruent to 2 or 5 mod 6 are never 3y or floor(3y/2), so all of them are terms of A325429. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325522/A325522.lean">Lean 4 proof that every term is in {1,2,3}</a>, 2026.
```

## A325523

```
The conjecture is true: every term is in {1,2,3,5}. Sketch: Case split mod 36 on the free residue classes 2 and 5 mod 6 of A325429 and their images; a gap of 4 is excluded class by class. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325523/A325523.lean">Lean 4 proof that every term is in {1,2,3,5}</a>, 2026.
```

## A325526

```
The conjecture is true: every term is in {1,2,3,4}. Sketch: The numbers congruent to 1 or 3 mod 6 are never 2y or 3y-1, so all of them are terms of A325462. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325526/A325526.lean">Lean 4 proof that every term is in {1,2,3,4}</a>, 2026.
```

## A325527

```
The conjecture is true: every term is in {1,2,3,4,6}. Sketch: A number n == 0 (mod 6) is a term of A325462 iff the 2-adic valuation of n is even; with this, a case split mod 36 gives the result. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/frontier/lean/A325527.lean">Lean 4 proof that every term is in {1,2,3,4,6}</a>, 2026.
```

## A325528

```
The conjecture is true: every term is in {1,2,3,4}. Sketch: The numbers congruent to 3 or 5 mod 6 are never 2y or 3y-2, so all of them are terms of A325464. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325528/A325528.lean">Lean 4 proof that every term is in {1,2,3,4}</a>, 2026.
```

## A325529

```
The conjecture is true: every term is in {1,2,3,4,5}. Sketch: n == 0 (mod 6) is a term of A325464 iff the 2-adic valuation of n is even, and n == 1 (mod 6) iff the 3-adic valuation of n-1 is even; a case split mod 12 then gives the result. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/frontier/lean/A325529.lean">Lean 4 proof that every term is in {1,2,3,4,5}</a>, 2026.
```

## A325530

```
The conjecture is true: every term is in {1,2,3,4}. Sketch: The numbers congruent to 0 or 4 mod 6 are never 2y-1 or 3y-1, so all of them are terms of A325440. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325530/A325530.lean">Lean 4 proof that every term is in {1,2,3,4}</a>, 2026.
```

## A325531

```
The conjecture is true: every term is in {1,2,3,4,6}. Sketch: A number n == 1 (mod 6) is a term of A325440 iff the 2-adic valuation of n-1 is even; with this, a case split mod 36 gives the result. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/frontier/lean/A325531.lean">Lean 4 proof that every term is in {1,2,3,4,6}</a>, 2026.
```

## A325532

```
The conjecture is true: every term is in {1,2,3}. Sketch: Numbers == 2, 4 (mod 6) are terms of A325442; n == 0 (mod 6) is a term iff the 3-adic valuation of n is even, and if it is odd then n-1 is a term. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/kimberling/lean/A325532.lean">Lean 4 proof that every term is in {1,2,3}</a>, 2026.
```

## A325533

```
The conjecture is true: every term is in {1,2,3,4}. Sketch: Numbers == 3 (mod 6) are never terms of A325442, and for n == 0 (mod 6) the numbers n-1, n, n+1 are never all terms. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/kimberling/lean/A325533.lean">Lean 4 proof that every term is in {1,2,3,4}</a>, 2026.
```

## A325541

```
The conjecture is true: every term is in {1,2,3,4}. Sketch: The numbers congruent to 0 or 4 mod 6 are never 2y+1 or 3y+2, so all of them are terms of A325539. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325541/A325541.lean">Lean 4 proof that every term is in {1,2,3,4}</a>, 2026.
```

## A325542

```
The conjecture is true: every term is in {1,2,3,4,5,6,7}. Sketch: Case split mod 36 on the free residue classes 0 and 4 mod 6 of A325539 and their images. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/conjectures/route2/A325542/A325542.lean">Lean 4 proof that every term is in {1,2,3,4,5,6,7}</a>, 2026.
```

## A187028

```
The empirical formula is true: a(n) = 240*n^2 - 936*n + 912 for n > 3. It is an instance of a general count: the number of placements of a translation-invariant pattern in an n X n box is the sum over pattern shapes of (n - width)*(n - height), each factor taken as 0 when negative. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/frontier/lean/Tours3.lean">Lean 4 proof of the formula</a>, 2026.
```

## A187047

```
The empirical formula is true: a(n) = 56*n^2 - 280*n + 360 for n > 3. It is an instance of a general count: the number of placements of a translation-invariant pattern in an n X n box is the sum over pattern shapes of (n - width)*(n - height), each factor taken as 0 when negative. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/frontier/lean/Tours3.lean">Lean 4 proof of the formula</a>, 2026.
```

## A187508

```
The empirical formula is true: a(n) = 9*n^2 - 20*n + 10 for n > 1. It is an instance of a general count: the number of placements of a translation-invariant pattern in an n X n box is the sum over pattern shapes of (n - width)*(n - height), each factor taken as 0 when negative. A machine-checked proof (Lean 4 with Mathlib) is linked below. - _Aaditya Sharma_, Dec 09 2026
Aaditya Sharma, <a href="https://github.com/AAdityaisme/open-math-problem/blob/main/frontier/lean/Tours3.lean">Lean 4 proof of the formula</a>, 2026.
```
