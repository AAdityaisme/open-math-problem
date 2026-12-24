# A202024: proof of Layman's description of the tail

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Notation: `a(1), a(2), …` is the sequence, `P(n) = a(1)+…+a(n)`, `P(0) = 0`. Call `s` *forbidden* if `s = k²+k+1`, `k ≥ 1` (3, 7, 13, 21, …).

## Theorem
The first 16 terms are 1,1,4,4,1,1,4,4,6,2,2,4,2,2,2,6. For n > 16, a(n) ∈ {2,4}, and a(n) = 4 exactly when

- n = 20 + j(j+9)/2, or n = 21 + j(j+11)/2, for some j ≥ 0.

So the first 4 after term 16 is term 20, and the gaps between successive 4s are 1,4,2,4,3,4,4,4,5,4,…: the (2j+1)-th gap is j+1 and the (2j+2)-th gap is 4.

## Step 0: lexicographically earliest = greedy
Let c be a sequence in which each c(n) is the least positive v such that no block ending at n has a forbidden sum. Then c avoids. If b also avoids and first differs from c at n, then b(n) was an allowed choice at n, so c(n) < b(n). Hence c is the lexicographically earliest avoiding sequence, and there is only one such. It remains to exhibit c and check each term is the least allowed value.

## Step 1: only two prefix sums matter
Every forbidden number is odd, since k²+k is even. The prefix sums P(0),…,P(16) are 0,**1**,2,6,10,**11**,12,16,20,26,28,30,34,36,38,40,46; only 1 and 11 are odd. As long as later terms are even, every later P(n) is even, so a block ending at n has odd sum only if it starts right after prefix 1 or prefix 11. The block sums to avoid then say: P(n) is not in

F = {k²+k+2} ∪ {k²+k+12}.

## Step 2: the rule
**Rule.** For n > 16: a(n) = 4 if P(n−1)+2 ∈ F, otherwise a(n) = 2.

Terms 1 to 22 are a finite check (terms 17 to 22 are 2,2,2,4,4,2). For n > 22:

- **v = 3** is forbidden by itself.
- **v = 1** is never allowed. If a(n−1) = 2, then 2+1 = 3. If a(n−1) = 4 and a(n−2) = 2, then 2+4+1 = 7. Both equal to 4 would put P(n−3)+2 and P(n−3)+6 in F. Two elements of F, the smaller at least 56, never differ by 4, so this does not happen (54 and 58 do; that is terms 20 and 21, inside the finite check).
- **v = 2** is allowed exactly when P(n−1)+2 ∉ F (Step 1).
- **v = 4** is allowed when P(n−1)+2 ∈ F: two elements of F, the smaller at least 46, never differ by 2, so P(n−1)+4 ∉ F.

(Differences in F: if j > k then j(j+1) − k(k+1) ≥ 2(k+1), and it must equal 2, 4, 8, 12, 6 or 14. The large solutions are k(k+1), j(j+1) = 30, 42 for difference 12 and 42, 56 for difference 14, giving the F-pairs 42, 44 and 54, 58. All others are smaller.)

## Step 3: spacing
P runs through the even numbers from 46 on, skipping exactly the elements of F, and each skip is one term 4. In order, for k = 6, 7, 8, …, the skipped values are

k(k+1)+12, (k+1)(k+2)+2, (k+1)(k+2)+12, …

Two consecutive skipped values differing by D have D/2 − 1 values of P strictly between them, so their 4s are D/2 − 1 apart.

- From k(k+1)+12 to (k+1)(k+2)+2: D = 2k − 8, gap k − 5 = 1, 2, 3, …
- From (k+1)(k+2)+2 to (k+1)(k+2)+12: D = 10, gap 4.

The first skip is 54 = 6·7+12, right after P(19) = 52, so the first 4 is term 20. Summing the gaps gives the closed forms. ∎

## Difficulty
Light. Once parity is noticed, it is a finite check plus one page of arithmetic with consecutive products k(k+1).
