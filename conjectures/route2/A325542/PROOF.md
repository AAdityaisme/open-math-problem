# Paper proof: A325542

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Let S = A325539 and C = A325540.

1. Every n ≡ 0, 4 (mod 6) is in S: n is even (so not 2y+1) and n ≢ 2 (mod 3) (so not 3y+2).
2. For y ∈ S both 2y+1 and 3y+2 are in C. With y = 6j and y = 6j+4 (j ≥ 0, y ≥ 1):
   - 2y+1 ∈ {12j+1, 12j+9}, i.e. every n ≡ 1, 9 (mod 12) with n ≥ 9 is in C (n = 13, 25, … and 9, 21, …);
   - 3y+2 ∈ {18j+2, 18j+14}.
   Modulo 36 this puts in C every large enough n with n ≡ 1, 2, 9, 13, 14, 20, 21, 25, 32, 33 (mod 36).
   Every n ≥ 9 in these classes is produced this way (n = 9 from y = 4, 13 from y = 6, 14 from y = 4, 20 from y = 6, …), so all of them are in C.
3. The cyclic gaps of {1, 2, 9, 13, 14, 20, 21, 25, 32, 33} mod 36 are 1, 7, 4, 1, 6, 1, 4, 7, 1, 4, all ≤ 7. So for x ∈ C with x ≥ 9 the next element of C is at most x + 7. The elements of C below 9 are 3, 5, 8, followed by 5, 8, 9 (gaps 2, 3, 1).
   Hence every difference is in {1, …, 7}. ∎

(C is infinite because 2y+1 ∈ C for every y ∈ S.)
