# A331192: proof

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

F(1) = F(2) = 1. Digits have weights F(2), F(3), … = 1, 2, 3, 5, … from the right.

**Theorem.** The Zeckendorf word (no 11) and the dual Zeckendorf word (no 00) of n are both palindromes
if and only if n = F(2k−1) − 1 for some k > 0, or n = 2F(2k−1) − 4 for some k > 1.

## 1. Gap lists

n = 0 has the empty word (written "0" on the OEIS); it is in both families (k = 1 and k = 2).
Let n > 0 have a palindromic Zeckendorf word g. Its first digit is 1, so its last digit is 1. Let a₁, …, a_m ≥ 1
be the numbers of zeros between consecutive 1s, read from the right. The word g is a palindrome iff the
list (a₁, …, a_m) is.

## 2. The dual word in terms of the gaps

The rule 100 → 011 keeps the value. Applied repeatedly, a 1 followed by e ≥ 2 zeros becomes 0 B(e), where
B(e) has length e:

    B(2) = 11,  B(3) = 110,  B(e+2) = 10 B(e).

Work from the right. A gap of 1 changes nothing. At the first gap a_j ≥ 2, the 1 to its left becomes 0 and the
gap becomes B(a_j). The next gap then has one more zero, so it is at least 2, and it changes as well. So every
later gap changes. Hence

    dual(g) = B(a_m + 1) … B(a_{j+1} + 1) B(a_j) (1 0)^{j−1} 1.

This word starts with 1, has no 00, and has value n. The dual word is unique, so this is it.
If all gaps are 1, the dual word is g itself.

## 3. When is it a palindrome?

Assume (a_i) is a palindrome and dual(g) is a palindrome.

**(a) All gaps are 1.** Then g = 1010…01 and both words are palindromes.

**(b) Some gap is ≥ 2 but a₁ = 1.** Then a_m = 1, so dual(g) starts with B(2) = 11. It ends in 01. Contradiction.

**(c) m = 1, a₁ = a ≥ 2.** dual(g) = B(a) 1. This is 111 for a = 2, 1101 for a = 3, 10111 for a = 4, 101101 for
a = 5. For a ≥ 6 it starts with 1010, and it ends in 111 or 1101. So a = 2 or a = 5.

**(d) m ≥ 2, a₁ = a_m = a ≥ 2.** Then dual(g) = B(a+1) · X · B(a) 1, where X = B(a_{m−1}+1) … B(a₂+1). The two outer
parts both have length a+1, so B(a+1) is the reverse of B(a) 1, and X is a palindrome.

* a = 2: 110 against 111, no. a = 3: 1011 against 1011, yes. a = 4: 10110 against 11101, no.
  For a ≥ 5, B(a+1) starts with 1010, but the reverse of B(a) 1 starts with 111 or 1011, no. So a = 3.
* X is a palindrome built from the palindromic list (a₂, …, a_{m−1}). Compare the outermost blocks: B(a₂+1) must be
  a palindrome. B(3) = 110 is not; for e ≥ 4, B(e) starts with 10 and ends in 11 or 110. So a₂ + 1 = 2.
  Remove the outer pair and repeat: all inner gaps are 1.

So the gap list is one of (1, …, 1), (2), (5), (3, 1, …, 1, 3). Conversely all of these work: the dual words are g,
111, 101101 and 1011 1^{2r} 1101.

## 4. Values

* r gaps equal to 1: F(2) + F(4) + … + F(2r+2) = F(2r+3) − 1, which is the first family with k = r + 2.
* (2): 1001 = 6 = 2F(5) − 4. (5): 1000001 = 22 = 2F(7) − 4.
* (3, 1^r, 3): 1 + [F(6) + F(8) + … + F(2r+6)] + F(2r+10) = 1 + F(2r+7) − 5 + F(2r+10) = 2F(2r+9) − 4, since
  F(2r+7) + F(2r+10) = F(2r+7) + F(2r+8) + F(2r+9) = 2F(2r+9). This is k = r + 5.

Together these are exactly the two families. ∎
