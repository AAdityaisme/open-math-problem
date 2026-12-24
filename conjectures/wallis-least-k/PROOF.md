# Proof: the A247971 and A247973 steps are 0 or 1

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

**Definitions (OEIS).** v(1) = 0, v(2) = 1, v(n) = v(n−1)/(n−2) + v(n−2). For k ≥ 1 put

- U_k = 4k / v(2k)², error a_k = U_k − π. A247971(n) = least k with a_k < 1/n.
- L_k = (4k+2) / v(2k+2)², error b_k = π − L_k. A247973(n) = least k with b_k < 1/n.

**Idea.** When k grows by 1, the reciprocal of the error grows by at least 1. So if k works for n, then k+1 works for n+1.

## 1. Product formulas

By induction v(2k+1) = v(2k) > 0, hence v(2k+2) = v(2k)·(2k+1)/(2k). Therefore

- U_{k+1} = U_k · 4k(k+1)/(2k+1)², so U_k − U_{k+1} = U_k/(2k+1)².
- L_k = U_k · 2k/(2k+1).
- L_{k+1} = L_k · (2k+2)²/((2k+1)(2k+3)), so L_{k+1} − L_k = L_k/((2k+1)(2k+3)).

L_k is twice the k-th partial Wallis product, so L_k → π, and then U_k → π. U decreases and L increases, so a_k ≥ 0 and b_k ≥ 0.

## 2. Upper bounds on the errors

**U_k (8k−1)/(8k+1) increases to π.** With s = 4k(k+1), the step is the inequality
s(16s+7) ≥ (s+1)(16s−9), and the two sides differ by exactly 9. Hence a_k ≤ 2π/(8k−1).

**L_k (8k+5)/(8k+3) decreases to π.** With t = (2k+2)², the step is
t(16t−25) ≤ (t−1)(16t−9), and the two sides again differ by exactly 9. Hence L_k ≥ π(8k+3)/(8k+5) and b_k ≤ 2π/(8k+5).

## 3. The key inequality: e·e′ ≤ e − e′ for consecutive errors e, e′

**First sequence, k ≥ 2.** a_k a_{k+1} ≤ 4π²/((8k−1)(8k+7)) and a_k − a_{k+1} = U_k/(2k+1)² ≥ π/(2k+1)².
It is enough that 4π(2k+1)² ≤ (8k−1)(8k+7). With π < 3.15, right minus left is at least 13.6k² − 2.4k − 19.6 > 0 for k ≥ 2.

**First sequence, k = 1.** U_1 = 4 and U_2 = 32/9, so (4−π)(32/9−π) < 4/9 by 3.14 < π < 3.15.

**Second sequence, k ≥ 1.** b_k b_{k+1} ≤ 4π²/((8k+5)(8k+13)) and
b_{k+1} is smaller than b_k by L_k/((2k+1)(2k+3)) ≥ π(8k+3)/((8k+5)(2k+1)(2k+3)).
It is enough that 4π(2k+1)(2k+3) ≤ (8k+3)(8k+13). With π < 3.15, right minus left is at least 13.6k² + 27.2k + 1.2 > 0.

## 4. Conclusion

Let e_k be either error and let k = a(n) be the least index with e_k < 1/n; it exists because e_k → 0.

- **a(n+1) ≥ a(n):** an index that works for n+1 also works for n.
- **a(n+1) ≤ a(n)+1:** by section 3, e_{k+1}(1 + e_k) ≤ e_k, so e_{k+1} ≤ e_k/(1+e_k) < (1/n)/(1+1/n) = 1/(n+1), because x/(1+x) is increasing.

So a(n+1) − a(n) ∈ {0,1} for every n ≥ 1. The OEIS comments ask for n ≥ 2. ∎
