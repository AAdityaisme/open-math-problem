# Proofs: A056744 near powers of two

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

`a(n)` is the least N whose binary expansion contains those of 1..n. "Word" means a binary expansion.

## 0. Setup

- **Code words.** S(n) = {⌊n/2⌋+1, …, n}. Every m ≤ n is a prefix of a member of S(n), and no member is a prefix of another. So N covers 1..n iff it contains every word of S(n). |S(n)| = ⌈n/2⌉.
- **Tails.** Each 1-bit of N starts a tail. Two code words cannot start at the same 1-bit, so N has at least ⌈n/2⌉ ones (Schoenfield's remark).
- **Border and gap.** bord(c) is c without its leading 1 and the zeros after it. gap(c) = |c| − |bord c| is the length of that leading `10…0`.
- **Length bound.** The gaps of all tails of N add up to |N|. A tail starting with c has gap ≥ gap(c), and every other tail has gap ≥ 1. Hence |N| ≥ Σ_{c∈S(n)} gap(c) + (ones(N) − ⌈n/2⌉).
- **Tight.** Call a cover *tight* if |N| = Σ gap(c). If a tight cover exists, a(n) is no longer than it, so the bound forces a(n) to be tight with exactly ⌈n/2⌉ ones.

## 1. Conjecture 3 (Schoenfield), "only if"

**Pigeonhole at a word v.** If X ⊆ S(n) consists of words whose border starts with v, then distinct words of X give distinct tails starting with v. If Y ⊆ S(n) consists of words not comparable with v, their tails do not start with v. So ones(N) ≥ |X| + |Y|.

Write n = 4Q + r with Q = 2^k ≥ 2 and 0 ≤ r < 4Q. Outside the windows, 7 ≤ r ≤ 4Q − 8.

- **7 ≤ r < 2Q, v = 11.** At most Q code words start with 11. At least Q + 1 have a border starting with 11: one for each of the Q − 1 numbers m < 2Q starting with 11 (2Q + m, or 4Q + 2m if 2Q + m is not in S(n)), plus 4Q + 3 and 4Q + 7.
- **2Q ≤ r ≤ 4Q − 8, v = Q − 1 = 1^k.** At most 4 code words start with v. The borders of 4Q−1, 4Q−2, 6Q−2, 6Q−1 and 5Q−1 all start with v.

Either way ones(N) ≥ ⌈n/2⌉ + 1 for **every** cover N.

## 2. Conjecture 3, "if": a tight cover exists in each window

**Construction theorem.** Let σ be a permutation of S(n) with bord(c) a prefix of σ(c) for all c, and let z ∈ S(n) be a power of two. If σ is one cycle, gluing the words in cyclic order so that z comes last gives a tight cover: c contributes gap(c), and z has empty border.

**Merging cycles.** If bord(c) is a prefix of σ(d) and bord(d) is a prefix of σ(c), swapping the two successors keeps the condition. When c and d lie in different cycles, the swap joins them. Call v *loose* if some σ(c) starts with v and bord(c) does not. The number of c with σ(c) starting with v does not depend on σ, so looseness survives swaps. If v = bord(d) is loose, d can be joined to a word with a strictly shorter border. By induction on border length, everything joins the cycle of z. A border v that is not loose is harmless if some e with bord(e) = v has only loose borders among its prefixes.

**The successor maps.** Let rot(y) be `y 1 0…0` padded to K + 1 bits. It is injective and has y as a prefix. For n = 2^(K+1) − 1 and 2^(K+1) − 2, σ(c) = rot(bord c). For n = 2^(K+1), use the same map with σ(n) = n.

For the other even n take σ = rot∘bord with these exceptions (P = 2^j, 32P = 2^(j+5)):

| n | exceptions c → σ(c) |
|---|---|
| 32P+2 | 32P→32P+1, 32P+1→24P, 32P+2→32P, 24P→32P+2 |
| 32P+4 | 32P→32P+1, 32P+1→32P+3, 32P+2→20P, 32P+3→24P, 32P+4→32P, 24P→32P+2, 20P→32P+4 |
| 32P+6 | 32P→32P+1, 32P+1→32P+3, 32P+2→32P+5, 32P+3→28P, 32P+4→32P, 32P+5→20P, 32P+6→24P, 24P→32P+2, 20P→32P+4, 24P+1→32P+6 |
| 32P−4 | 16P−1→32P−4, 24P−1→16P−1, 20P−1→32P−5 |
| 32P−6 | 16P−1→16P−2, 16P−2→32P−7, 24P−1→16P−1, 20P−1→32P−8, 18P−1→32P−9 |

The non-loose borders are among 3, 5, 6 (plus side) and 8P−1, 4P−1 (minus side), and each is harmless in the sense above.

**Odd n.** If n = 2i − 1 with i not a power of two, S(n) is S(2i) with 2i replaced by i. gap(2i) = gap(i), so a tight cover for 2i is tight for 2i − 1.

**Small n.** n ≤ 22 is checked directly from the b-file words (kernel computation).

## 3. Conjecture 2 (Smith): a(2^k+1) = 2^(k+⌊log₂ a(2^k)⌋) + a(2^k)

Let n = 2^k, A = a(n), N₀ = 2^(k+⌊log₂A⌋) + A, i.e. `10^(k−1)` written before A. N₀ begins with n + 1 and covers 1..n+1. It is tight, because gap(n+1) = k. So B = a(n+1) ≤ N₀, and B is tight with no spare ones. Its first code word c occurs only at the front.

- c < n: then c ≥ 2^(k−1)+1 has only k bits, so a number of B's length starting with c exceeds N₀. Contradiction.
- c = n: the last 1-bit of B starts a tail 10…0. That tail starts with a code word, which must be n. So n also occurs at the end. Contradiction.
- c = n + 1: deleting the leading 1 leaves a cover of 1..n, so it is ≥ A, and B ≥ N₀.

k = 0, 1 are checked by hand.

## 4. Conjecture 1 (Smith): a(2^k−1) = 2a(2^k−2) + 2^(k−1)

Let n = k − 1 ≥ 1 and M = 2^n. Read a cover left to right and record the last n bits as a state, starting from 0. Reading bit b in state q uses the edge (q, b).

**Every edge once.** Take the least cover for 2M − 1 (length 2M − 1) or for 2M − 2 (length 2M − 2). It is tight, so every edge with leading 1 is used exactly once (the loop at 1^n is missing in the second case). Following states backwards shows every nonzero edge is used. By the length, each is used exactly once.

**Exchange.** Suppose the state is p at times t₁ < t₃ and q at times t₂ < t₄, with t₁ < t₂ ≤ t₃ < t₄, and the walk leaves p by 1 at t₁ and by 0 at t₃. Swapping the blocks [t₁,t₂) and [t₃,t₄) keeps all windows and gives a smaller number. So this never happens in a least cover.

**Walk lemma.** A least cover ends with 1^n 0^n. Backwards from the end, suppose the last i states are the expected 1^x 0^{n−x}-type states (state M − 2^(n−x) at x steps from the end, x ≤ i) but the state at step i + 1 is not. Its only alternative is c = 2^(n−1) − 2^m with m = n − i − 1. Look at the first visit to u = M − 2^m. By the exchange rule, every state of the form (…01^i 0^j) met before that visit has already used its 0-edge before it. Following those 0-edges from j = 0 to j = m reaches c itself, which has therefore used its 0-edge early. But c uses it at step i + 1 from the end. Contradiction with "once".

**Insert or delete a 1.**
- The least cover for 2M − 2 is `X 1^n 0^n`. Inserting a 1 before the final zeros adds only the loop window 1^(n+1), so it covers 1..2M−1. Hence a(2M−1) ≤ 2a(2M−2) + M.
- In the least cover for 2M − 1 the loop at 1^n is used once and state 1^n is visited twice, so the word ends with 1^(n+1) 0^n. Deleting one 1 loses only the window 1^(n+1). Hence a(2M−2) ≤ (a(2M−1) − M)/2.

The two inequalities give equality.


_Referee (Gemini 4 Neon, 2026-12-23): FIX, three text fixes. Two applied above; the third (a Lean doc comment credits C4 to Smith, but it is Schoenfield's) is left so the Lean file stays byte-identical to its checked log. C1 and C3 were rated substantive, C2 light. See REFEREE.md._
