# Proof: the longest cycle of the 2-Fibonacci digraph has Lucas length

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-23.

**Setup.** `F(n)` has as vertices the binary words of length `n` with no factor 11, and arcs `x₁…xₙ → x₂…xₙb`, where `b` is any letter if `xₙ = 0` and `b = 0` if `xₙ = 1`. A cycle is a closed walk through distinct vertices; a loop counts, with length 1. `L(n)` is the Lucas number (`L(0) = 2, L(1) = 1`). Let `C(n)` be the set of words with no 11 even when read cyclically (`xₙ` followed by `x₁`).

**Claim.** For `n ≥ 2` the longest cycle of `F(n)` has length `L(n)`. For `n = 1` it has length 2. So the lengths are 2, 3, 4, 7, 11, …, which is A080023.

**Order 1.** There are two vertices, and `0 → 1 → 0` is a cycle.

**Count: `|C(n)| = L(n)` for `n ≥ 2`.** If `x₁ = 0`, the other `n−1` letters are any 11-free word: `Fib(n+1)` choices. If `x₁ = 1`, then `x₂ = xₙ = 0`, and what is left gives `Fib(n−1)` choices. The sum is `L(n)`.

**Upper bound (`n ≥ 2`).** Let `S` be the vertex set of a cycle. The vertices outside `C(n)` are the words `1w01`, where `1w0` has length `n−1`. Send such a word to `1w00`, and fix every word of `C(n)`. This maps `S` into `C(n)`. It is injective on `S`:

- The only possible collision is between `1w01` and `1w00`.
- A predecessor of either word is `a1w0` with `a` before a 1, so `a = 0`. Both words have the single predecessor `01w0`.
- On a cycle a vertex has one successor, so `S` cannot contain both.

Hence `|S| ≤ |C(n)| = L(n)`.

**Lower bound (`n ≥ 2`).** We build a cycle through all of `C(n)`.

1. Rotation `x₁x₂…xₙ → x₂…xₙx₁` is a permutation of `C(n)` along arcs of `F(n)`.
2. Call two words siblings if they differ at most in the first letter. Siblings have the same successors in `F(n)`, since `n ≥ 2` keeps the last letter equal. So if a permutation `σ` of `C(n)` runs along arcs, and `x`, `y` are siblings in different cycles of `σ`, exchanging `σ(x)` and `σ(y)` still runs along arcs and joins the two cycles.
3. Among permutations of `C(n)` along arcs, take `σ` whose cycle `O` through `0ⁿ` is largest. By step 2, `O` is closed under siblings in `C(n)`.
4. `O` is closed under rotation. Let `x ∈ O`, let `z` be its rotation, and let `x' = σ⁻¹(z)`. Then `x` and `x'` both have an arc to `z`, so they are siblings. So `x' ∈ O` and `z = σ(x') ∈ O`.
5. `O = C(n)`, by induction on the number of 1s. The word `0ⁿ` is in `O`. Otherwise rotate the word to the form `1v`. Its sibling `0v` is in `C(n)` and has fewer 1s, so `0v ∈ O`. Then `1v ∈ O`, and rotating on gives the original word.

So `σ` is a single cycle through all `L(n)` words of `C(n)`. ∎

**Where this sits.** The lower bound is a case of a known theorem: E. Moreno, "De Bruijn sequences and de Bruijn graphs for a general language", Theorem 10, gives an Eulerian circuit through the periodic words of an irreducible subshift, and the golden mean `{11}` is his running example. The proof above is self-contained. The upper bound is the new part, and it is short.
