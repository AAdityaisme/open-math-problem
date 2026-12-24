# fracroot-floor: paper proof

**Author:** Aaditya Sharma (2026). Part of [open-math-problem](https://github.com/AAdityaisme/open-math-problem); outside work used here is credited below.

Updated: 2026-12-21. Lean: `Conj/FracrootFloor.lean` (copy in this folder).

Every entry is `a(n) = ⌊1/{(c + n^k)^(1/k)}⌋` with `k = 4` (or `k = 3` for A184534) and
`c` a constant or `c = n`, `c = 2n`. One criterion turns the real floor into integer inequalities;
one recurrence lemma then gives every stated recurrence with its exact start index.

## 1. The criterion (Lean: `F_eq`)

Let `y = (c + n^k)^(1/k)` and suppose `c + n^k < (n+1)^k`, so `n < y < n+1` and `{y} = y − n`.
For an integer `q ≥ 1`,

    ⌊1/{y}⌋ = q  ⟺  1/(q+1) < y − n ≤ 1/q
              ⟺  n + 1/(q+1) < y ≤ n + 1/q.

Both sides are positive, so raise to the `k`-th power (`y^k = c + n^k`) and clear `q^k`, `(q+1)^k`:

    (c + n^k)·q^k ≤ (nq + 1)^k   and   (n(q+1) + 1)^k < (c + n^k)·(q+1)^k.

## 2. k = 4 (Lean: `F4_of`, `F4_div`, `F4_closed`)

`(nq+1)^4 − (c+n^4)q^4 = q^3(4n^3 − cq) + 6n^2q^2 + 4nq + 1`. So with `Q = q+1`:

* the first inequality holds if `cq ≤ 4n^3`;
* the second holds if `4n^3·Q + 6n^2 + 2 ≤ cQ^2` and `Q ≥ 2n+1`
  (then `6n^2Q^2 + 4nQ + 1 < (6n^2 + 2)Q^2`).

**Constant c.** Take `q = ⌊4n^3/c⌋`. Then `cq ≤ 4n^3 < cQ`, so `cQ^2 ≥ (4n^3+1)Q`, and the second
condition follows from `Q ≥ 6n^2 + 2`, which holds once `c(6n^2+2) ≤ 4n^3`. That is true for all
`n ≥ nb` whenever `6c + 1 ≤ 4nb` and `2c ≤ nb^2` (`big_of`). Below `nb`, finitely many `n` are checked
with the criterion. Result: `a(n) = ⌊4n^3/c⌋` for `n ≥ n1`:

| entry | c | closed form from | closed form fails at (n < 3000) |
|---|---|---|---|
| A184538 | 3 | 3 | 1, 2 |
| A184628 | 4 | 2 (so a(n) = n³) | 1 |
| A184629 | 5 | 7 | 1, 2, 3, 6 |
| A184630 | 6 | 5 | 1, 2, 4 |
| A184631 | 7 | 3 | 1, 2 |
| A184632 | 8 | 2 | 1 |
| A184633 | 9 | 3 | 1, 2 |

**c = n** (A184635): `q = 4n^2` gives `cq = 4n^3` and the second condition reduces to
`6n^2 + 2 ≤ 4n^3 + n`, true for `n ≥ 2`. So `a(n) = 4n^2` for `n ≥ 2`.
**c = 2n** (A184636): `q = 2n^2`, reduces to `6n^2 + 2 ≤ 4n^3 + 2n`: `a(n) = 2n^2` for `n ≥ 2`.

## 3. The recurrences (Lean: `recur4`)

If `a(n) = ⌊4n^3/c⌋` for `n ≥ N` and `c | 4((m+p)^3 − m^3)` for every `m` (write it `c·t(m)`), then
`a(m+p) − a(m) = t(m)`, a quadratic polynomial in `m`. Its third difference vanishes, so
`(1 − E⁻¹)^3 (1 − E⁻ᵖ) a = 0`, valid from `n = N + p + 3`. The period `p`:

| entry | c | p | t(m) | operator | holds from | stated | fails at |
|---|---|---|---|---|---|---|---|
| A184538 | 3 | 3 | 12m²+36m+36 | (1−x)⁴(1+x+x²) | 9 | none (g.f. ⇒ 9) | 7, 8 |
| A184628 | 4 | 1 | 3m²+3m+1 | (1−x)⁴ | 6 | n ≥ 6 | 5 |
| A184629 | 5 | 5 | 12m²+60m+100 | (1−x)³(1−x⁵) | 15 | n ≥ 15 | 10, 12, 13, 14 |
| A184630 | 6 | 3 | 6m²+18m+18 | (1−x)⁴(1+x+x²) | 11 | n ≥ 11 | 7, 8, 9, 10 |
| A184631 | 7 | 7 | 12m²+84m+196 | (1−x)³(1−x⁷) | 13 | n ≥ 13 | 11, 12 |
| A184632 | 8 | 2 | 3m²+6m+4 | (1−x)⁴(1+x) | 7 | n ≥ 7 | 6 |
| A184633 | 9 | 3 | 4m²+12m+12 | (1−x)⁴(1+x+x²) | 9 | n ≥ 9 | 7, 8 |

Every stated start index is exactly where the proof starts. "Fails at" lists the `n` below it where
every term is defined and the recurrence is false (python, `py/rec.py`); the Lean file proves the
statements as stated.

**A184630 closed form.** `3⌊4n^3/6⌋ = 2n^3 − ((2n^3) mod 3)` and `2n^3 ≡ 2n (mod 3)`, so
`a(n) = (2n^3 − 1 + A049347(n))/3` for `n ≥ 5` (A049347 = period 3: 1, −1, 0).

**A184635, A184636.** `4n^2` and `2n^2` are quadratics, so `(1−x)^3` kills them from `n = 2+3 = 5`
(both fail at `n = 4`, since `a(1)` is 5 and 3, not 4 and 2).

## 4. A184534 (k = 3, c = 4)

`(nq+1)^3 − (4+n^3)q^3 = q^2(3n − 4q) + 3nq + 1`. With `q = ⌊3n^2/4⌋` the same argument gives
`a(n) = ⌊3n^2/4⌋` for `n ≥ 4` (fails at `n = 1, 3`). Then `a(m+2) = a(m) + 3m + 3`, so
`(1−x)^2(1−x^2) = 1 − 2x + 2x^3 − x^4` annihilates `a` from `n = 4 + 2 + 2 = 8`:

* FORMULA `a(n) = 2a(n−1) − 2a(n−3) + a(n−4)`: true for `n ≥ 8`; **false** at `n = 5, 6, 7` (the
  entry gives no start, offset is 1, so it is claimed from `n = 5`).
* Barker's `a(n) = 3(1 − (−1)^n + 4n + 2n^2)/8 for n>2`: **false** for every `n > 2` (e.g. 12 ≠ 7 at
  `n = 3`); it equals `⌊3(n+1)^2/4⌋ = a(n+1)` for every `n ≥ 3`, an index slip.
* Barker's g.f. `x(x^6−2x^5+x^4−x^2−x−1)/((x−1)^3(x+1))`: true (numerator degree 7, so it is the
  recurrence from `n = 8` plus the seven initial values; checked to n = 60 by series expansion).

## 5. The g.f. lines (paper only)

A184534, A184538, A184628 and A184633 also carry Colin Barker's "Empirical G.f." A g.f. `P/Q` with
`Q(0) = ±1` is equivalent to: the recurrence with characteristic polynomial `Q` for `n > deg P`, plus
the values `a(1..deg P)`. Here `deg P` is 7, 8, 5, 8 and `Q` is exactly the operator above, so each g.f.
follows from the proved recurrence (start 8, 9, 6, 9 = deg P + 1) and finitely many values. Series
expansion matches the data to n = 60 (`py/` check). These four lines are **not** in Lean.
