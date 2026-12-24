# Referee Report: OEIS A056744 (Shortest Binary Superstring)

Reviewed files in `/Users/aadi/.t3/projects/open-math-problem/conjectures/shortest-binary-superstring/`:
- `RESULT.md`
- `PROOF.md`
- `ShortestBinarySuperstring.lean` (SHA-256 `fb4dbc5a21bf96a2b6bb10daafed07b8c38d0cf5aa3ea47be822ab4816375e5a`, matching `lean-full.log`)
- `lean-full.log`

Primary sources checked: `https://oeis.org/A056744` (rev #76, Jun 21 2021), Schoenfield's linked file `a056744_10.txt`, Davis Smith's linked proof `a056744_8.txt`, and related OEIS entries `A175808`, `A175809`, `A035239`.

---

## 1. Lean Definitions and Theorem Statements vs OEIS

### Core definitions
- **OEIS A056744**: "`a(n)` is the smallest number which when written in binary contains as substrings the binary expansions of `1..n`." Offset `1,2` (domain $n \ge 1$; values $1, 2, 6, 12, 44, 44, 92, 184, \dots$).
- **`Covers n N`** (`ShortestBinarySuperstring.lean:21`): `∀ m, 1 ≤ m → m ≤ n → Nat.digits 2 m <:+: Nat.digits 2 N`.
  - Exact match. For $m \ge 1$, `Nat.digits 2 m` is the little-endian (LSB-first) standard binary expansion without leading zeros. Reversing both lists preserves contiguous sublist containment (`<:+:`). For $n \ge 1$, `N = 0` is excluded since `Nat.digits 2 0 = []` cannot contain `[1]`.
- **`a n`** (`ShortestBinarySuperstring.lean:24`): `sInf {N | Covers n N}`.
  - Exact match: least as a natural number (not merely shortest bit-length). Nonemptiness of `{N | Covers n N}` is proved in `exists_covers` (line 348), so `sInf` on `ℕ` is the true minimum.
- **`ones N`** (`ShortestBinarySuperstring.lean:27`): `(Nat.digits 2 N).count 1`. Exact match.

### Theorem statements vs OEIS and doc-comments
1. **C1 — `smith_pred`** (line 3196):
   `theorem smith_pred (k : ℕ) (hk : 1 ≤ k) : a (2 ^ k - 1) = 2 * a (2 ^ k - 2) + 2 ^ (k - 1)`
   - Matches Davis Smith's May 09 2021 conjecture on OEIS A056744 (`a(2^k - 1) = 2*a(2^k - 2) + 2^(k - 1)`) and its doc-comment for all $k \ge 2$ (where $2^k - 2 \ge 1$ lies inside OEIS's offset-1 domain).
   - At $k = 1$, it additionally asserts `a 1 = 2 * a 0 + 1`, which holds in Lean because `Covers 0 0` is vacuously true (`a 0 = 0`, `a 1 = 1`). `RESULT.md` flags this offset nuance transparently.
2. **C2 — `smith_succ`** (line 2212):
   `theorem smith_succ (k : ℕ) : a (2 ^ k + 1) = 2 ^ (k + Nat.log 2 (a (2 ^ k))) + a (2 ^ k)`
   - Matches Davis Smith's May 09 2021 conjecture (`a(2^k + 1) = 2^(k + floor(log_2(a(2^k)))) + a(2^k)`) for all $k \ge 0$ (since $2^k \ge 1 \implies a(2^k) \ge 1$, `Nat.log 2` equals $\lfloor \log_2 \rfloor$).
   - Minor doc-comment note: line 2211 says "`a(2^k + 1)` is `a(2^k)` with `2^(k-1)` written in front" (echoing Smith's own "i.e." remark on OEIS), which is accurate for $k \ge 1$ but not literally at $k = 0$ ($a(1) = 1_2$, $a(2) = 10_2$). The formula itself holds for all $k \ge 0$.
3. **C3 — `schoenfield_ones`** (line 2289):
   `theorem schoenfield_ones (n : ℕ) (hn : 1 ≤ n) : ones (a n) = (n + 1) / 2 ↔ ∃ m, 3 ≤ m ∧ (2 : ℤ) ^ m - 7 ≤ n ∧ (n : ℤ) ≤ 2 ^ m + 6`
   - Exact match with Jon E. Schoenfield's Jun 03 2021 conjecture and `a056744_10.txt`. `1 ≤ n` matches OEIS offset 1; `(n + 1) / 2` in `ℕ` is $\lceil n/2 \rceil$; casting to `ℤ` avoids `ℕ`-subtraction truncation.
4. **C4 (partial) — `smith_prefix_succ`** (line 3205):
   `theorem smith_prefix_succ (k : ℕ) : Nat.digits 2 (2 ^ k + 1) <:+ Nat.digits 2 (a (2 ^ k + 1))`
   - Mathematically matches C4 at $n = 2^k + 1$ ($k \ge 0 \implies n \ge 2$, $\lfloor \log_2(n - 1) \rfloor = k$, and `<:+` on little-endian `Nat.digits 2` is MSB-first prefix).
   - **Attribution error in Lean doc-comment (and name)**: line 3203 calls this "Smith's prefix conjecture", whereas OEIS A056744 and `RESULT.md` line 15 correctly credit C4 to **Jon E. Schoenfield** (Jun 03 2021).

### Verification log & axioms
- `ShortestBinarySuperstring.lean` contains no `sorry`, custom `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `admit`.
- `lean-full.log` records exit 0 (Lean `v4.35.0-rc2`, warnings only), exact SHA-256 match with the file in this folder, and `#print axioms` shows only `[propext, Classical.choice, Quot.sound]` for all four theorems. Small cases $n \le 22$ in `tight_small` use `decide +kernel` (kernel reduction, no extra axiom).

---

## 2. Step-by-Step Audit of `PROOF.md`

### Section 0 (Setup)
- **Sound.** $S(n) = \{\lfloor n/2 \rfloor + 1, \dots, n\}$ is prefix-free of size $\lceil n/2 \rceil$, and every $m \in [1, n]$ doubles into $S(n)$. Assigning each $c \in S(n)$ to a tail $t(c)$ starting with $c$ is injective, giving $\text{ones}(N) \ge \lceil n/2 \rceil$. Since $\text{gap}(R) \ge \text{gap}(c)$ whenever $c \preceq R$ (equality if $\text{bord}(c) \ne 0$, inequality if $c = 2^s$) and every unassigned tail has $\text{gap}(R) \ge 1$, the length bound $|N| \ge \sum_{c \in S(n)} \text{gap}(c) + (\text{ones}(N) - \lceil n/2 \rceil)$ holds. Existence of a tight cover forces $a(n)$ to be tight with $\text{ones}(a(n)) = \lceil n/2 \rceil$.

### Section 1 (C3, "only if")
- **Sound.**
  - The pigeonhole lemma at $v \ne 0$ is valid: for $c \in X$, $\text{bord}(t(c))$ is a nonzero tail starting with $v$, distinct for distinct $c$ because every nonzero tail has a unique immediate predecessor tail; for $d \in Y$, $t(d)$ is incomparable with $v$ and thus disjoint from $\{\text{bord}(t(c)) : c \in X\}$.
  - Outside $\bigcup_{m \ge 3} [2^m - 7, 2^m + 6]$ (which covers $[1, 22]$ via $m = 3, 4$), $n = 4Q + r$ has $7 \le r \le 4Q - 8$, forcing $Q = 2^k \ge 4$ (`PROOF.md` writes $Q \ge 2$, which is vacuously harmless since $7 \le 4Q - 8$ excludes $Q = 2$).
  - Case $7 \le r < 2Q$, $v = 11_2$: code words starting with `11` lie in $[3Q, 4Q)$ (at most $Q$), while the $Q - 1$ choices of $2Q + m$ or $4Q + 2m$ (for $m < 2Q$ starting with `11`) together with odd $4Q + 3, 4Q + 7 \in S(n)$ give $Q + 1$ distinct members of $S(n)$ whose borders start with `11`.
  - Case $2Q \le r \le 4Q - 8$, $v = Q - 1 = 1^k$: at most 4 code words start with $v$ (at the boundary $r = 4Q - 8$, $4Q - 4 \notin S(n)$ is replaced by $8Q - 8 \in S(n)$; Lean handles this explicitly in `many_ones_high`), while $\{4Q-1, 4Q-2, 6Q-2, 6Q-1, 5Q-1\} \subseteq S(n)$ gives 5 distinct words whose borders start with $v$.

### Section 2 (C3, "if")
- **Sound in substance, with one off-by-one typo in `PROOF.md`:**
  - **Typo (`PROOF.md:33`)**: "`rot(y)` be `y 1 0…0` padded to `K` bits. ... For `n = 2^(K+1) - 1` and `2^(K+1) - 2`, `σ(c) = rot(bord c)`." Elements of $S(2^{K+1} - 1) = \{2^K, \dots, 2^{K+1} - 1\}$ have **$K + 1$ bits**, not $K$ bits (Lean correctly uses `rot (K + 1)` in `tight_near`/`tight_pow`, and `rot (j + 4 + 1)` in `fam`).
  - The cycle-merging argument is valid: looseness of $v$ is equivalent to $|\{c : v \preceq \text{bord}(c)\}| < |\{w \in S(n) : v \preceq w\}|$ and therefore invariant under swaps. For a loose $v = \text{bord}(d) \ne 0$, a witness $c$ has $\text{bord}(c) \prec v$ and admits a valid swap with $d$. For a non-loose $v = \text{bord}(d)$ that is harmless via $e$ with $\text{bord}(e) = v$, strong induction on $|\text{bord}(\sigma^{-1}(e))|$ places $\sigma^{-1}(e)$, hence $e$, in $z$'s cycle, and swapping $(e, d)$ joins $d$ (verified in Lean `build`, lines 839–907).
  - All five exception tables for $32P + \{2, 4, 6\}$ and $32P - \{4, 6\}$ match `fp2`, `fp4`, `fp6`, `fm4`, `fm6` in Lean entry-for-entry, and the odd-$n$ reduction ($n = 2i - 1$ for $i$ not a power of 2) plus $n \le 22$ covers every integer in $\bigcup_{m \ge 3}[2^m - 7, 2^m + 6]$.

### Section 3 (C2)
- **Sound.** For $k \ge 2$, $n = 2^k$, $A = a(n)$ is tight by Section 2 (`tight_pow`), and $N_0 = 2^{k + \lfloor \log_2 A \rfloor} + A$ prepends `10^(k-1)` to $A$, covering $1 \dots n + 1$ with length $k + |A| = \sum_{S(n+1)} \text{gap}(c)$ (since $\text{gap}(n + 1) = k$). Thus $B = a(n+1) \le N_0$ is tight with no spare 1-bits, and its first code word $c \in S(n+1)$ cannot recur in $\text{bord}(B)$:
  - $c < n$: $2^{k-1} + 1 \le c < 2^k$ forces $B \ge (2^{k-1} + 1) 2^{|A|} = 2^{k + \lfloor \log_2 A \rfloor} + 2^{|A|} > N_0$, contradiction.
  - $c = n$: the final tail of $\text{bord}(B)$ is $10\dots 0$, forcing another power of 2 in $S(n+1) \setminus \{n\}$, impossible.
  - $c = n + 1$: $\text{bord}(B)$ covers $1 \dots n$, so $\text{bord}(B) \ge A$ and $B \ge N_0$.

### Section 4 (C1 — detailed audit)
The proof (and its Lean formalization in `tail_walk`, `shape`, `shape_a`, `smith_pred_big`) is **mathematically sound**, with **one typographical error** and several compressed steps in `PROOF.md`:

1. **"Every edge once."**
   - Valid. For $n = k - 1 \ge 1$ and $M = 2^n$, $\sum_{c \in S(2M - 1)} \text{gap}(c) = 2M - 1$ and $\sum_{c \in S(2M - 2)} \text{gap}(c) = 2M - 2$. By tightness, every $(n+1)$-bit window starting with `1` is a code word in $S(m)$ occurring once (for $2M - 2$, the loop $2M - 1 = 1^{n+1}$ is forbidden).
   - Downward induction on $c < M$ ($c \ge 1$) shows every nonzero edge $c$ is used: if $c$ were unused, both $2c$ and $2c + 1$ would enter state $c$ via the leading-1 edge $c + M$, violating uniqueness of $c + M$; in the boundary case $e = 1, c = M - 1$, edge $2c = 2M - 2$ still enters $M - 1$ via the forbidden loop $c + M = 2M - 1$, immediate contradiction. Counting $L = 2M - 1 - e$ steps over $2M - 1 - e$ nonzero allowed edges shows each is used exactly once and $(0, 0)$ is never used. (Lean: `all`, `himg`, `hinj`, `no00`.)
2. **"Exchange."**
   - Valid. Writing the bit list as $A X Y Z W$ with $X = [t_1, t_2)$ starting with `1` and $Z = [t_3, t_4)$ starting with `0`, states match at the four cut points, so $A Z Y X W$ preserves all $(n+1)$-bit windows and is strictly smaller numerically (even if $A = []$, where a leading `0` only makes the number smaller). (Lean: `swap_win`, `V_lt_V`, `ex`.)
3. **"Walk lemma."**
   - **Typo (`PROOF.md:63`)**: "`the expected ones 1^{n-x}0^x-type states (state M - 2^{n-x} at x steps from the end, x ≤ i)`". The formula $M - 2^{n-x}$ is correct and matches Lean (`2^n - 2^(n-i)`), but its binary expansion is **$1^x 0^{n-x}$** ($x$ ones then $n - x$ zeros: $0^n$ at $x = 0$, $1^n$ at $x = n$), **not** $1^{n-x} 0^x$.
   - Every step of the contradiction is valid and verified in Lean (`tail_walk`, lines 2319–2527), though `PROOF.md` compresses five steps worth noting:
     - *Base $x = 0$*: edge $(10^{n-1}, 0)$ enters state $0^n$; since $0^n$ only leaves via $(0^n, 1)$ once (at $t = 0$), entering $0^n$ must occur at $t = L$.
     - *$i = 0$ excluded*: at $i = 0$, $m = n - 1$, $c = 2^{n-1} - 2^{n-1} = 0$ would leave via `0`, impossible since $(0,0)$ is unused.
     - *Two subcases in the exchange step*: let $T$ be the unique time $u = M - 2^m$ uses its $0$-edge (so $\text{nd}(T+1) = 2^n - 2^{m+1} = \text{nd}(F)$ and $T + 1 < F$ because $2^{m+1}$ divides every state at $\ge F$ but not $u$), and let $T_1 \le T$ be the first visit to $u$. If a state $p$ of form $(\dots 0 1^i 0^j)$ ($0 \le j \le m$) is met at $t < T_1$ and uses its $0$-edge at $s \ge T_1$, then $s \notin \{T_1, T\}$ and $s < F$ (since $2^{m+1} \nmid p$); if $T_1 < s < T$ exchange on $(t, T_1, s, T)$ via $u$, and if $T < s < F$ exchange on $(t, T + 1, s, F)$ via $2^n - 2^{m+1}$.
     - *Base $j = 0$ before $T_1$*: stepping back $m$ steps from $T_1$ (where state is $1^{i+1} 0^m$) hits a state ending in $1^{i+1}$; the step immediately preceding the *first* visit to a state ending in $1^{i+1}$ has time $< T_1$ and ends in $0 1^i$.
     - *Staying $< T_1$ along $j \to j + 1$*: if $s < T_1$ uses a $0$-edge from $(\dots 0 1^i 0^j)$, then $s + 1 \ne T_1$ because $u = 1^{i+1} 0^m$ never ends in $0 1^i 0^{j+1}$ ($j + 1 \le m$). At $j = m$, the state is $c = 0 1^i 0^m$ itself, so $c$ uses its $0$-edge at some $s < T_1 < E = L - (i + 1)$, contradicting edge-uniqueness.
4. **"Insert or delete a 1."**
   - Valid. For $2M - 2$, the walk lemma at $x = n$ gives state $1^n$ at $L - n$ followed by $0^n$, so inserting `1` before $0^n$ produces $2 a(2M - 2) + M$ and adds window $1^{n+1}$, giving $a(2M - 1) \le 2 a(2M - 2) + M$.
   - For $2M - 1$, the unique loop $(1^n, 1)$ at time $t$ leaves state $1^n$ at $t + 1$, forcing $(1^n, 0)$ at $t + 1$; by uniqueness of $(1^n, 0)$ and the walk lemma at $x = n, n - 1$, $t + 1 = L - n$, so the word ends in $1^{n+1} 0^n$. Deleting that `1` loses only $1^{n+1}$, giving $a(2M - 2) \le (a(2M - 1) - M)/2$. Together, equality holds.

---

## 3. Literature & Prior-Proof Search

Searched across:
- **OEIS A056744** (entry, history through rev #76 Jun 2021, `a056744_10.txt`, `a056744_8.txt`): C1–C4 remain open conjectures. Davis Smith's linked proof (`a056744_8.txt`) proves only $a(n) \equiv 2^{\lfloor \log_2 n \rfloor} \pmod{2^{\lfloor \log_2 n \rfloor + 1}}$ (yielding $a(2^k) = 2 a(2^k - 1)$), not C1–C4.
- **OEIS A175808, A175809 & Left to Solve** (`oneski_left-to-solve-dossiers/dossiers/oeis-a175809.md`): the verified A175809 proof establishes *counts* of shortest superstrings near $2^n$ (Scheuerle's conjectures), not the numerically least superstring (C1, C2) or the $\lceil n/2 \rceil$-ones characterization (C3).
- **FlareZ123/sniper** (`/Users/aadi/code/conjectures-scratch/peers-shared/FlareZ123_sniper`): `rg` found no relevant entry (only an accidental digit substring `056744` inside a long rational interval).
- **Google Scholar / Web / MathOverflow / SeqFan archives / OpenAlex (incl. Zenodo)**: queried `"A056744"`, `"A175808"`, `"A175809"`, `"shortest binary superstring"`, `"binary expansions of 1..n"`, `"2^m - 7" "2^m + 6"`, `"Davis Smith" "A056744"`, `"Jon E. Schoenfield" "A056744"`, and `"lexicographically least" "de Bruijn"`. No published proof of C1, C2, or C3 was found.

**Classical remark on C1 (Ford sequence):** Tight covers of $1 \dots 2^k - 1$ (length $2^k - 1$, ending in $0^{k-1}$) are in order-preserving bijection with cyclic binary de Bruijn sequences of order $k$ starting with $0^k$ (strip leading $0^k$, append $0^{k-1}$). Hence $a(2^k - 1)$ is literally the **Ford sequence** (Martin 1934; Fredricksen–Maiorana 1978), which is classically known to end with $1^k$. Moreover, once $F = a(2^k - 1)$ is known to end with $1^k 0^{k-1}$, C1 follows in a few lines without a separate exchange argument for $2^k - 2$: deleting one `1` gives a tight cover $f$ of $1 \dots 2^k - 2$ whose unique $1^{k-1}$ is at the end ($1^{k-1} 0^{k-1}$); for any smaller tight cover $u < f$, at the first differing bit $p$ ($u[p] = 0 < 1 = f[p]$), $1^{k-1}$ cannot end before $p$ in $f$ (only zeros follow it), so $1^{k-1}$ cannot end at or before $p$ in $u$, and inserting `1` after $u$'s unique $1^{k-1}$ preserves bits $0 \dots p$ and gives a cover $u' < F$ of $1 \dots 2^k - 1$, contradiction. This does not mean C1 was previously published for A056744, and the present Lean proof is completely self-contained from first principles, but it is worth noting for context.

---

## 4. Ratings and Verdict

### Individual ratings
- **C1 (`smith_pred`) — substantive** (borderline/contextual caveat: the self-contained Lean proof establishes the extremal tail structure of the least de Bruijn / punctured de Bruijn walk from scratch via an exchange argument; however, if one cites the classical Martin 1934 / Fredricksen–Maiorana 1978 Ford-sequence theorem for $a(2^k - 1)$, the remaining step to C1 is short).
- **C2 (`smith_succ`) — light** (clean ~10-line leading-word case split once tightness at $2^k$ is available).
- **C3 (`schoenfield_ones`) — substantive** ("only if" is light, but "if" is a genuine combinatorial construction: general swap-invariant cycle-merging with harmless non-loose borders plus explicit parametrized successor maps covering all 14-wide windows $[2^m - 7, 2^m + 6]$).

### Verdict: **FIX**

All four Lean theorems are mathematically sound, match OEIS A056744 accurately, and verify cleanly with standard axioms; no mathematical flaw or proof rewrite is needed. Fix the following minor text/comment defects before finalizing:

1. **`PROOF.md` line 33**: Change `padded to K bits` to `padded to K + 1 bits` (or re-index $n = 2^K - 1, 2^K - 2, 2^K$) to match $S(2^{K+1} - 1)$ and Lean's `rot (K + 1)`.
2. **`PROOF.md` line 63**: Change `1^{n-x}0^x-type states` to `1^x 0^{n-x}-type states` to match the formula `M - 2^{n-x}` and Lean's `tail_walk`. (Optionally also spell out the $j = 0$ existence step and the two subcases of the exchange step in Section 4 so `PROOF.md` is self-contained without consulting Lean.)
3. **`ShortestBinarySuperstring.lean` line 3203**: Fix the doc-comment attribution from `Smith's prefix conjecture` to `Schoenfield's prefix conjecture` (matching OEIS A056744 and `RESULT.md`). Note that editing the `.lean` file will change its SHA-256 relative to `lean-full.log`, so re-verify or keep the comment fix paired with a fresh log if edited.
