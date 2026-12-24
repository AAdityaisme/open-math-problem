/-
  The parity-constrained four-peg Tower of Hanoi (Mehiri, arXiv:2510.22361v2, Section 2),
  the four objectives (a)-(d), the true optima A_n, B_n, C_n, D_n (shortest-path distances in the
  state graph), and Conjectures 1, 2, 3 of the paper.  See faithfulness.md.
-/
import Mehiri.Puzzle
import Mehiri.Seqs

namespace Mehiri

/-- The four pegs: neutral `N1`, `N2`; `E` (even discs only); `O` (odd discs only). -/
inductive Peg
  | N1
  | E
  | O
  | N2
  deriving DecidableEq, Repr

/-- The allowed parity peg `p(d)` of disc `d`: `O` if `d` is odd, `E` if `d` is even. -/
def parPeg (L : ℕ) : Peg := if L % 2 = 1 then .O else .E

/-- Parity rule: disc `L` may be on `N1`, `N2`, and on its parity peg only. -/
def allowed : ℕ → Peg → Prop
  | _, .N1 => True
  | _, .N2 => True
  | L, .O => L % 2 = 1
  | L, .E => L % 2 = 0

/-- The state in which disc `L` is on peg `f L` (`n` discs, largest first). -/
def mk (f : ℕ → Peg) : ℕ → List Peg
  | 0 => []
  | n + 1 => f (n + 1) :: mk f n

/-- Initial state `([n], ∅, ∅, ∅)`: all discs on `N1`. -/
def start (n : ℕ) : List Peg := mk (fun _ => .N1) n
/-- Target of (a): all discs on `N2`. -/
def tgtA (n : ℕ) : List Peg := mk (fun _ => .N2) n
/-- Target of (b): even discs on `E`, odd discs on `O`. -/
def sep (n : ℕ) : List Peg := mk parPeg n
/-- Target of (c): odd discs on `O`, even discs on `N2`. -/
def tgtC (n : ℕ) : List Peg := mk (fun L => if L % 2 = 1 then .O else .N2) n
/-- Target of (d): odd discs on `N2`, even discs on `E`. -/
def tgtD (n : ℕ) : List Peg := mk (fun L => if L % 2 = 1 then .N2 else .E) n

/-- True optimum of (a): least number of legal moves from `start n` to `tgtA n`. -/
noncomputable def A (n : ℕ) : ℕ := dist allowed (start n) (tgtA n)
/-- True optimum of (b). -/
noncomputable def B (n : ℕ) : ℕ := dist allowed (start n) (sep n)
/-- True optimum of (c). -/
noncomputable def C (n : ℕ) : ℕ := dist allowed (start n) (tgtC n)
/-- True optimum of (d). -/
noncomputable def D (n : ℕ) : ℕ := dist allowed (start n) (tgtD n)

/-- **Conjecture 1** (largest-disc one-move property): in every optimal solution of (a)-(d) disc
`n` moves exactly once, and that move is `N1 → N2` for (a), `N1 → p(n)` for (b), `N1 → N2`
(n even) / `N1 → O` (n odd) for (c), `N1 → N2` (n odd) / `N1 → E` (n even) for (d).
`π.topMoves` is the list of moves `(from, to)` of disc `n` along `π`. -/
def Conjecture1 : Prop :=
  ∀ n, 1 ≤ n →
    (∀ π : Path allowed (start n) (tgtA n), π.length = A n → π.topMoves = [(.N1, .N2)]) ∧
    (∀ π : Path allowed (start n) (sep n), π.length = B n → π.topMoves = [(.N1, parPeg n)]) ∧
    (∀ π : Path allowed (start n) (tgtC n), π.length = C n →
      π.topMoves = [(.N1, if n % 2 = 0 then .N2 else .O)]) ∧
    (∀ π : Path allowed (start n) (tgtD n), π.length = D n →
      π.topMoves = [(.N1, if n % 2 = 1 then .N2 else .E)])

/-- **Conjecture 2** (main optimality conjecture). -/
def Conjecture2 : Prop := ∀ n, A n = a n ∧ B n = b n ∧ C n = c n ∧ D n = d n

/-- **Conjecture 3**: `min{b_n, c_n, d_n} ≥ h4_n` for all `n ≥ 7`. -/
def Conjecture3 : Prop := ∀ n, 7 ≤ n → h4 n ≤ min (b n) (min (c n) (d n))

end Mehiri
