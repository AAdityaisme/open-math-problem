/-
  Mehiri, "The Parity-Constrained Four-Peg Tower of Hanoi Problem and Its State Graph",
  arXiv:2510.22361v2 / Theor. Comput. Sci. 1088 (2026) 116283.

  The explicit integer sequences of the paper (candidate values, Proposition 1; the four-peg
  Frame-Stewart numbers, equation (2)) and the auxiliary "anchor system" (10.3) and bound (10.4)
  of proof.md, Section 10.  Pure arithmetic; no puzzle here.
-/
import Mathlib

namespace Mehiri

/-- `h3 k = 2^k - 1`, the classical three-peg optimum (paper, equation (1)). -/
def h3 (k : ℕ) : ℕ := 2 ^ k - 1

/-! Candidate move counts, Proposition 1 of the paper, equations (3)-(6), with
`a0=b0=c0=d0=0`, `a1=b1=c1=d1=1`.  For `n = m + 2` we have `⌊(n-1)/2⌋ = (m+1)/2` and
`⌊(n-2)/2⌋ = m/2`. -/
mutual
/-- `b n`: candidate value for objective (b), equation (4). -/
def b : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m + 2 => if (m + 2) % 2 = 0 then c (m + 1) + h3 ((m + 1) / 2) + 1
             else d (m + 1) + h3 ((m + 1) / 2) + 1
/-- `c n`: candidate value for objective (c), equation (5). -/
def c : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m + 2 => if (m + 2) % 2 = 0 then b (m + 1) + h3 ((m + 1) / 2) + 1
             else b m + 2 * h3 ((m + 1) / 2) + h3 (m / 2) + 2
/-- `d n`: candidate value for objective (d), equation (6). -/
def d : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m + 2 => if (m + 2) % 2 = 0 then b m + 3 * h3 (m / 2) + 2
             else b (m + 1) + h3 ((m + 1) / 2) + 1
end

/-- `a n`: candidate value for objective (a), equation (3): `a n = 2 b (n-1) + 1`, `a 0 = 0`. -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * b n + 1

/-- Four-peg Frame–Stewart numbers, paper equation (2):
`h4 0 = 0`, `h4 n = min { 2 h4 k + h3 (n - k) | 0 ≤ k ≤ n - 1 }`. -/
def h4 : ℕ → ℕ
  | 0 => 0
  | n + 1 => (Finset.range (n + 1)).attach.inf' (by simp)
      (fun k => 2 * h4 k.1 + h3 (n + 1 - k.1))
decreasing_by
  have := Finset.mem_range.mp k.2
  omega

example : (List.range 15).map a = [0, 1, 3, 5, 9, 15, 23, 35, 53, 77, 113, 163, 235, 335, 481] := by decide
example : (List.range 15).map b = [0, 1, 2, 4, 7, 11, 17, 26, 38, 56, 81, 117, 167, 240, 340] := by decide
example : (List.range 15).map c = [0, 1, 2, 5, 6, 13, 15, 30, 34, 65, 72, 135, 149, 276, 304] := by decide
example : (List.range 15).map d = [0, 1, 2, 4, 7, 11, 18, 25, 40, 54, 85, 113, 176, 231, 358] := by decide
-- Table 1 of the paper (the h4 row is checked in ThmE.lean)

/-! ## The anchor system (10.3) of proof.md, Section 10.2

`U_1 = W_1 = Y_1 = Z_1 = 1`, `β_0 = 0`, `β_1 = 1`, and for `m ≥ 2`, with
`x = 2^(⌊m/2⌋-1)`, `y = 2^⌊(m-1)/2⌋`:
```
U_m = 1 + min(U + 2x - 1, W + x - 1, Y + x - 1, Z + x)
Y_m = y + 1 + min(U + 2x - 1, W + x, Y + x, Z + x)
W_m = β + 2x
Z_m = β + y + 2x
β_m = min(y + min(U + x - 1, W + 2x - 1, Y + x, Z + x - 1), β + 2y)
```
(all of `U, W, Y, Z, β` on the right taken at level `m - 1`).  At level `m = k + 2` we have
`⌊m/2⌋ - 1 = k/2` and `⌊(m-1)/2⌋ = (k+1)/2`.  The values at level 0 other than `β_0` are unused. -/
structure Anc where
  U : ℕ
  W : ℕ
  Y : ℕ
  Z : ℕ
  β : ℕ
deriving DecidableEq, Repr

def anc : ℕ → Anc
  | 0 => ⟨0, 0, 0, 0, 0⟩
  | 1 => ⟨1, 1, 1, 1, 1⟩
  | k + 2 =>
    let s := anc (k + 1)
    let x := 2 ^ (k / 2)
    let y := 2 ^ ((k + 1) / 2)
    ⟨1 + min (min (s.U + 2 * x - 1) (s.W + x - 1)) (min (s.Y + x - 1) (s.Z + x)),
     s.β + 2 * x,
     y + 1 + min (min (s.U + 2 * x - 1) (s.W + x)) (min (s.Y + x) (s.Z + x)),
     s.β + y + 2 * x,
     min (y + min (min (s.U + x - 1) (s.W + 2 * x - 1)) (min (s.Y + x) (s.Z + x - 1)))
         (s.β + 2 * y)⟩

/-- `β_m` of (10.3). -/
def beta (m : ℕ) : ℕ := (anc m).β

/-- The right-hand side of (10.4), at level `m` (= `n - 1`), with `X = 2^(⌈m/2⌉-1)`:
`1 + 2^⌊m/2⌋ + min(U+Z, U+Y+1, 2U+X-1, U+W+X, 2W+1, W+Y+X, W+Z+X, 2Y+X, Y+Z+X, 2Z+X-1)`. -/
def detAlb (m : ℕ) : ℕ :=
  let s := anc m
  let X := 2 ^ ((m + 1) / 2 - 1)
  1 + 2 ^ (m / 2) +
    min (min (min (s.U + s.Z) (s.U + s.Y + 1)) (min (2 * s.U + X - 1) (s.U + s.W + X)))
      (min (min (2 * s.W + 1) (s.W + s.Y + X))
        (min (min (s.W + s.Z + X) (2 * s.Y + X)) (min (s.Y + s.Z + X) (2 * s.Z + X - 1))))

-- β_m = b_m for m ≤ 9 (proof.md, after Proposition 10.1)
example : (List.range 10).map beta = (List.range 10).map b := by decide

end Mehiri
