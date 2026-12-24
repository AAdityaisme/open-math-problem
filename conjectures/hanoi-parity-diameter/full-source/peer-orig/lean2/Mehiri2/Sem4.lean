/-
  Semantics of the step on the four-peg puzzle: nodes, summaries, E-tables, tables of a level.
  States are `List Peg` (largest disc first); the digit of a disc is `pf` of its peg (0 = N1, 1 = its parity peg,
  2 = N2).  Class `X` = discs whose label is `≡ X (mod 2)`.
-/
import Mehiri2.Walk3
import Mehiri2.CompStep
import Mehiri.Defs
import Mehiri.Parity

namespace Mehiri

variable {V : Type}

/-- class projection: digits of the discs with label `≡ X (mod 2)`, largest first -/
def prX (X : ℕ) (z : List Peg) : List (Fin 3) := proj (fun L => L % 2 = X) pf z

/-- number of class-`X` discs among `1..l` -/
def ndc (X l : ℕ) : ℕ := cnt (fun L => L % 2 = X) l

/-- gate set `G(X, j)` read on a state (or a low part): class `X` is the tower on `j`, the other class
avoids peg `2 - j` (Corollary 2.2) -/
def InG (X : ℕ) (j : Fin 3) (u : List Peg) : Prop :=
  prX X u = rep (prX X u).length j ∧ sw3 j ∉ prX (1 - X) u

def KindW : Kind → List Peg → Prop
  | .sep, u => prX 0 u = rep (prX 0 u).length 1 ∧ prX 1 u = rep (prX 1 u).length 1
  | .g X j, u => InG X j u

/-- the state `z` (of level `lo + N.dig.length`) matches the node `N` -/
def Match (lo : ℕ) (N : Node) (z : List Peg) : Prop :=
  z.length = lo + N.dig.length ∧ (z.take N.dig.length).map pf = N.dig ∧ KindW N.kind (z.drop N.dig.length)

/-- semantics of a summary of a class walk `u → v` with end pieces of total length `L` -/
def SemS : Summ → List (Fin 3) → List (Fin 3) → ℕ → Prop
  | .op es, u, v, L => EW u es v L
  | .cl pre a b post, u, v, L =>
      ∃ L1 L2, L = L1 + L2 ∧ EW u pre (rep u.length a) L1 ∧ EW (rep u.length b) post v L2

/-- soundness of a tower oracle by class, for the low parts (discs `≤ lo`) -/
def TcOK (ev : V → ℚ) (tcX : ℕ → Fin 3 → List Ev → Fin 3 → V) (lo : ℕ) : Prop :=
  ∀ X a es b L, X < 2 → EW (rep (ndc X lo) a) es (rep (ndc X lo) b) L → ev (tcX X a es b) ≤ L

/-- soundness of the E-tables of level `lo + w` (Lemma E3 with summaries) -/
def ESound (ev : V → ℚ) (lo w : ℕ) (look : Look V) : Prop :=
  ∀ (X Y : Node) (x y : List Peg) (D : ℕ), X.dig.length = w → Y.dig.length = w →
    Match lo X x → Match lo Y y → Valid allowed x → Reach allowed x y D →
    ∃ e ∈ look X Y, ∃ L0 L1, SemS e.1.1 (prX 0 (x.drop w)) (prX 0 (y.drop w)) L0 ∧
      SemS e.1.2 (prX 1 (x.drop w)) (prX 1 (y.drop w)) L1 ∧ ev e.2 + L0 + L1 ≤ D

/-! ## Tables of a level -/

/-- the target of objective (c) (`m` odd) or (d) (`m` even) -/
def tgtObj (m : ℕ) : List Peg := if m % 2 = 1 then tgtC m else tgtD m

/-- `Ψ`-claim: some anchor of condition `cond` bounds `D` at the low configuration `zl` -/
def PsiOK (ev : V → ℚ) (P : Prof V) (h : ℕ) (cond zl : List (Fin 3)) (D : ℕ) : Prop :=
  ∃ an ∈ P.get cond, ∃ L, EW (an.sh.cfg h) an.po zl L ∧ ev an.κ + L ≤ D

/-- the five claims of a table of level `m` (extraction.md 4.1) -/
structure TblOK (ev : V → ℚ) (m : ℕ) (T : Tbl V) : Prop where
  F : ∀ z D, Valid allowed z → z.length = m → InG (1 - m % 2) 2 z → Reach allowed (start m) z D →
    PsiOK ev T.F (ndc (m % 2) (loOf m))
      ((prX (m % 2) z).take (ndc (m % 2) m - ndc (m % 2) (loOf m))) (prX (m % 2) (z.drop (m - loOf m))) D
  SI : ∀ z D, Valid allowed z → z.length = m → InG (1 - m % 2) 2 z → Reach allowed (sep m) z D →
    PsiOK ev T.SI (ndc (m % 2) (loOf m))
      ((prX (m % 2) z).take (ndc (m % 2) m - ndc (m % 2) (loOf m))) (prX (m % 2) (z.drop (m - loOf m))) D
  SII : ∀ z D, Valid allowed z → z.length = m → InG (m % 2) 2 z → Reach allowed (sep m) z D →
    PsiOK ev T.SII (ndc (1 - m % 2) (m - 3))
      ((prX (1 - m % 2) z).take (ndc (1 - m % 2) m - ndc (1 - m % 2) (m - 3)))
      (prX (1 - m % 2) (z.drop (m - (m - 3)))) D
  β : ∀ D, Reach allowed (start m) (sep m) D → ev T.β ≤ D
  obj : ∀ D, Reach allowed (start m) (tgtObj m) D → ev T.obj ≤ D

/-- what the step needs about the numbers of level `m` -/
structure InstOK (I : Inst V) (ev : V → ℚ) (m : ℕ) : Prop where
  num : NumOK I.toNum ev
  tc : ∀ X off a es b L, X < 2 → 0 ≤ (ndc X (loOf m) : ℤ) + off →
    EW (rep ((ndc X (loOf m) : ℤ) + off).toNat a) es (rep ((ndc X (loOf m) : ℤ) + off).toNat b) L →
    ev (I.tc X off a es b) ≤ L
  td : ∀ X off, X < 2 → 0 ≤ (ndc X (loOf m) : ℤ) + off →
    (2 : ℚ) ^ ((ndc X (loOf m) : ℤ) + off).toNat - 1 ≤ ev (I.td X off)
  twoMu : ev I.twoMu = 2 ^ ndc (m % 2) (m - 1)
  hmin : ∀ X off, X < 2 → I.hmin X off ≤ (ndc X (loOf m) : ℤ) + off

end Mehiri
