/-
  The symbolic instance: values are forms (a·2^k + b·k + c)/5376 in k = ⌊m/2⌋, comparisons certified for k ≥ 7.
  The instance depends on the level only through its parity.
-/
import Mehiri2.Forms
import Mehiri2.DataSym

namespace Mehiri

/-- `n_X(lo) - k` for the parity `par` of the level (Lemma E4 of extraction.md) -/
def nOff (par X : ℕ) : ℤ := if par = 0 then -2 else (if X = 1 then -1 else -2)

def KS : ℕ := 7

def instS (par : ℕ) : Inst Form :=
  { NF KS with
    tc := fun X off a es b =>
      if 4 ≤ (KS : ℤ) + (nOff par X + off) ∧ -8 ≤ nOff par X + off then
        twLook (NF KS) (twForm (nOff par X + off)) a es b
      else (0, 0, 0)
    td := fun X off =>
      if -8 ≤ nOff par X + off then fsub (pow2F (nOff par X + off)) (0, 0, 5376)
      else (5376, 0, 0)
    twoMu := if par = 0 then (2688, 0, 0) else (5376, 0, 0)
    hmin := fun X off => (KS : ℤ) + nOff par X + off }

/-- a form in `k - 1` rewritten in `k` -/
def shiftF (f : Form) : Form := (f.1 / 2, f.2.1, f.2.2 - f.2.1)

def shiftAnch (a : Anch Form) : Anch Form := ⟨shiftF a.κ, a.sh, a.po⟩
def shiftProf (P : Prof Form) : Prof Form := P.map (fun e => (e.1, e.2.map shiftAnch))
def shiftTbl (T : Tbl Form) : Tbl Form :=
  ⟨shiftProf T.F, shiftProf T.SI, shiftProf T.SII, shiftF T.β, shiftF T.obj⟩

def tblSym (r : ℕ) : Tbl Form :=
  match r with
  | 0 => tblSym0 | 1 => tblSym1 | 2 => tblSym2 | 3 => tblSym3 | 4 => tblSym4 | _ => tblSym5

/-- the table of level `m - 1` as seen from a level `m ≡ r (mod 6)` (forms rewritten in `k = ⌊m/2⌋`) -/
def prevSym (r : ℕ) : Tbl Form :=
  if r % 2 = 0 then shiftTbl (tblSym ((r + 5) % 6)) else tblSym ((r + 5) % 6)

end Mehiri
