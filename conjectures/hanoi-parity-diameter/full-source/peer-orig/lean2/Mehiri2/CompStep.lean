/-
  The step of extraction.md Section 4 (branches (B1)-(B9), (βA), (obj)) and the check of Proposition E,
  generic over the value type.  Definitions only.
-/
import Mehiri2.Comp

namespace Mehiri

variable {V : Type}

/-- an anchor `(κ, a, po)` -/
structure Anch (V : Type) where
  κ : V
  sh : Shape
  po : List Ev

/-- a profile: condition (digits of the free discs above `m - 3`, largest first) ↦ anchors -/
abbrev Prof (V : Type) := List (List (Fin 3) × List (Anch V))

def Prof.get (P : Prof V) (c : List (Fin 3)) : List (Anch V) :=
  match P.find? (fun e => decide (e.1 = c)) with
  | some e => e.2
  | none => []

/-- a table of level `m` -/
structure Tbl (V : Type) where
  F : Prof V
  SI : Prof V
  SII : Prof V
  β : V
  obj : V

/-- everything the step needs about the numbers of level `m` -/
structure Inst (V : Type) extends Num V where
  /-- `tc X off a es b`: lower bound for walks between towers of height `n_X + off` (class `X`) -/
  tc : ℕ → ℤ → Fin 3 → List Ev → Fin 3 → V
  /-- `td X off`: upper bound for `2^(n_X + off) - 1` -/
  td : ℕ → ℤ → V
  /-- `2^μ`, μ = number of discs of the class of `m` below `m` -/
  twoMu : V
  /-- a lower bound for the height `n_X + off` -/
  hmin : ℕ → ℤ → ℤ

section Step
variable (I : Inst V)

/-- tower oracle by depth, for class `X` at context offset `off` -/
def Inst.orc (X : ℕ) (off : ℤ) : Orc V := fun d a es b => I.tc X (off - d) a es b

/-- lower bound for a walk between two shapes of class `X`, context height `n_X + off` -/
def Inst.fits (X : ℕ) (off : ℤ) (x y : Shape) : Bool :=
  decide ((x.top.length : ℤ) ≤ I.hmin X off) && decide ((y.top.length : ℤ) ≤ I.hmin X off)

def Inst.lb (X : ℕ) (off : ℤ) (x : Shape) (es : List Ev) (y : Shape) : V :=
  if !I.fits X off x y then I.zero else
  lbW I.toNum (I.orc X off) (x.top.length + y.top.length + 1) 0 x es y

/-- upper bound for `d3` between two shapes of class `X`, context height `n_X + off` -/
def Inst.ub (X : ℕ) (off : ℤ) (x y : Shape) : V :=
  ubD I.toNum (fun d => I.td X (off - d)) (x.top.length + y.top.length + 1) 0 x y

def Inst.tcX : ℕ → Fin 3 → List Ev → Fin 3 → V := fun X a es b => I.tc X 0 a es b

/-- levels: `lo = m - 4` (or `0`), window size `W = m - 1 - lo` -/
def loOf (m : ℕ) : ℕ := m - 4
def WOf (m : ℕ) : ℕ := m - 1 - loOf m

/-- free digits (with disc index) of a gate node of level `lo + dig.length` -/
def freeIdx (lo : ℕ) (N : Node) : List (ℕ × Fin 3) :=
  match N.kind with
  | .sep => []
  | .g X _ => ((List.range N.dig.length).reverse.zip N.dig).filterMap (fun e =>
      if (lo + e.1 + 1) % 2 = X then none else some (lo + e.1 + 1, e.2))

def condOf (lo : ℕ) (N : Node) : List (Fin 3) := (freeIdx lo N).map (·.2)

def Anch.mir (a : Anch V) : Anch V := ⟨a.κ, a.sh.mir, a.po.map Ev.mir⟩

def dropP0 : List Ev → List Ev
  | [] => []
  | e :: es => if e.p = 0 then dropP0 es else e :: es

/-- `striptail` of gen.py: merge repetitions, delete tail events on peg `0` (a sublist) -/
def stripTail (es : List Ev) : List Ev := (dropP0 (evNorm es).reverse).reverse

/-- keys of the reduction inside `finish` -/
inductive KeyA where
  | op (es : List Ev)
  | cl (pre : List Ev) (a : Fin 3)
deriving DecidableEq

inductive NB where
  | none
  | same
  | tw (b : Fin 3) (post : List Ev)
deriving DecidableEq

def keyACode : KeyA → ℕ
  | .op es => 2 * evsCode es
  | .cl pre a => 2 * (evsCode pre * 3 + a.val) + 1
def nbCode : NB → ℕ
  | .none => 0
  | .same => 1
  | .tw b post => 2 + b.val + 3 * evsCode post
def finCode (k : KeyA × NB) : ℕ := keyACode k.1 * 7919 + nbCode k.2

/-- the completion rule (extraction.md 4.3).  Returns the terms `(total, new anchor)`. -/
def finish (E : Tab V) (w zend : Node) (anchors : List (Anch V)) (Xa : ℕ) (Xv : Option ℕ) (C0 : V) :
    List (V × Option (Shape × List Ev)) :=
  let N := I.toNum
  let step1 : ((Summ × Summ) × V) → (KeyA × NB) × V := fun e =>
    let full : ℕ → Summ × V := fun X =>
      let f := cat N I.tcX X (tok w X) (if X = 0 then e.1.1 else e.1.2)
      if Xv = some X then f
      else
        let g := cat N I.tcX X f.1 (tok zend X)
        (g.1, N.add f.2 g.2)
    let f0 := full 0
    let f1 := full 1
    let fa := if Xa = 0 then f0.1 else f1.1
    let fo := if Xa = 0 then f1.1 else f0.1
    let keyA : KeyA := match fa with
      | .op es => .op es
      | .cl pre a _ _ => .cl pre a
    let nb : NB := match Xv with
      | none => .none
      | some X => if X = Xa then
          (match fa with
            | .op _ => .same
            | .cl _ _ b post => .tw b (stripTail post))
        else
          (match fo with
            | .op _ => .none
            | .cl _ _ b post => .tw b (stripTail post))
    ((keyA, nb), N.add e.2 (N.add f0.2 f1.2))
  let red := reduce N finCode (E.map step1)
  red.flatMap (fun kv => anchors.map (fun an =>
    let first : V := match kv.1.1 with
      | .op _ => N.zero
      | .cl pre a => I.lb Xa 0 an.sh (an.po ++ pre) (Shape.tw a)
    let tot := N.add (N.add C0 an.κ) (N.add kv.2 first)
    let na : Option (Shape × List Ev) := match kv.1.2 with
      | .none => none
      | .same => some (an.sh, stripTail (an.po ++ (match kv.1.1 with | .op es => es | .cl pre _ => pre)))
      | .tw b post => some (Shape.tw b, post)
    (tot, na)))

/-- a term: profile condition and anchor -/
abbrev Terms (V : Type) := List (List (Fin 3) × Anch V)

def toTerms (cond : List (Fin 3)) (L : List (V × Option (Shape × List Ev))) : Terms V :=
  L.filterMap (fun t => match t.2 with
    | some (s, po) => some (cond, ⟨t.1, s, po⟩)
    | none => none)

/-- terms of `F` and `SI` (targets `z = z'·q`, `z' ∈ G_{m-1}(c, 2)`) and of `SII` -/
structure StepOut (V : Type) where
  F : Terms V
  SI : Terms V
  SII : Terms V
  βA : List V
  det : V

def mkStep (m : ℕ) (prev : Tbl V) : StepOut V :=
  let N := I.toNum
  let lo := loOf m
  let W := WOf m
  let φ := m % 2
  let c := 1 - φ
  let hi := m - 3
  let look := lookAt N I.tcX lo (W - 1)
  let E : Node → Node → Tab V := topE N I.tcX lo W look
  let W2 := descs lo W φ 2
  let W0 := descs lo W φ 0
  let mirAnch : Node → List (Anch V) := fun w =>
    (prev.SI.get ((condOf lo w).map sw3)).map Anch.mir
  let one := N.nat 1
  let two := N.nat 2
  let tmu2 := N.add I.twoMu I.twoMu
  -- targets of F, SI: z = z'·q with z' ∈ G_{m-1}(c, 2)
  let partFSI : Node → Terms V × Terms V := fun zp =>
    let zc := condOf lo zp
    let c2 := (2 : Fin 3) :: zc
    let c1 := (1 : Fin 3) :: zc
    let sii := prev.SII.get zc
    let b1 : Terms V := sii.map (fun a => (c2, ⟨N.add (N.add one prev.β) a.κ, a.sh, a.po⟩))
    let b5 : Terms V := sii.map (fun a => (c1, a))
    let b7 : Terms V := sii.map (fun a => (c2, ⟨N.add tmu2 a.κ, a.sh, a.po⟩))
    let b2 : Terms V := W2.flatMap (fun w1 => W0.flatMap (fun w2 =>
      toTerms c2 (finish I (reduce N pairCode (junc N I.tcX w2 (E w1 w2) (E w2 zp) N.zero))
        w1 zp (prev.F.get (condOf lo w1)) c (some φ) two)))
    let b3 : Terms V := W2.flatMap (fun w =>
      toTerms c1 (finish I (E w zp) w zp (prev.F.get (condOf lo w)) c (some φ) one))
    let b4 : Terms V := W0.flatMap (fun w =>
      toTerms c1 (finish I (E w zp) w zp (mirAnch w) c (some φ) (N.add two prev.β)))
    let b6 : Terms V := W0.flatMap (fun w =>
      toTerms c2 (finish I (E w zp) w zp (mirAnch w) c (some φ) one))
    (b1 ++ b2 ++ b3 ++ b4, b5 ++ b6 ++ b7)
  let parts := (descs lo W c 2).map partFSI
  -- targets of SII: z = z'·2 with z' ∈ G_{m-1}(φ, 2); conditioned on the free digits above m - 3
  let partSII : Node → Terms V := fun zp =>
    let fi := freeIdx lo zp
    let cst := (fi.filter (fun e => hi < e.1)).map (·.2)
    let ext := (fi.filter (fun e => e.1 ≤ hi)).map (·.2)
    let addx : Anch V → Anch V := fun a => ⟨a.κ, ⟨ext ++ a.sh.top, a.sh.base⟩,
      a.po.map (fun e => ⟨e.p, e.δ + ext.length⟩)⟩
    let b8 : Terms V := W0.flatMap (fun w =>
      (toTerms cst (finish I (E w zp) w zp (mirAnch w) c (some c) one)).map (fun t => (t.1, addx t.2)))
    let b9 : Terms V := (prev.SI.get (condOf lo zp)).map (fun a => (cst, addx ⟨N.add tmu2 a.κ, a.sh, a.po⟩))
    b8 ++ b9
  let βA : List V := W2.flatMap (fun w =>
    let τ := condOf lo w
    (prev.F.get τ).flatMap (fun a1 => (prev.SI.get τ).map (fun a2 =>
      N.add (N.add a1.κ a2.κ) (I.lb c 0 a1.sh (a1.po ++ [⟨0, 0⟩] ++ a2.po.reverse) a2.sh))))
  { F := parts.flatMap (·.1), SI := parts.flatMap (·.2),
    SII := (descs lo W φ 2).flatMap partSII, βA := βA, det := N.add prev.β tmu2 }

/-- domination of a term by an anchor (class `X`, context offset `off`) -/
def dominates (X : ℕ) (off : ℤ) (a t : Anch V) : Bool :=
  I.fits X off a.sh t.sh && subseqB a.po t.po && I.le (I.add a.κ (I.ub X off a.sh t.sh)) t.κ

def domAll (P : Prof V) (X : ℕ) (off : ℤ) (T : Terms V) : Bool :=
  T.all (fun t => (P.get t.1).any (fun a => dominates I X off a t.2))

/-- condition of the target of (c)/(d): the free digits above `m - 3` all on `1` -/
def objCond (m : ℕ) : List (Fin 3) := if 3 ≤ m then [1, 1] else [1]

/-- height offset of the anchors of `SII_m` (the c-discs `≤ m - 3`, i.e. one more than `≤ lo` when `m ≥ 4`) -/
def siiOff (m : ℕ) : ℤ := if 4 ≤ m then 1 else 0

/-- the hypotheses (i)-(iii) of Proposition E -/
def checkStep (m : ℕ) (prev cur : Tbl V) : Bool :=
  let S := mkStep I m prev
  let φ := m % 2
  let c := 1 - φ
  domAll I cur.F φ 0 S.F && domAll I cur.SI φ 0 S.SI && domAll I cur.SII c (siiOff m) S.SII &&
  S.βA.all (fun v => I.le cur.β (I.add (I.nat 1) v)) && I.le cur.β S.det &&
  (cur.F.get (objCond m)).all (fun a => I.le cur.obj (I.add a.κ (I.lb φ 0 a.sh a.po (Shape.tw 1))))

end Step

end Mehiri
