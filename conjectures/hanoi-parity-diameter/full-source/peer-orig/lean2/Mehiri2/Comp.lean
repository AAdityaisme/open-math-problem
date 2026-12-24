/-
  Computational core of the lower-bound step (extraction.md Sections 2-4), generic over a value type `V`.
  Nothing in this file is a theorem; it only defines functions that are later (a) proved sound and
  (b) evaluated by the Lean kernel.  The step follows `extract/check_extraction.py` (class `Step`) and
  `gate3/gen.py`; every branch corresponds to a displayed inequality (B1)-(B9), (βA), (obj) of extraction.md.

  Conventions: a three-peg configuration is a `List (Fin 3)`, **largest disc first** (as in `Mehiri.proj`).
-/
import Mehiri.ThreePeg

namespace Mehiri

/-! ## Events, shapes -/

/-- An event `E_p^δ`: no disc except possibly the `δ` largest ones is on peg `p`. -/
structure Ev where
  p : Fin 3
  δ : ℕ
deriving DecidableEq, Repr

/-- Merge consecutive equal events (`(W4)`; only a sublist is kept). -/
def evNorm : List Ev → List Ev
  | [] => []
  | e :: es =>
    match evNorm es with
    | [] => [e]
    | f :: fs => if e = f then f :: fs else e :: f :: fs

/-- A configuration "explicit digits `top` (largest first) on top of the tower on `base`". -/
structure Shape where
  top : List (Fin 3)
  base : Fin 3
deriving DecidableEq, Repr

/-- The configuration of `h` discs described by a shape. -/
def Shape.cfg (s : Shape) (h : ℕ) : List (Fin 3) := s.top ++ List.replicate (h - s.top.length) s.base

def Shape.tw (a : Fin 3) : Shape := ⟨[], a⟩

def Shape.mir (s : Shape) : Shape := ⟨s.top.map sw3, sw3 s.base⟩

def Ev.mir (e : Ev) : Ev := ⟨sw3 e.p, e.δ⟩

/-- events used by the cost bounds: `δ = 0` and a peg other than `1` (all others are dropped: sound). -/
def evOk (e : Ev) : Bool := e.δ == 0 && e.p != 1

/-- a sufficient condition for a shape to satisfy a `δ = 0` event -/
def shSat (s : Shape) (e : Ev) : Bool := !(s.top.contains e.p) && s.base != e.p

def dropSat (s : Shape) : List Ev → List Ev
  | [] => []
  | e :: es => if shSat s e then dropSat s es else e :: es

/-- `(W2)/(W4)` trimming: keep `δ = 0` events on pegs `0, 2`, merge repetitions, delete head events
satisfied by `x` and tail events satisfied by `y`.  The result is a sublist. -/
def trimEv (x y : Shape) (es : List Ev) : List Ev :=
  (dropSat y (dropSat x (evNorm (es.filter evOk))).reverse).reverse

def subseqB : List Ev → List Ev → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then subseqB as bs else subseqB (a :: as) bs

/-! ## Numbers -/

/-- The operations on values used by the step.  `le` must be sound and `meet` a lower bound of both
arguments for the valuation used (see `Sound.lean`). -/
structure Num (V : Type) where
  zero : V
  nat : ℕ → V
  add : V → V → V
  le : V → V → Bool
  meet : V → V → V

variable {V : Type} (N : Num V)

/-! ## Reduction: keep, for every key, the entries not dominated by another entry with the same key -/

inductive Tr (α : Type) where
  | leaf : Tr α
  | node (l : Tr α) (h : ℕ) (vs : List α) (r : Tr α) : Tr α

def Tr.toList {α : Type} : Tr α → List α
  | .leaf => []
  | .node l _ vs r => l.toList ++ vs ++ r.toList

section Red
variable {K : Type} [DecidableEq K]

/-- a filter whose result is built from constructors only (no pending `filter` thunks in the kernel) -/
def sfilter {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs =>
    match sfilter p xs with
    | [] => if p x then [x] else []
    | y :: ys => if p x then x :: y :: ys else y :: ys

def insVs (k : K) (c : V) (vs : List (K × V)) : List (K × V) :=
  if vs.any (fun e => decide (e.1 = k) && N.le e.2 c) then vs
  else (k, c) :: sfilter (fun e => !(decide (e.1 = k) && N.le c e.2)) vs

/-- insertion into the tree; the `match`es force the rebuilt path, so the result has no pending insertions -/
def trIns (h : ℕ) (k : K) (c : V) : Tr (K × V) → Tr (K × V)
  | .leaf => .node .leaf h [(k, c)] .leaf
  | .node l h' vs r =>
    if h < h' then
      (match trIns h k c l with
       | .leaf => .node .leaf h' vs r
       | .node a b d e => .node (.node a b d e) h' vs r)
    else if h' < h then
      (match trIns h k c r with
       | .leaf => .node l h' vs .leaf
       | .node a b d e => .node l h' vs (.node a b d e))
    else
      (match insVs N k c vs with
       | [] => .node l h' [] r
       | v :: vs' => .node l h' (v :: vs') r)

/-- insert all entries; the `match` forces the tree to a constructor after every insertion, so that the
kernel does not build a deep chain of pending insertions -/
def trInsAll (code : K → ℕ) : Tr (K × V) → List (K × V) → Tr (K × V)
  | t, [] => t
  | t, e :: es =>
    match trIns N (code e.1) e.1 e.2 t with
    | .leaf => trInsAll code .leaf es
    | .node l h vs r => trInsAll code (.node l h vs r) es

/-- `reduce code L`: a sublist-up-to-domination of `L` (see `reduce_sound`). -/
def reduce (code : K → ℕ) (L : List (K × V)) : List (K × V) :=
  (trInsAll N code .leaf L).toList

end Red

/-! ## Summaries of token chains (extraction.md 4.2, `Ctx` of gen.py) -/

inductive Summ where
  | op (es : List Ev)
  | cl (pre : List Ev) (a b : Fin 3) (post : List Ev)
deriving DecidableEq, Repr

def evCode (e : Ev) : ℕ := e.p.val + 3 * e.δ + 1
def evsCode : List Ev → ℕ
  | [] => 0
  | e :: es => evCode e + 61 * evsCode es
def summCode : Summ → ℕ
  | .op es => 2 * evsCode es
  | .cl pre a b post => 2 * (evsCode pre + 1000003 * (a.val + 3 * b.val + 9 * evsCode post)) + 1
def pairCode (k : Summ × Summ) : ℕ := summCode k.1 * 7919 + summCode k.2

/-! ## Nodes, gates, tokens -/

inductive Kind where
  | sep
  | g (X : ℕ) (j : Fin 3)
deriving DecidableEq, Repr

/-- A node of level `lo + dig.length`: a gate set (or `sep`) at level `lo` below, and the digits of the
window discs `lo + dig.length, …, lo + 1` (largest first). -/
structure Node where
  kind : Kind
  dig : List (Fin 3)
deriving DecidableEq, Repr

/-- digit lists (largest first) of the elements of `G_{lo+w}(X, j)` on the discs `lo+1 .. lo+w` -/
def digs (lo X : ℕ) (j : Fin 3) : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | w + 1 => if (lo + w + 1) % 2 = X then (digs lo X j w).map (j :: ·)
             else (digs lo X j w).flatMap (fun d => [j :: d, 1 :: d])

def descs (lo w X : ℕ) (j : Fin 3) : List Node := (digs lo X j w).map (fun d => ⟨.g X j, d⟩)

def sepNode (w : ℕ) : Node := ⟨.sep, List.replicate w 1⟩

/-- the third position -/
def third (p q : Fin 3) : Fin 3 := 3 - p - q

/-- `Γ_{lo+w+1}(p, q)` as nodes of level `lo + w` (Corollary 2.2) -/
def gate (lo w : ℕ) (p q : Fin 3) : List Node :=
  if (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) then [sepNode w]
  else descs lo w ((lo + w + 1) % 2) (sw3 (if q = 1 then p else q))

/-- the token of a node in class `X` (a summary with an empty walk) -/
def tok (N : Node) (X : ℕ) : Summ :=
  match N.kind with
  | .sep => .cl [] 1 1 []
  | .g X' j => if X' = X then .cl [] j j [] else .op [⟨sw3 j, 0⟩]

/-! ## Concatenation of summaries -/

-- tower oracle, by class: `tcX X a es b` bounds walks from the tower on `a` to the tower on `b`
variable (tcX : ℕ → Fin 3 → List Ev → Fin 3 → V)

def cat (X : ℕ) : Summ → Summ → Summ × V
  | .op e1, .op e2 => (.op (evNorm (e1 ++ e2)), N.zero)
  | .op e1, .cl pre a b post => (.cl (evNorm (e1 ++ pre)) a b post, N.zero)
  | .cl pre a b post, .op e2 => (.cl pre a b (evNorm (post ++ e2)), N.zero)
  | .cl pre a b post, .cl pre' a' b' post' => (.cl pre a b' post', tcX X b (post ++ pre') a')

abbrev Tab (V : Type) := List ((Summ × Summ) × V)

/-- one junction at the node `U`: entries `X ⟶ U`, the token of `U`, entries `U ⟶ Y` -/
def junc (U : Node) (cur nxt : Tab V) (add : V) : Tab V :=
  cur.flatMap (fun a =>
    let b0 := cat N tcX 0 a.1.1 (tok U 0)
    let b1 := cat N tcX 1 a.1.2 (tok U 1)
    let c1 := N.add (N.add a.2 b0.2) (N.add b1.2 add)
    nxt.map (fun e =>
      let f0 := cat N tcX 0 b0.1 e.1.1
      let f1 := cat N tcX 1 b1.1 e.1.2
      ((f0.1, f1.1), N.add (N.add c1 e.2) (N.add f0.2 f1.2))))

def base0 : Tab V := [((.op [], .op []), N.zero)]

abbrev Look (V : Type) := Node → Node → Tab V

def nodeTail (X : Node) : Node := ⟨X.kind, X.dig.tail⟩
def nodeHead (X : Node) : Fin 3 := X.dig.headD 0

/-- `E(X, Y, lo + w + 1)` from a lookup of level `lo + w` (extraction.md 4.2) -/
def expand (lo w : ℕ) (look : Look V) (X Y : Node) : Tab V :=
  let p := nodeHead X
  let q := nodeHead Y
  let X' := nodeTail X
  let Y' := nodeTail Y
  if p = q then look X' Y'
  else
    let r := third p q
    reduce N pairCode
      ((gate lo w p q).flatMap (fun U => junc N tcX U (look X' U) (look U Y') (N.nat 1)) ++
       (gate lo w p r).flatMap (fun U1 => (gate lo w r q).flatMap (fun U2 =>
          junc N tcX U2 (reduce N pairCode (junc N tcX U1 (look X' U1) (look U1 U2) N.zero))
            (look U2 Y') (N.nat 2))))

/-- all nodes of level `lo + w` -/
def allNodes (lo w : ℕ) : List Node :=
  sepNode w :: (descs lo w 0 0 ++ descs lo w 0 2 ++ descs lo w 1 0 ++ descs lo w 1 2)

/-- a memo table: rows indexed like `allNodes`; each entry remembers its pair -/
abbrev Memo (V : Type) := List (List ((Node × Node) × Tab V))

def memoLook (t : Memo V) (ns : List Node) : Look V := fun X Y =>
  let i := ns.idxOf X
  let j := ns.idxOf Y
  match (t.getD i [])[j]? with
  | some e => if e.1.1 = X ∧ e.1.2 = Y then e.2 else base0 N
  | none => base0 N

/-- the lookup of level `lo + w` -/
def lookAt (lo : ℕ) : ℕ → Look V
  | 0 => fun _ _ => base0 N
  | w + 1 =>
    let look := lookAt lo w
    let ns := allNodes lo (w + 1)
    memoLook N (ns.map (fun X => ns.map (fun Y => ((X, Y), expand N tcX lo w look X Y)))) ns

/-- `E(X, Y, lo + W)` for two nodes of the top level, given the lookup of level `lo + W - 1` -/
def topE (lo W : ℕ) (look : Look V) (X Y : Node) : Tab V :=
  match W with
  | 0 => base0 N
  | w + 1 => expand N tcX lo w look X Y

/-! ## Three-peg cost bounds for shapes (Lemma E1 with a checked potential) -/

/-- oracle for towers by depth below the context height: `orc d a es b` bounds walks from the tower on
`a` to the tower on `b`, both of height (context height − d). -/
abbrev Orc (V : Type) := ℕ → Fin 3 → List Ev → Fin 3 → V

def padShape (s : Shape) (e : ℕ) : Shape := ⟨s.top ++ List.replicate (e - s.top.length) s.base, s.base⟩


section LB
variable (orc : Orc V)

/-- sources of the graph of Lemma E1: the restriction of the start (`none`) or a tower -/
abbrev Src := Option (Fin 3)

def srcShape (xs : Shape) : Src → Shape
  | none => xs
  | some l => Shape.tw l

def allD : List (Fin 3) := [0, 1, 2]
def srcIdx : Src → ℕ
  | none => 0
  | some l => l.val + 1
def allSrc : List Src := [none, some 0, some 1, some 2]

def optMeet : Option V → Option V → Option V
  | none, b => b
  | a, none => a
  | some a, some b => some (N.meet a b)

/-- a row of the dynamic programme: values at the nodes `(d, i, s)` for one `i`, indexed `[d][srcIdx s]` -/
abbrev Row (V : Type) := List (List (Option V))

def rowGet (row : Row V) (d : Fin 3) (s : Src) : Option V := (row.getD d.val []).getD (srcIdx s) none

def mkRow (f : Fin 3 → Src → Option V) : Row V := allD.map (fun d => allSrc.map (fun s => f d s))

/-- does some event of the list block peg `d` (for `δ = 0` events: `p = d`) -/
def blocks (d : Fin 3) (es : List Ev) : Bool := es.any (fun e => e.p = d)

/-- the sub-list of events `i .. i'-1` -/
def evRange (es : List Ev) (i i' : ℕ) : List Ev := (es.drop i).take (i' - i)

section DP
variable (r : ℕ) (q : Fin 3) (es : List Ev) (fin : Src → ℕ → V) (mv : Src → ℕ → ℕ → Fin 3 → V)

/-- options at node `(d, i, s)` that end or move to a later row (`later` = rows `i+1, i+2, …`) -/
def baseOpt (i : ℕ) (later : List (Row V)) (d : Fin 3) (s : Src) : Option V :=
  let f : Option V := if d = q ∧ blocks d (es.drop i) = false then some (fin s i) else none
  (allD.filter (· ≠ d)).foldl (fun acc d' =>
    ((List.range (r - i)).filter (fun j => blocks d (evRange es i (i + j + 1)) = false)).foldl
      (fun acc2 j =>
        match rowGet (later.getD j []) d' (some (third d d')) with
        | none => acc2
        | some φ' => optMeet N acc2 (some (N.add (mv s i (i + j + 1) (third d d')) φ'))) acc) f

/-- inner iteration at a fixed `i` (moves of the largest disc that consume no event) -/
def innerIt (i : ℕ) (later : List (Row V)) : ℕ → Row V
  | 0 => mkRow (fun d s => baseOpt N r q es fin mv i later d s)
  | t + 1 =>
    let prev := innerIt i later t
    mkRow (fun d s => (allD.filter (· ≠ d)).foldl
      (fun acc d' => match rowGet prev d' (some (third d d')) with
        | none => acc
        | some φ' => optMeet N acc (some (N.add (mv s i i (third d d')) φ')))
      (baseOpt N r q es fin mv i later d s))

/-- rows `r - n .. r` (head = row `r - n`) -/
def dpRows (T : ℕ) : ℕ → List (Row V)
  | 0 => [innerIt N r q es fin mv r [] T]
  | n + 1 => let rest := dpRows T n; innerIt N r q es fin mv (r - (n + 1)) rest T :: rest

/-- the potential conditions (checked): with `none` standing for `+∞`, every value is at most the
final cost and at most every edge weight plus the value at the head of the edge. -/
def potOK (rows : List (Row V)) : Bool :=
  (List.range (r + 1)).all (fun i => allD.all (fun d => allSrc.all (fun s =>
    let φu := rowGet (rows.getD i []) d s
    (!(d = q ∧ blocks d (es.drop i) = false) ||
      (match φu with
       | some φ => N.le φ (fin s i)
       | none => false)) &&
    (allD.filter (· ≠ d)).all (fun d' =>
      ((List.range (r + 1 - i)).filter (fun j => blocks d (evRange es i (i + j)) = false)).all (fun j =>
        match rowGet (rows.getD (i + j) []) d' (some (third d d')) with
        | none => true
        | some φ' =>
          match φu with
          | some φ => N.le φ (N.add (mv s i (i + j) (third d d')) φ')
          | none => false)))))

end DP

/-- lower bound for walks between two shapes of the same height (context depth `dp`); fuel = number of
discs that may still be peeled. -/
def lbW : ℕ → ℕ → Shape → List Ev → Shape → V
  | _, dp, ⟨[], a⟩, es, ⟨[], b⟩ => orc dp a es b
  | 0, _, _, _, _ => N.zero
  | f + 1, dp, x, es0, y =>
    let es := trimEv x y es0
    let e := max x.top.length y.top.length
    let x' := padShape x e
    let y' := padShape y e
    let p := x'.top.headD 0
    let q := y'.top.headD 0
    let xs : Shape := ⟨x'.top.tail, x.base⟩
    let ys : Shape := ⟨y'.top.tail, y.base⟩
    let r := es.length
    let sub : Shape → List Ev → Shape → V := fun s es' t => lbW f (dp + 1) s es' t
    let finT : List (List V) := allSrc.map (fun s => (List.range (r + 1)).map (fun i =>
      sub (srcShape xs s) (es.drop i) ys))
    let mvT : List (List (List (List V))) := allSrc.map (fun s => (List.range (r + 1)).map (fun i =>
      (List.range (r + 1)).map (fun i' => allD.map (fun l =>
        N.add (N.nat 1) (sub (srcShape xs s) (evRange es i i') (Shape.tw l))))))
    let fin : Src → ℕ → V := fun s i => (finT.getD (srcIdx s) []).getD i N.zero
    let mv : Src → ℕ → ℕ → Fin 3 → V := fun s i i' l =>
      (((mvT.getD (srcIdx s) []).getD i []).getD i' []).getD l.val N.zero
    let rows := dpRows N r q es fin mv 9 r
    if potOK N r q es fin mv rows then
      match rowGet (rows.getD 0 []) p none with
      | some φ => φ
      | none => N.zero
    else N.zero

end LB

/-! ## Tower tables -/

/-- the alternating event sequence `E_a, E_{2-a}, E_a, …` of length `r` -/
def altList (a : Fin 3) : ℕ → List Ev
  | 0 => []
  | r + 1 => ⟨a, 0⟩ :: altList (sw3 a) r

def lastPeg (a : Fin 3) (r : ℕ) : Fin 3 := if r % 2 = 1 then a else sw3 a

/-- keys of a tower table: no events (all `a, b`), and the alternating sequences of length `1..R` -/
def twKeys (R : ℕ) : List (Fin 3 × List Ev × Fin 3) :=
  (allD.flatMap (fun a => allD.map (fun b => (a, [], b)))) ++
  ([0, 2] : List (Fin 3)).flatMap (fun a => (List.range R).map (fun r => (a, altList a (r + 1), lastPeg a (r + 1))))

/-- a tower table, indexed `[a][b][r]`: bound for walks between the towers on `a` and `b` with the
alternating sequence `altList a r` of events -/
abbrev TwTab (V : Type) := List (List (List V))

def twGet (tab : TwTab V) (a b : Fin 3) (r : ℕ) : V := ((tab.getD a.val []).getD b.val []).getD r N.zero

/-- tower oracle from a table: after trimming, the events are `altList a r` (see `trimEv_tower`) -/
def twLook (tab : TwTab V) (a : Fin 3) (es : List Ev) (b : Fin 3) : V :=
  twGet N tab a b (trimEv (Shape.tw a) (Shape.tw b) es).length

def twKey (a b : Fin 3) (r : ℕ) : Bool := r == 0 || ((a == 0 || a == 2) && b == lastPeg a r)

def mkTw (R : ℕ) (f : Fin 3 → Fin 3 → ℕ → V) : TwTab V :=
  allD.map (fun a => allD.map (fun b => (List.range (R + 1)).map (fun r =>
    if twKey a b r then f a b r else N.zero)))

/-- the table of height `h + 1` computed from that of height `h` by one peeling (Lemma E1) -/
def twNext (R : ℕ) (tab : TwTab V) : TwTab V :=
  mkTw N R (fun a b r =>
    lbW N (fun d => if d = 1 then twLook N tab else fun _ _ _ => N.zero) 1 0 ⟨[a], a⟩ (altList a r) ⟨[b], b⟩)

/-- exact-recursion tower tables for small heights -/
def twTabRec (R : ℕ) : ℕ → TwTab V
  | 0 => mkTw N R (fun _ _ _ => N.zero)
  | h + 1 => twNext N R (twTabRec R h)

/-- an upper bound for `d3` between two shapes (no events); `td d` bounds `2^(h-d) - 1` from above. -/
def ubD (td : ℕ → V) : ℕ → ℕ → Shape → Shape → V
  | _, dp, ⟨[], a⟩, ⟨[], b⟩ => if a = b then N.zero else td dp
  | 0, _, _, _ => N.zero
  | f + 1, dp, x, y =>
    let e := max x.top.length y.top.length
    let x' := padShape x e
    let y' := padShape y e
    let p := x'.top.headD 0
    let q := y'.top.headD 0
    let xs : Shape := ⟨x'.top.tail, x.base⟩
    let ys : Shape := ⟨y'.top.tail, y.base⟩
    if p = q then ubD td f (dp + 1) xs ys
    else
      let r := third p q
      let one := N.add (ubD td f (dp + 1) xs (Shape.tw r)) (N.add (N.nat 1) (ubD td f (dp + 1) (Shape.tw r) ys))
      let two := N.add (ubD td f (dp + 1) xs (Shape.tw q))
        (N.add (N.nat 2) (N.add (td (dp + 1)) (ubD td f (dp + 1) (Shape.tw p) ys)))
      if N.le one two then one else two

end Mehiri
