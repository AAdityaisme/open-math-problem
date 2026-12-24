-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
An exact splitting of `Mehiri.checkStep` (github.com/12fn/mehiri-parity-hanoi) into small independent
checks, so that each kernel evaluation needs little memory.
-/
import Mehiri2.CompStep

namespace Mehiri
section
variable {V : Type} (I : Inst V) (m : ℕ) (prev cur : Tbl V)

def nE : Node → Node → Tab V :=
  topE I.toNum I.tcX (loOf m) (WOf m) (lookAt I.toNum I.tcX (loOf m) (WOf m - 1))
def nz : List Node := descs (loOf m) (WOf m) (1 - m % 2) 2
def n2 : List Node := descs (loOf m) (WOf m) (m % 2) 2
def n0 : List Node := descs (loOf m) (WOf m) (m % 2) 0
def mirA (w : Node) : List (Anch V) := (prev.SI.get ((condOf (loOf m) w).map sw3)).map Anch.mir
def c2 (zp : Node) : List (Fin 3) := (2 : Fin 3) :: condOf (loOf m) zp
def c1 (zp : Node) : List (Fin 3) := (1 : Fin 3) :: condOf (loOf m) zp

def t1 (zp : Node) : Terms V := (prev.SII.get (condOf (loOf m) zp)).map
  (fun a => (c2 m zp, ⟨I.add (I.add (I.nat 1) prev.β) a.κ, a.sh, a.po⟩))
def t5 (zp : Node) : Terms V := (prev.SII.get (condOf (loOf m) zp)).map (fun a => (c1 m zp, a))
def t7 (zp : Node) : Terms V := (prev.SII.get (condOf (loOf m) zp)).map
  (fun a => (c2 m zp, ⟨I.add (I.add I.twoMu I.twoMu) a.κ, a.sh, a.po⟩))
def t2 (zp w1 w2 : Node) : Terms V :=
  toTerms (c2 m zp) (finish I (reduce I.toNum pairCode
    (junc I.toNum I.tcX w2 (nE I m w1 w2) (nE I m w2 zp) I.zero))
    w1 zp (prev.F.get (condOf (loOf m) w1)) (1 - m % 2) (some (m % 2)) (I.nat 2))
def t3 (zp w : Node) : Terms V :=
  toTerms (c1 m zp) (finish I (nE I m w zp) w zp (prev.F.get (condOf (loOf m) w)) (1 - m % 2)
    (some (m % 2)) (I.nat 1))
def t4 (zp w : Node) : Terms V :=
  toTerms (c1 m zp) (finish I (nE I m w zp) w zp (mirA m prev w) (1 - m % 2) (some (m % 2))
    (I.add (I.nat 2) prev.β))
def t6 (zp w : Node) : Terms V :=
  toTerms (c2 m zp) (finish I (nE I m w zp) w zp (mirA m prev w) (1 - m % 2) (some (m % 2))
    (I.nat 1))
def cst (zp : Node) : List (Fin 3) := ((freeIdx (loOf m) zp).filter (fun e => m - 3 < e.1)).map (·.2)
def ext (zp : Node) : List (Fin 3) := ((freeIdx (loOf m) zp).filter (fun e => e.1 ≤ m - 3)).map (·.2)
def addx (zp : Node) (a : Anch V) : Anch V := ⟨a.κ, ⟨ext m zp ++ a.sh.top, a.sh.base⟩,
  a.po.map (fun e => ⟨e.p, e.δ + (ext m zp).length⟩)⟩
def t8 (zp w : Node) : Terms V :=
  (toTerms (cst m zp) (finish I (nE I m w zp) w zp (mirA m prev w) (1 - m % 2)
    (some (1 - m % 2)) (I.nat 1))).map (fun t => (t.1, addx m zp t.2))
def t9 (zp : Node) : Terms V := (prev.SI.get (condOf (loOf m) zp)).map
  (fun a => (cst m zp, addx m zp ⟨I.add (I.add I.twoMu I.twoMu) a.κ, a.sh, a.po⟩))
def tA (w : Node) : List V :=
  (prev.F.get (condOf (loOf m) w)).flatMap (fun a1 => (prev.SI.get (condOf (loOf m) w)).map (fun a2 =>
    I.add (I.add a1.κ a2.κ) (I.lb (1 - m % 2) 0 a1.sh (a1.po ++ [⟨0, 0⟩] ++ a2.po.reverse) a2.sh)))

theorem F_eq : (mkStep I m prev).F = (nz m).flatMap (fun zp => t1 I m prev zp ++
    (n2 m).flatMap (fun w1 => (n0 m).flatMap (fun w2 => t2 I m prev zp w1 w2)) ++
    (n2 m).flatMap (fun w => t3 I m prev zp w) ++ (n0 m).flatMap (fun w => t4 I m prev zp w)) := by
  refine (List.flatMap_map _ _ _).trans ?_
  rfl

theorem SI_eq : (mkStep I m prev).SI = (nz m).flatMap (fun zp => t5 m prev zp ++
    (n0 m).flatMap (fun w => t6 I m prev zp w) ++ t7 I m prev zp) := by
  refine (List.flatMap_map _ _ _).trans ?_
  rfl

theorem SII_eq : (mkStep I m prev).SII = (n2 m).flatMap (fun zp =>
    (n0 m).flatMap (fun w => t8 I m prev zp w) ++ t9 I m prev zp) := rfl

theorem βA_eq : (mkStep I m prev).βA = (n2 m).flatMap (fun w => tA I m prev w) := rfl

def u2 (i j k : ℕ) : Bool := (nz m)[i]?.all fun zp => (n2 m)[j]?.all fun w1 => (n0 m)[k]?.all fun w2 =>
  domAll I cur.F (m % 2) 0 (t2 I m prev zp w1 w2)
def u3 (i j : ℕ) : Bool := (nz m)[i]?.all fun zp => (n2 m)[j]?.all fun w =>
  domAll I cur.F (m % 2) 0 (t3 I m prev zp w)
def u4 (i j : ℕ) : Bool := (nz m)[i]?.all fun zp => (n0 m)[j]?.all fun w =>
  domAll I cur.F (m % 2) 0 (t4 I m prev zp w)
def u6 (i j : ℕ) : Bool := (nz m)[i]?.all fun zp => (n0 m)[j]?.all fun w =>
  domAll I cur.SI (m % 2) 0 (t6 I m prev zp w)
def u8 (i j : ℕ) : Bool := (n2 m)[i]?.all fun zp => (n0 m)[j]?.all fun w =>
  domAll I cur.SII (1 - m % 2) (siiOff m) (t8 I m prev zp w)
def uA (j : ℕ) : Bool := (n2 m)[j]?.all fun w =>
  (tA I m prev w).all (fun v => I.le cur.β (I.add (I.nat 1) v))
def uR : Bool :=
  decide ((nz m).length ≤ 2) && decide ((n2 m).length ≤ 4) && decide ((n0 m).length ≤ 4) &&
  (nz m).all (fun zp => domAll I cur.F (m % 2) 0 (t1 I m prev zp) &&
    domAll I cur.SI (m % 2) 0 (t5 m prev zp) && domAll I cur.SI (m % 2) 0 (t7 I m prev zp)) &&
  (n2 m).all (fun zp => domAll I cur.SII (1 - m % 2) (siiOff m) (t9 I m prev zp)) &&
  I.le cur.β (I.add prev.β (I.add I.twoMu I.twoMu)) &&
  (cur.F.get (objCond m)).all (fun a =>
    I.le cur.obj (I.add a.κ (I.lb (m % 2) 0 a.sh a.po (Shape.tw 1))))

theorem all_opt {α : Type} {l : List α} {n : ℕ} (hl : l.length ≤ n) {p : α → Bool}
    (h : ∀ i < n, l[i]?.all p = true) : ∀ x ∈ l, p x = true := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i (by omega)
  rwa [List.getElem?_eq_getElem hi, Option.all_some] at this

theorem checkStep_of_split (hR : uR I m prev cur = true)
    (h2 : ∀ i < 2, ∀ j < 4, ∀ k < 4, u2 I m prev cur i j k = true)
    (h3 : ∀ i < 2, ∀ j < 4, u3 I m prev cur i j = true)
    (h4 : ∀ i < 2, ∀ j < 4, u4 I m prev cur i j = true)
    (h6 : ∀ i < 2, ∀ j < 4, u6 I m prev cur i j = true)
    (h8 : ∀ i < 4, ∀ j < 4, u8 I m prev cur i j = true)
    (hA : ∀ j < 4, uA I m prev cur j = true) : checkStep I m prev cur = true := by
  simp only [uR, Bool.and_eq_true, decide_eq_true_eq] at hR
  obtain ⟨⟨⟨⟨⟨⟨lz, l2⟩, l0⟩, hz⟩, h9⟩, hdet⟩, hobj⟩ := hR
  have two : ∀ {α β : Type} {l : List α} {l' : List β} {n n' : ℕ} (_ : l.length ≤ n)
      (_ : l'.length ≤ n') {p : α → β → Bool}
      (_ : ∀ i < n, ∀ j < n', (l[i]?.all fun x => l'[j]?.all fun y => p x y) = true),
      ∀ x ∈ l, ∀ y ∈ l', p x y = true := by
    intro α β l l' n n' hl hl' p h x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    refine all_opt hl' (fun j hj => ?_) y hy
    have := h i (by omega) j hj
    rwa [List.getElem?_eq_getElem hi, Option.all_some] at this
  have g3 := two lz l2 h3
  have g4 := two lz l0 h4
  have g6 := two lz l0 h6
  have g8 := two l2 l0 h8
  have gA := all_opt l2 hA
  have g2 : ∀ zp ∈ nz m, ∀ w1 ∈ n2 m, ∀ w2 ∈ n0 m,
      domAll I cur.F (m % 2) 0 (t2 I m prev zp w1 w2) = true := by
    intro zp hzp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzp
    refine two l2 l0 fun j hj k hk => ?_
    have := h2 i (by omega) j hj k hk
    unfold u2 at this
    rwa [List.getElem?_eq_getElem hi, Option.all_some] at this
  rw [List.all_eq_true] at hz h9
  simp only [Bool.and_eq_true] at hz
  unfold checkStep
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, hdet⟩, hobj⟩
  · rw [F_eq]
    unfold domAll at *
    simp only [List.all_flatMap, List.all_append, Bool.and_eq_true, List.all_eq_true (l := nz m),
      List.all_eq_true (l := n2 m), List.all_eq_true (l := n0 m)]
    exact fun zp hzp => ⟨⟨⟨(hz zp hzp).1.1, g2 zp hzp⟩, g3 zp hzp⟩, g4 zp hzp⟩
  · rw [SI_eq]
    unfold domAll at *
    simp only [List.all_flatMap, List.all_append, Bool.and_eq_true, List.all_eq_true (l := nz m),
      List.all_eq_true (l := n0 m)]
    exact fun zp hzp => ⟨⟨(hz zp hzp).1.2, g6 zp hzp⟩, (hz zp hzp).2⟩
  · rw [SII_eq]
    unfold domAll at *
    simp only [List.all_flatMap, List.all_append, Bool.and_eq_true, List.all_eq_true (l := n2 m),
      List.all_eq_true (l := n0 m)]
    exact fun zp hzp => ⟨g8 zp hzp, h9 zp hzp⟩
  · rw [βA_eq]
    simp only [List.all_flatMap, List.all_eq_true (l := n2 m)]
    exact gA
end
end Mehiri
#print axioms Mehiri.checkStep_of_split
