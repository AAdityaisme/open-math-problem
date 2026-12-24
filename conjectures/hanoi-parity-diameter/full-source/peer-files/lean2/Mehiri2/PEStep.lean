/-
  Step soundness (Proposition E), part 4: the parts of `mkStep` as top-level definitions (equalities by
  `rfl`), membership of terms, window nodes of states, first legs from the previous table, second legs.
-/
import Mehiri2.PEFinish

namespace Mehiri

namespace PE

variable {V : Type}

section Defs
variable (I : Inst V) (m : ℕ) (prev : Tbl V)

def Eof : Node → Node → Tab V :=
  topE I.toNum I.tcX (loOf m) (WOf m) (lookAt I.toNum I.tcX (loOf m) (WOf m - 1))

def mirA (w : Node) : List (Anch V) := (prev.SI.get ((condOf (loOf m) w).map sw3)).map Anch.mir

def partFSI (zp : Node) : Terms V × Terms V :=
  let N := I.toNum
  let lo := loOf m
  let W := WOf m
  let φ := m % 2
  let c := 1 - φ
  let E := Eof I m
  let W2 := descs lo W φ 2
  let W0 := descs lo W φ 0
  let one := N.nat 1
  let two := N.nat 2
  let tmu2 := N.add I.twoMu I.twoMu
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
    toTerms c1 (finish I (E w zp) w zp (mirA m prev w) c (some φ) (N.add two prev.β)))
  let b6 : Terms V := W0.flatMap (fun w =>
    toTerms c2 (finish I (E w zp) w zp (mirA m prev w) c (some φ) one))
  (b1 ++ b2 ++ b3 ++ b4, b5 ++ b6 ++ b7)

def addx (ext : List (Fin 3)) (a : Anch V) : Anch V :=
  ⟨a.κ, ⟨ext ++ a.sh.top, a.sh.base⟩, a.po.map (fun e => ⟨e.p, e.δ + ext.length⟩)⟩

def cstOf (zp : Node) : List (Fin 3) :=
  ((freeIdx (loOf m) zp).filter (fun e => m - 3 < e.1)).map (·.2)

def extOf (zp : Node) : List (Fin 3) :=
  ((freeIdx (loOf m) zp).filter (fun e => e.1 ≤ m - 3)).map (·.2)

def partSII (zp : Node) : Terms V :=
  let N := I.toNum
  let lo := loOf m
  let W := WOf m
  let φ := m % 2
  let c := 1 - φ
  let E := Eof I m
  let W0 := descs lo W φ 0
  let one := N.nat 1
  let tmu2 := N.add I.twoMu I.twoMu
  let cst := cstOf m zp
  let b8 : Terms V := W0.flatMap (fun w =>
    (toTerms cst (finish I (E w zp) w zp (mirA m prev w) c (some c) one)).map
      (fun t => (t.1, addx (extOf m zp) t.2)))
  let b9 : Terms V := (prev.SI.get (condOf lo zp)).map
    (fun a => (cst, addx (extOf m zp) ⟨N.add tmu2 a.κ, a.sh, a.po⟩))
  b8 ++ b9

def βAof : List V :=
  (descs (loOf m) (WOf m) (m % 2) 2).flatMap (fun w =>
    let τ := condOf (loOf m) w
    (prev.F.get τ).flatMap (fun a1 => (prev.SI.get τ).map (fun a2 =>
      I.toNum.add (I.toNum.add a1.κ a2.κ)
        (I.lb (1 - m % 2) 0 a1.sh (a1.po ++ [⟨0, 0⟩] ++ a2.po.reverse) a2.sh))))

theorem mkStep_F : (mkStep I m prev).F =
    ((descs (loOf m) (WOf m) (1 - m % 2) 2).map (partFSI I m prev)).flatMap (·.1) := rfl
theorem mkStep_SI : (mkStep I m prev).SI =
    ((descs (loOf m) (WOf m) (1 - m % 2) 2).map (partFSI I m prev)).flatMap (·.2) := rfl
theorem mkStep_SII : (mkStep I m prev).SII =
    (descs (loOf m) (WOf m) (m % 2) 2).flatMap (partSII I m prev) := rfl
theorem mkStep_βA : (mkStep I m prev).βA = βAof I m prev := rfl
theorem mkStep_det : (mkStep I m prev).det = I.toNum.add prev.β (I.toNum.add I.twoMu I.twoMu) := rfl

end Defs

/-! ## Membership of terms -/

theorem mem_toTerms {cond : List (Fin 3)} {L : List (V × Option (Shape × List Ev))} {t : V × Option (Shape × List Ev)}
    (ht : t ∈ L) {s : Shape} {po : List Ev} (hs : t.2 = some (s, po)) :
    (cond, (⟨t.1, s, po⟩ : Anch V)) ∈ toTerms cond L :=
  List.mem_filterMap.mpr ⟨t, ht, by simp [hs]⟩

section Mem
variable {I : Inst V} {m : ℕ} {prev : Tbl V} {zp : Node}
  (hzp : zp ∈ descs (loOf m) (WOf m) (1 - m % 2) 2)
include hzp

theorem mem_b1 {a : Anch V} (ha : a ∈ prev.SII.get (condOf (loOf m) zp)) :
    ((2 : Fin 3) :: condOf (loOf m) zp,
      (⟨I.toNum.add (I.toNum.add (I.toNum.nat 1) prev.β) a.κ, a.sh, a.po⟩ : Anch V)) ∈ (mkStep I m prev).F := by
  rw [mkStep_F]
  refine List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨zp, hzp, rfl⟩, ?_⟩
  simp only [partFSI, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨a, ha, rfl⟩)))

theorem mem_b2 {w1 w2 : Node} (h1 : w1 ∈ descs (loOf m) (WOf m) (m % 2) 2)
    (h2 : w2 ∈ descs (loOf m) (WOf m) (m % 2) 0) {t : V × Option (Shape × List Ev)}
    (ht : t ∈ finish I (reduce I.toNum pairCode (junc I.toNum I.tcX w2 (Eof I m w1 w2) (Eof I m w2 zp)
      I.toNum.zero)) w1 zp (prev.F.get (condOf (loOf m) w1)) (1 - m % 2) (some (m % 2)) (I.toNum.nat 2))
    {s : Shape} {po : List Ev} (hs : t.2 = some (s, po)) :
    ((2 : Fin 3) :: condOf (loOf m) zp, (⟨t.1, s, po⟩ : Anch V)) ∈ (mkStep I m prev).F := by
  rw [mkStep_F]
  refine List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨zp, hzp, rfl⟩, ?_⟩
  simp only [partFSI, List.mem_append]
  refine Or.inl (Or.inl (Or.inr ?_))
  exact List.mem_flatMap.mpr ⟨w1, h1, List.mem_flatMap.mpr ⟨w2, h2, mem_toTerms ht hs⟩⟩

theorem mem_b3 {w : Node} (h1 : w ∈ descs (loOf m) (WOf m) (m % 2) 2) {t : V × Option (Shape × List Ev)}
    (ht : t ∈ finish I (Eof I m w zp) w zp (prev.F.get (condOf (loOf m) w)) (1 - m % 2) (some (m % 2))
      (I.toNum.nat 1))
    {s : Shape} {po : List Ev} (hs : t.2 = some (s, po)) :
    ((1 : Fin 3) :: condOf (loOf m) zp, (⟨t.1, s, po⟩ : Anch V)) ∈ (mkStep I m prev).F := by
  rw [mkStep_F]
  refine List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨zp, hzp, rfl⟩, ?_⟩
  simp only [partFSI, List.mem_append]
  exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨w, h1, mem_toTerms ht hs⟩))

theorem mem_b4 {w : Node} (h1 : w ∈ descs (loOf m) (WOf m) (m % 2) 0) {t : V × Option (Shape × List Ev)}
    (ht : t ∈ finish I (Eof I m w zp) w zp (mirA m prev w) (1 - m % 2) (some (m % 2))
      (I.toNum.add (I.toNum.nat 2) prev.β))
    {s : Shape} {po : List Ev} (hs : t.2 = some (s, po)) :
    ((1 : Fin 3) :: condOf (loOf m) zp, (⟨t.1, s, po⟩ : Anch V)) ∈ (mkStep I m prev).F := by
  rw [mkStep_F]
  refine List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨zp, hzp, rfl⟩, ?_⟩
  simp only [partFSI, List.mem_append]
  exact Or.inr (List.mem_flatMap.mpr ⟨w, h1, mem_toTerms ht hs⟩)

theorem mem_b5 {a : Anch V} (ha : a ∈ prev.SII.get (condOf (loOf m) zp)) :
    ((1 : Fin 3) :: condOf (loOf m) zp, a) ∈ (mkStep I m prev).SI := by
  rw [mkStep_SI]
  refine List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨zp, hzp, rfl⟩, ?_⟩
  simp only [partFSI, List.mem_append]
  exact Or.inl (Or.inl (List.mem_map.mpr ⟨a, ha, rfl⟩))

theorem mem_b6 {w : Node} (h1 : w ∈ descs (loOf m) (WOf m) (m % 2) 0) {t : V × Option (Shape × List Ev)}
    (ht : t ∈ finish I (Eof I m w zp) w zp (mirA m prev w) (1 - m % 2) (some (m % 2)) (I.toNum.nat 1))
    {s : Shape} {po : List Ev} (hs : t.2 = some (s, po)) :
    ((2 : Fin 3) :: condOf (loOf m) zp, (⟨t.1, s, po⟩ : Anch V)) ∈ (mkStep I m prev).SI := by
  rw [mkStep_SI]
  refine List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨zp, hzp, rfl⟩, ?_⟩
  simp only [partFSI, List.mem_append]
  exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨w, h1, mem_toTerms ht hs⟩))

theorem mem_b7 {a : Anch V} (ha : a ∈ prev.SII.get (condOf (loOf m) zp)) :
    ((2 : Fin 3) :: condOf (loOf m) zp,
      (⟨I.toNum.add (I.toNum.add I.twoMu I.twoMu) a.κ, a.sh, a.po⟩ : Anch V)) ∈ (mkStep I m prev).SI := by
  rw [mkStep_SI]
  refine List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨zp, hzp, rfl⟩, ?_⟩
  simp only [partFSI, List.mem_append]
  exact Or.inr (List.mem_map.mpr ⟨a, ha, rfl⟩)

end Mem

section MemII
variable {I : Inst V} {m : ℕ} {prev : Tbl V} {zp : Node}
  (hzp : zp ∈ descs (loOf m) (WOf m) (m % 2) 2)
include hzp

theorem mem_b8 {w : Node} (h1 : w ∈ descs (loOf m) (WOf m) (m % 2) 0) {t : V × Option (Shape × List Ev)}
    (ht : t ∈ finish I (Eof I m w zp) w zp (mirA m prev w) (1 - m % 2) (some (1 - m % 2)) (I.toNum.nat 1))
    {s : Shape} {po : List Ev} (hs : t.2 = some (s, po)) :
    (cstOf m zp, addx (extOf m zp) (⟨t.1, s, po⟩ : Anch V)) ∈ (mkStep I m prev).SII := by
  rw [mkStep_SII]
  refine List.mem_flatMap.mpr ⟨zp, hzp, ?_⟩
  simp only [partSII, List.mem_append]
  refine Or.inl (List.mem_flatMap.mpr ⟨w, h1, List.mem_map.mpr ⟨_, mem_toTerms ht hs, rfl⟩⟩)

theorem mem_b9 {a : Anch V} (ha : a ∈ prev.SI.get (condOf (loOf m) zp)) :
    (cstOf m zp, addx (extOf m zp) (⟨I.toNum.add (I.toNum.add I.twoMu I.twoMu) a.κ, a.sh, a.po⟩ : Anch V))
      ∈ (mkStep I m prev).SII := by
  rw [mkStep_SII]
  refine List.mem_flatMap.mpr ⟨zp, hzp, ?_⟩
  simp only [partSII, List.mem_append]
  exact Or.inr (List.mem_map.mpr ⟨a, ha, rfl⟩)

theorem mem_βA {a1 a2 : Anch V} (h1 : a1 ∈ prev.F.get (condOf (loOf m) zp))
    (h2 : a2 ∈ prev.SI.get (condOf (loOf m) zp)) :
    I.toNum.add (I.toNum.add a1.κ a2.κ)
      (I.lb (1 - m % 2) 0 a1.sh (a1.po ++ [⟨0, 0⟩] ++ a2.po.reverse) a2.sh) ∈ (mkStep I m prev).βA := by
  rw [mkStep_βA]
  exact List.mem_flatMap.mpr ⟨zp, hzp, List.mem_flatMap.mpr ⟨a1, h1, List.mem_map.mpr ⟨a2, h2, rfl⟩⟩⟩

end MemII

/-! ## Window nodes of states -/

def nodeOf (X : ℕ) (j : Fin 3) (W : ℕ) (w : List Peg) : Node := ⟨.g X j, (w.take W).map pf⟩

theorem PW_of_inG {X : ℕ} {j : Fin 3} (hX : X < 2) : ∀ w : List Peg, InG X j w → PW (gG X j) w
  | [], _ => trivial
  | a :: w, h => by
    obtain ⟨h1, h2, h3⟩ := inG_cons hX h
    refine ⟨?_, PW_of_inG hX w h1⟩
    unfold gG
    split_ifs with hc
    · exact h2 hc
    · exact h3 hc

theorem node_of_inG {X : ℕ} {j : Fin 3} {lo W : ℕ} {w : List Peg} (hX : X < 2) (hj : j ≠ 1)
    (hw : w.length = lo + W) (h : InG X j w) :
    nodeOf X j W w ∈ descs lo W X j ∧ Match lo (nodeOf X j W w) w ∧ (nodeOf X j W w).dig.length = W ∧
      KindOK (nodeOf X j W w) := by
  have hl : ((w.take W).map pf).length = W := by simp; omega
  have hd : (w.drop W).length = lo := by simp; omega
  refine ⟨?_, ⟨by simp [nodeOf, hl, hw], by simp [nodeOf, hl], ?_⟩, hl, ?_⟩
  · have := mem_digs hj (w.take W) (w.drop W) hd (by rw [List.take_append_drop]; exact PW_of_inG hX w h)
    simp only [List.length_take] at this
    rw [show min W w.length = W by omega] at this
    exact List.mem_map.mpr ⟨_, this, rfl⟩
  · simp only [nodeOf, hl, KindW]; exact inG_drop hX W w h
  · intro X' j' hk; simp [nodeOf] at hk; omega

theorem node_eq {lo W X : ℕ} {j : Fin 3} {U : Node} {w : List Peg} (hU : U ∈ descs lo W X j)
    (hm : Match lo U w) (hd : U.dig.length = W) : U = nodeOf X j W w := by
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp hU
  have := hm.2.1
  simp only at hd this
  rw [hd] at this
  simp [nodeOf, this]

theorem cond_take {X lo W : ℕ} (hX : X < 2) (j : Fin 3) {w : List Peg} (hw : w.length = lo + W) :
    (prX (1 - X) w).take (ndc (1 - X) (lo + W) - ndc (1 - X) lo) = condOf lo (nodeOf X j W w) := by
  have e := cond_app (lo := lo) hX j W w hw
  have hl := congrArg List.length e
  rw [List.length_append, prX_length hw, prX_length (by simp; omega : (w.drop W).length = lo)] at hl
  rw [← e]
  exact List.take_left' (by omega)

theorem tok_node {X : ℕ} (hX : X < 2) (j : Fin 3) (W : ℕ) (w : List Peg) :
    tok (nodeOf X j W w) X = .cl [] j j [] := by
  simp [tok, nodeOf]

end PE


end Mehiri
