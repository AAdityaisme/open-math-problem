/-
  The step at level `m + 2` is the same computation as at level `m` (for `m ≥ 4`): the level enters only
  through parities and through differences of disc labels.  Used to run one symbolic check per parity.
-/
import Mehiri2.CompStep

namespace Mehiri

variable {V : Type}

theorem digs_shift (lo X : ℕ) (j : Fin 3) : ∀ w, digs (lo + 2) X j w = digs lo X j w
  | 0 => rfl
  | w + 1 => by
      simp only [digs, digs_shift lo X j w]
      have : (lo + 2 + w + 1) % 2 = (lo + w + 1) % 2 := by omega
      rw [this]

theorem descs_shift (lo w X : ℕ) (j : Fin 3) : descs (lo + 2) w X j = descs lo w X j := by
  simp only [descs, digs_shift]

theorem gate_shift (lo w : ℕ) (p q : Fin 3) : gate (lo + 2) w p q = gate lo w p q := by
  simp only [gate, descs_shift]
  have : (lo + 2 + w + 1) % 2 = (lo + w + 1) % 2 := by omega
  rw [this]

theorem allNodes_shift (lo w : ℕ) : allNodes (lo + 2) w = allNodes lo w := by
  simp only [allNodes, descs_shift]

section
variable (N : Num V) (tcX : ℕ → Fin 3 → List Ev → Fin 3 → V)

theorem expand_shift (lo w : ℕ) (look : Look V) : expand N tcX (lo + 2) w look = expand N tcX lo w look := by
  funext X Y
  simp only [expand, gate_shift]

theorem lookAt_shift (lo : ℕ) : ∀ w, lookAt N tcX (lo + 2) w = lookAt N tcX lo w
  | 0 => rfl
  | w + 1 => by
      simp only [lookAt, lookAt_shift lo w, allNodes_shift, expand_shift]

theorem topE_shift (lo W : ℕ) (look : Look V) : topE N tcX (lo + 2) W look = topE N tcX lo W look := by
  funext X Y
  cases W <;> simp only [topE, expand_shift]

end

theorem freeIdx_shift (lo : ℕ) (Nd : Node) :
    freeIdx (lo + 2) Nd = (freeIdx lo Nd).map (fun e => (e.1 + 2, e.2)) := by
  unfold freeIdx
  cases Nd.kind with
  | sep => rfl
  | g X j =>
    simp only
    rw [List.map_filterMap]
    apply List.filterMap_congr
    intro e _
    have : (lo + 2 + e.1 + 1) % 2 = (lo + e.1 + 1) % 2 := by omega
    rw [this]
    split_ifs <;> simp <;> omega

theorem condOf_shift (lo : ℕ) (Nd : Node) : condOf (lo + 2) Nd = condOf lo Nd := by
  simp only [condOf, freeIdx_shift, List.map_map]
  rfl

theorem filter_shift (L : List (ℕ × Fin 3)) (P : ℕ → Bool) :
    ((L.map (fun e => (e.1 + 2, e.2))).filter (fun e => P e.1)).map (·.2) =
      (L.filter (fun e => P (e.1 + 2))).map (·.2) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    split_ifs <;> simp_all

theorem mkStep_shift (I : Inst V) (m : ℕ) (hm : 4 ≤ m) (prev : Tbl V) :
    mkStep I (m + 2) prev = mkStep I m prev := by
  have hlo : loOf (m + 2) = loOf m + 2 := by unfold loOf; omega
  have hW : WOf (m + 2) = WOf m := by unfold WOf loOf; omega
  have hφ : (m + 2) % 2 = m % 2 := by omega
  unfold mkStep
  simp only [hlo, hW, hφ, descs_shift, condOf_shift, lookAt_shift, topE_shift, freeIdx_shift]
  have h1 : ∀ e : ℕ × Fin 3, (decide (m + 2 - 3 < e.1 + 2)) = decide (m - 3 < e.1) := by
    intro e; simp only [decide_eq_decide]; omega
  have h2 : ∀ e : ℕ × Fin 3, (decide (e.1 + 2 ≤ m + 2 - 3)) = decide (e.1 ≤ m - 3) := by
    intro e; simp only [decide_eq_decide]; omega
  simp only [List.filter_map, List.map_map, Function.comp_def, h1, h2]

theorem checkStep_shift (I : Inst V) (m : ℕ) (hm : 4 ≤ m) (prev cur : Tbl V) :
    checkStep I (m + 2) prev cur = checkStep I m prev cur := by
  unfold checkStep
  rw [mkStep_shift I m hm]
  have hφ : (m + 2) % 2 = m % 2 := by omega
  have hs : siiOff (m + 2) = siiOff m := by unfold siiOff; split_ifs <;> omega
  have ho : objCond (m + 2) = objCond m := by unfold objCond; split_ifs <;> first | rfl | omega
  rw [hφ, hs, ho]

end Mehiri
