/-
  Step soundness (Proposition E), part 1: soundness of the three-peg helpers used by the step:
  `Inst.lb` (lower bound), `Inst.ub` (upper bound with a witness walk), domination, `stripTail`,
  the extension of anchors (B8, B9), and the mirror of a shape.
-/
import Mehiri2.E3
import Mehiri2.LbSound
import Mehiri.Anchor

namespace Mehiri

namespace PE

variable {V : Type}

/-! ## Lower bound `Inst.lb` -/

theorem tcOK_of {I : Inst V} {ev : V → ℚ} {m : ℕ} (hI : InstOK I ev m) : TcOK ev I.tcX (loOf m) := by
  intro X a es b L hX hw
  have := hI.tc X 0 a es b L hX (by omega) (by simpa using hw)
  simpa [Inst.tcX] using this

theorem lb_sound {I : Inst V} {ev : V → ℚ} {m : ℕ} (hI : InstOK I ev m) {X : ℕ} (hX : X < 2)
    {x y : Shape} {es : List Ev} {L : ℕ}
    (hw : EW (x.cfg (ndc X (loOf m))) es (y.cfg (ndc X (loOf m))) L) : ev (I.lb X 0 x es y) ≤ L := by
  unfold Inst.lb
  split_ifs with hf
  · rw [hI.num.zero]; exact Nat.cast_nonneg L
  · simp only [Bool.not_eq_true', Bool.not_eq_false, Inst.fits, Bool.and_eq_true,
      decide_eq_true_eq] at hf
    have hm := hI.hmin X 0 hX
    set H := ndc X (loOf m) with hH
    have horc : OrcOK ev (I.orc X 0) H := by
      intro d a es b L' hd hw'
      unfold Inst.orc
      apply hI.tc X (0 - d) a es b L' hX (by omega)
      have e : ((ndc X (loOf m) : ℤ) + (0 - (d : ℤ))).toNat = H - d := by omega
      rw [e]; exact hw'
    exact lbW_sound I.toNum ev hI.num (I.orc X 0) H horc _ 0 x es y L (Nat.zero_le _)
      (by omega) (by omega) (by simpa using hw)

/-! ## Upper bound `ubD` -/

section UB
variable (N : Num V) (ev : V → ℚ) (hN : NumOK N ev)
include hN

theorem ubD_sound (td : ℕ → V) (H : ℕ) (htd : ∀ d, d ≤ H → (2 : ℚ) ^ (H - d) - 1 ≤ ev (td d)) :
    ∀ f dp x y, dp ≤ H → x.top.length ≤ H - dp → y.top.length ≤ H - dp →
      max x.top.length y.top.length ≤ f →
      ∃ L, Reach al3 (x.cfg (H - dp)) (y.cfg (H - dp)) L ∧ (L : ℚ) ≤ ev (ubD N td f dp x y) := by
  intro f
  induction f with
  | zero =>
    intro dp x y hdp hx hy hf
    obtain ⟨xt, a⟩ := x
    obtain ⟨yt, b⟩ := y
    have hf1 := le_trans (le_max_left _ _) hf
    have hf2 := le_trans (le_max_right _ _) hf
    have h1 : xt = [] := List.eq_nil_of_length_eq_zero (by simpa using hf1)
    have h2 : yt = [] := List.eq_nil_of_length_eq_zero (by simpa using hf2)
    subst h1 h2
    rw [ubD.eq_1]
    split_ifs with hab
    · subst hab; exact ⟨0, Reach.refl _, by rw [hN.zero]; simp⟩
    · refine ⟨2 ^ (H - dp) - 1, by simpa [Shape.cfg] using tower_reach (H - dp) hab, ?_⟩
      have := htd dp hdp
      have h1 : 1 ≤ 2 ^ (H - dp) := Nat.one_le_two_pow
      push_cast [h1]; linarith
  | succ f ih =>
    intro dp x y hdp hx hy hf
    by_cases hxy : ∃ a b, x = ⟨[], a⟩ ∧ y = ⟨[], b⟩
    · obtain ⟨a, b, rfl, rfl⟩ := hxy
      rw [ubD.eq_1]
      split_ifs with hab
      · subst hab; exact ⟨0, Reach.refl _, by rw [hN.zero]; simp⟩
      · refine ⟨2 ^ (H - dp) - 1, by simpa [Shape.cfg] using tower_reach (H - dp) hab, ?_⟩
        have := htd dp hdp
        have h1 : 1 ≤ 2 ^ (H - dp) := Nat.one_le_two_pow
        push_cast [h1]; linarith
    rw [ubD.eq_3 N td dp x y f (fun a b h1 h2 => hxy ⟨a, b, h1, h2⟩)]
    have he1 : 1 ≤ max x.top.length y.top.length := by
      rcases x with ⟨_ | _, a⟩ <;> rcases y with ⟨_ | _, b⟩ <;> simp_all
    set e := max x.top.length y.top.length with he
    set xs : Shape := ⟨(padShape x e).top.tail, x.base⟩ with hxs
    set ys : Shape := ⟨(padShape y e).top.tail, y.base⟩ with hys
    set p := (padShape x e).top.headD 0 with hp
    set q := (padShape y e).top.headD 0 with hq
    have hH : H - dp = H - (dp + 1) + 1 := by omega
    have hxe : x.top.length ≤ e := le_max_left _ _
    have hye : y.top.length ≤ e := le_max_right _ _
    have heH : e ≤ H - (dp + 1) + 1 := by omega
    have hxs_len : xs.top.length ≤ H - (dp + 1) := by
      simp only [hxs, List.length_tail, padShape_top_length hxe]; omega
    have hys_len : ys.top.length ≤ H - (dp + 1) := by
      simp only [hys, List.length_tail, padShape_top_length hye]; omega
    have hxs_f : xs.top.length ≤ f := by
      simp only [hxs, List.length_tail, padShape_top_length hxe]; omega
    have hys_f : ys.top.length ≤ f := by
      simp only [hys, List.length_tail, padShape_top_length hye]; omega
    have hcx : x.cfg (H - dp) = p :: xs.cfg (H - (dp + 1)) := by
      rw [hH]; exact cfg_pad x e _ he1 hxe heH
    have hcy : y.cfg (H - dp) = q :: ys.cfg (H - (dp + 1)) := by
      rw [hH]; exact cfg_pad y e _ he1 hye heH
    rw [hcx, hcy]
    have hdp1 : dp + 1 ≤ H := by omega
    have htw : ∀ l : Fin 3, (Shape.tw l).top.length ≤ H - (dp + 1) := fun l => by simp [Shape.tw]
    have htwf : ∀ l : Fin 3, (Shape.tw l).top.length ≤ f := fun l => by simp [Shape.tw]
    split_ifs with hpq
    · obtain ⟨L, hL, hle⟩ := ih (dp + 1) xs ys hdp1 hxs_len hys_len (max_le hxs_f hys_f)
      rw [hpq]
      exact ⟨L, hL.lift q, hle⟩
    · have hr := third_ne hpq
      -- route one: xs → tower r, move p → q, tower r → ys
      have one : ∃ L, Reach al3 (p :: xs.cfg (H - (dp + 1))) (q :: ys.cfg (H - (dp + 1))) L ∧
          (L : ℚ) ≤ ev (N.add (ubD N td f (dp + 1) xs (Shape.tw (third p q)))
            (N.add (N.nat 1) (ubD N td f (dp + 1) (Shape.tw (third p q)) ys))) := by
        obtain ⟨L1, h1, i1⟩ := ih (dp + 1) xs (Shape.tw (third p q)) hdp1 hxs_len (htw _)
          (max_le hxs_f (htwf _))
        obtain ⟨L2, h2, i2⟩ := ih (dp + 1) (Shape.tw (third p q)) ys hdp1 (htw _) hys_len
          (max_le (htwf _) hys_f)
        rw [tw_cfg] at h1 h2
        have hl := headLegal_rep (H - (dp + 1)) hpq hr.1 hr.2
        refine ⟨L1 + (L2 + 1), (h1.lift p).trans (Reach.step (Step.head hl) (h2.lift q)), ?_⟩
        rw [hN.add, hN.add, hN.nat]; push_cast; linarith
      have two : ∃ L, Reach al3 (p :: xs.cfg (H - (dp + 1))) (q :: ys.cfg (H - (dp + 1))) L ∧
          (L : ℚ) ≤ ev (N.add (ubD N td f (dp + 1) xs (Shape.tw q))
            (N.add (N.nat 2) (N.add (td (dp + 1)) (ubD N td f (dp + 1) (Shape.tw p) ys)))) := by
        obtain ⟨L1, h1, i1⟩ := ih (dp + 1) xs (Shape.tw q) hdp1 hxs_len (htw _)
          (max_le hxs_f (htwf _))
        obtain ⟨L2, h2, i2⟩ := ih (dp + 1) (Shape.tw p) ys hdp1 (htw _) hys_len
          (max_le (htwf _) hys_f)
        rw [tw_cfg] at h1 h2
        set g := H - (dp + 1)
        have hl1 := headLegal_rep g (hr.1.symm) (Ne.symm hpq) (hr.2.symm)
        have hl2 := headLegal_rep g hr.2 (fun h => hr.1 h.symm) hpq
        have ht := tower_reach g (Ne.symm hpq)
        have i3 := htd (dp + 1) hdp1
        refine ⟨L1 + (((2 ^ g - 1) + (L2 + 1)) + 1),
          (h1.lift p).trans (Reach.step (Step.head hl1)
            ((ht.lift (third p q)).trans (Reach.step (Step.head hl2) (h2.lift q)))), ?_⟩
        have h1' : 1 ≤ 2 ^ g := Nat.one_le_two_pow
        rw [hN.add, hN.add, hN.add, hN.nat]; push_cast [h1']; linarith
      dsimp only
      split
      · exact one
      · exact two

end UB

theorem ub_sound {I : Inst V} {ev : V → ℚ} {m : ℕ} (hI : InstOK I ev m) {X : ℕ} (hX : X < 2)
    {off : ℤ} {H : ℕ} (hH : (ndc X (loOf m) : ℤ) + off = H) {x y : Shape}
    (hx : x.top.length ≤ H) (hy : y.top.length ≤ H) :
    ∃ L, Reach al3 (x.cfg H) (y.cfg H) L ∧ (L : ℚ) ≤ ev (I.ub X off x y) := by
  have htd : ∀ d, d ≤ H → (2 : ℚ) ^ (H - d) - 1 ≤ ev ((fun d : ℕ => I.td X (off - d)) d) := by
    intro d hd
    have := hI.td X (off - d) hX (by omega)
    have e : ((ndc X (loOf m) : ℤ) + (off - (d : ℤ))).toNat = H - d := by omega
    rw [e] at this; exact this
  have := ubD_sound I.toNum ev hI.num _ H htd (x.top.length + y.top.length + 1) 0 x y
    (Nat.zero_le _) (by omega) (by omega) (by omega)
  simpa [Inst.ub] using this

/-! ## Domination -/

theorem subseqB_sublist : ∀ (a b : List Ev), subseqB a b = true → List.Sublist a b
  | [], _, _ => List.nil_sublist _
  | _ :: _, [], h => by simp [subseqB] at h
  | x :: as, y :: bs, h => by
    unfold subseqB at h
    split_ifs at h with hxy
    · subst hxy; exact (subseqB_sublist as bs h).cons_cons x
    · exact (subseqB_sublist (x :: as) bs h).cons y

/-- a dominated term transfers its bound to the dominating anchor -/
theorem dom_sound {I : Inst V} {ev : V → ℚ} {m : ℕ} (hI : InstOK I ev m) {X : ℕ} (hX : X < 2)
    {off : ℤ} {H : ℕ} (hH : (ndc X (loOf m) : ℤ) + off = H) {a t : Anch V}
    (hd : dominates I X off a t = true) {zl : List (Fin 3)} {L : ℕ} {D : ℚ}
    (hw : EW (t.sh.cfg H) t.po zl L) (hb : ev t.κ + L ≤ D) :
    ∃ L', EW (a.sh.cfg H) a.po zl L' ∧ ev a.κ + L' ≤ D := by
  simp only [dominates, Inst.fits, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨hfa, hft⟩, hsub⟩, hle⟩ := hd
  have hm := hI.hmin X off hX
  obtain ⟨L0, hr, hL0⟩ := ub_sound hI hX hH (x := a.sh) (y := t.sh) (by omega) (by omega)
  refine ⟨L0 + L, (EW.reach_trans hr hw).sublist (subseqB_sublist _ _ hsub), ?_⟩
  have := hI.num.le _ _ hle
  rw [hI.num.add] at this
  push_cast; linarith

theorem domAll_sound {I : Inst V} {ev : V → ℚ} {m : ℕ} (hI : InstOK I ev m) {X : ℕ} (hX : X < 2)
    {off : ℤ} {H : ℕ} (hH : (ndc X (loOf m) : ℤ) + off = H) {P : Prof V} {T : Terms V}
    (hd : domAll I P X off T = true) {t : List (Fin 3) × Anch V} (ht : t ∈ T)
    {zl : List (Fin 3)} {L D : ℕ} (hw : EW (t.2.sh.cfg H) t.2.po zl L) (hb : ev t.2.κ + L ≤ D) :
    PsiOK ev P H t.1 zl D := by
  unfold domAll at hd
  rw [List.all_eq_true] at hd
  obtain ⟨a, ha, hda⟩ := List.any_eq_true.mp (hd t ht)
  obtain ⟨L', h1, h2⟩ := dom_sound hI hX hH hda hw (by exact_mod_cast hb)
  exact ⟨a, ha, L', h1, h2⟩

/-! ## `stripTail`, extension, mirror -/

theorem dropP0_suffix : ∀ l : List Ev, dropP0 l <:+ l
  | [] => List.suffix_refl _
  | e :: es => by
    rw [dropP0]
    split
    · exact (dropP0_suffix es).trans (List.suffix_cons e es)
    · exact List.suffix_refl _

theorem stripTail_sublist (es : List Ev) : List.Sublist (stripTail es) es := by
  unfold stripTail
  have h1 := (dropP0_suffix (evNorm es).reverse).sublist.reverse
  rw [List.reverse_reverse] at h1
  exact h1.trans (evNorm_sublist es)

theorem cfg_ext (ext : List (Fin 3)) (s : Shape) (h : ℕ) :
    (⟨ext ++ s.top, s.base⟩ : Shape).cfg (ext.length + h) = ext ++ s.cfg h := by
  simp only [Shape.cfg, List.length_append, List.append_assoc]
  congr 3; omega

theorem EW.liftN : ∀ (ext : List (Fin 3)) {u v : List (Fin 3)} {es : List Ev} {L : ℕ},
    EW u es v L → EW (ext ++ u) (es.map fun e => ⟨e.p, e.δ + ext.length⟩) (ext ++ v) L
  | [], u, v, es, L, h => by
    have : (es.map fun e : Ev => (⟨e.p, e.δ + 0⟩ : Ev)) = es := by
      conv_rhs => rw [← List.map_id es]
      rfl
    simpa [this] using h
  | a :: ext, u, v, es, L, h => by
    have := (EW.liftN ext h).lift a
    rw [List.map_map] at this
    have e : ((fun e : Ev => (⟨e.p, e.δ + 1⟩ : Ev)) ∘ fun e : Ev => (⟨e.p, e.δ + ext.length⟩ : Ev)) =
        fun e : Ev => (⟨e.p, e.δ + (a :: ext).length⟩ : Ev) := by
      funext e; simp; omega
    rw [e] at this
    simpa using this

/-- the extension of an anchor by explicit digits (`addx` of `mkStep`, (W5)) -/
theorem ext_sound (ext : List (Fin 3)) {s : Shape} {po : List Ev} {zl : List (Fin 3)} {h L : ℕ}
    (hw : EW (s.cfg h) po zl L) :
    EW ((⟨ext ++ s.top, s.base⟩ : Shape).cfg (ext.length + h))
      (po.map fun e => ⟨e.p, e.δ + ext.length⟩) (ext ++ zl) L := by
  rw [cfg_ext]; exact EW.liftN ext hw

theorem cfg_mir (s : Shape) (h : ℕ) : (s.cfg h).map sw3 = s.mir.cfg h := by
  simp [Shape.cfg, Shape.mir, List.map_replicate]

theorem map_sw3_sw3 (l : List (Fin 3)) : (l.map sw3).map sw3 = l := by
  simp [List.map_map, Function.comp_def, sw3_sw3]

/-- the mirror of an anchor bound -/
theorem anch_mir {a : Anch V} {h : ℕ} {zl : List (Fin 3)} {L : ℕ}
    (hw : EW (a.sh.cfg h) a.po (zl.map sw3) L) : EW (a.mir.sh.cfg h) a.mir.po zl L := by
  have := hw.mirror
  rw [cfg_mir, map_sw3_sw3] at this
  exact this

end PE

end Mehiri
