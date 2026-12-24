/-
  Step soundness (Proposition E), part 5: first legs (claims of the previous table, read at level `m`)
  and second legs (E-table entries, junctions, completion).
-/
import Mehiri2.PEStep

namespace Mehiri

namespace PE

variable {V : Type}

section Legs
variable {I : Inst V} {ev : V → ℚ} {m : ℕ} (hm : 1 ≤ m) {prev : Tbl V}
  (hprev : TblOK ev (m - 1) prev)
include hm hprev

theorem legF (j : Fin 3) {w : List Peg} {k : ℕ} (hv : Valid allowed w) (hl : w.length = m - 1)
    (hg : InG (m % 2) 2 w) (hr : Reach allowed (start (m - 1)) w k) :
    ∃ an ∈ prev.F.get (condOf (loOf m) (nodeOf (m % 2) j (WOf m) w)), ∃ LA,
      EW (an.sh.cfg (ndc (1 - m % 2) (loOf m))) an.po (prX (1 - m % 2) (w.drop (WOf m))) LA ∧
        ev an.κ + LA ≤ k := by
  have e1 : 1 - (m - 1) % 2 = m % 2 := by omega
  have e2 : (m - 1) % 2 = 1 - m % 2 := by omega
  have h := hprev.F w k hv hl (by rw [e1]; exact hg) hr
  rw [e2, lvl_drop hm hl, lvl_ndc] at h
  have hc := cond_take (X := m % 2) (lo := loOf m) (W := WOf m) (by omega) j (w := w)
    (by rw [hl, lvl_W])
  rw [lvl_W] at hc
  rw [hc] at h
  obtain ⟨an, han, L, hw, hb⟩ := h
  exact ⟨an, han, L, hw, hb⟩

theorem legSI (j : Fin 3) {w : List Peg} {k : ℕ} (hv : Valid allowed w) (hl : w.length = m - 1)
    (hg : InG (m % 2) 2 w) (hr : Reach allowed (sep (m - 1)) w k) :
    ∃ an ∈ prev.SI.get (condOf (loOf m) (nodeOf (m % 2) j (WOf m) w)), ∃ LA,
      EW (an.sh.cfg (ndc (1 - m % 2) (loOf m))) an.po (prX (1 - m % 2) (w.drop (WOf m))) LA ∧
        ev an.κ + LA ≤ k := by
  have e1 : 1 - (m - 1) % 2 = m % 2 := by omega
  have e2 : (m - 1) % 2 = 1 - m % 2 := by omega
  have h := hprev.SI w k hv hl (by rw [e1]; exact hg) hr
  rw [e2, lvl_drop hm hl, lvl_ndc] at h
  have hc := cond_take (X := m % 2) (lo := loOf m) (W := WOf m) (by omega) j (w := w)
    (by rw [hl, lvl_W])
  rw [lvl_W] at hc
  rw [hc] at h
  obtain ⟨an, han, L, hw, hb⟩ := h
  exact ⟨an, han, L, hw, hb⟩

theorem legSImir {w : List Peg} {k : ℕ} (hv : Valid allowed w) (hl : w.length = m - 1)
    (hg : InG (m % 2) 0 w) (hr : Reach allowed (sep (m - 1)) w k) :
    ∃ an ∈ mirA m prev (nodeOf (m % 2) 0 (WOf m) w), ∃ LA,
      EW (an.sh.cfg (ndc (1 - m % 2) (loOf m))) an.po (prX (1 - m % 2) (w.drop (WOf m))) LA ∧
        ev an.κ + LA ≤ k := by
  have hr' := reach_swP hr
  rw [swP_sep] at hr'
  obtain ⟨an, han, LA, hw, hb⟩ := legSI hm hprev 2 (valid_swP hv) (by simpa using hl) (inG_swP hg) hr'
  have hc1 := cond_take (X := m % 2) (lo := loOf m) (W := WOf m) (by omega) 2 (w := w.map swP)
    (by rw [List.length_map, hl, lvl_W])
  have hc2 := cond_take (X := m % 2) (lo := loOf m) (W := WOf m) (by omega) 0 (w := w)
    (by rw [hl, lvl_W])
  rw [prX_swP, ← List.map_take, hc2] at hc1
  rw [← hc1] at han
  rw [← List.map_drop, prX_swP] at hw
  refine ⟨an.mir, List.mem_map.mpr ⟨an, han, rfl⟩, LA, anch_mir hw, hb⟩

theorem legSII (j : Fin 3) {z : List Peg} {k : ℕ} (hv : Valid allowed z) (hl : z.length = m - 1)
    (hg : InG (1 - m % 2) 2 z) (hr : Reach allowed (sep (m - 1)) z k) :
    ∃ an ∈ prev.SII.get (condOf (loOf m) (nodeOf (1 - m % 2) j (WOf m) z)), ∃ L,
      EW (an.sh.cfg (ndc (m % 2) (loOf m))) an.po (prX (m % 2) (z.drop (WOf m))) L ∧
        ev an.κ + L ≤ k := by
  have e1 : 1 - (m - 1) % 2 = m % 2 := by omega
  have e2 : (m - 1) % 2 = 1 - m % 2 := by omega
  have h := hprev.SII z k hv hl (by rw [e2]; exact hg) hr
  rw [e1, show m - 1 - 3 = loOf m by unfold loOf; omega, show m - 1 - loOf m = WOf m from rfl] at h
  have hc := cond_take (X := 1 - m % 2) (lo := loOf m) (W := WOf m) (by omega) j (w := z)
    (by rw [hl, lvl_W])
  rw [lvl_W, show 1 - (1 - m % 2) = m % 2 by omega] at hc
  rw [hc] at h
  obtain ⟨an, han, L, hw, hb⟩ := h
  exact ⟨an, han, L, hw, hb⟩

end Legs

/-! ## Second legs -/

section Second
variable {I : Inst V} {ev : V → ℚ} {m : ℕ} (hI : InstOK I ev m)
include hI

theorem low_len {X : ℕ} {w : List Peg} {N : Node} (mw : Match (loOf m) N w) (dw : N.dig.length = WOf m) :
    (prX X (w.drop (WOf m))).length = ndc X (loOf m) := by
  apply prX_length; have := mw.1; simp; omega

/-- completion of a second leg given by an entry of a table `T` -/
theorem leg2 {w z : List Peg} {wN zN : Node} (mw : Match (loOf m) wN w) (dw : wN.dig.length = WOf m)
    (kw : KindOK wN) (mz : Match (loOf m) zN z) (dz : zN.dig.length = WOf m) (kz : KindOK zN)
    {T : Tab V} {k : ℚ}
    (hT : ∃ e ∈ T, ∃ L0 L1, SemS e.1.1 (prX 0 (w.drop (WOf m))) (prX 0 (z.drop (WOf m))) L0 ∧
      SemS e.1.2 (prX 1 (w.drop (WOf m))) (prX 1 (z.drop (WOf m))) L1 ∧ ev e.2 + L0 + L1 ≤ k)
    {anchors : List (Anch V)} {an : Anch V} (han : an ∈ anchors) {Xa X : ℕ} (hXa : Xa < 2) (hX : X < 2)
    (hXX : X ≠ Xa → ∃ j, tok wN X = .cl [] j j []) {LA : ℕ}
    (hA : EW (an.sh.cfg (ndc Xa (loOf m))) an.po (prX Xa (w.drop (WOf m))) LA) (C0 : V) :
    ∃ t ∈ finish I T wN zN anchors Xa (some X) C0, ∃ s po, t.2 = some (s, po) ∧
      ∃ L, EW (s.cfg (ndc X (loOf m))) po (prX X (z.drop (WOf m))) L ∧
        ev t.1 + L ≤ ev C0 + (ev an.κ + LA) + k := by
  obtain ⟨e, he, L0, L1, h0, h1, hb⟩ := hT
  obtain ⟨t, ht, s, po, hs, L, hL, hbd⟩ := finish_sound hI C0 hXa hX hXX
    (fun Y => prX Y (w.drop (WOf m))) (fun Y => prX Y (z.drop (WOf m)))
    (fun Y _ => low_len hI mw dw) (fun Y _ => low_len hI mz dz)
    (fun Y hY => tok_sound (loOf m) kw mw dw Y hY) (fun Y hY => tok_sound (loOf m) kz mz dz Y hY)
    he h0 h1 han hA
  exact ⟨t, ht, s, po, hs, L, hL, by linarith⟩

theorem entE (hE : ESound ev (loOf m) (WOf m) (Eof I m)) {w z : List Peg} {wN zN : Node}
    (mw : Match (loOf m) wN w) (dw : wN.dig.length = WOf m) (mz : Match (loOf m) zN z)
    (dz : zN.dig.length = WOf m) (hv : Valid allowed w) {k : ℕ} (hr : Reach allowed w z k) :
    ∃ e ∈ Eof I m wN zN, ∃ L0 L1, SemS e.1.1 (prX 0 (w.drop (WOf m))) (prX 0 (z.drop (WOf m))) L0 ∧
      SemS e.1.2 (prX 1 (w.drop (WOf m))) (prX 1 (z.drop (WOf m))) L1 ∧ ev e.2 + L0 + L1 ≤ (k : ℚ) := by
  obtain ⟨e, he, L0, L1, h0, h1, hb⟩ := hE wN zN w z k dw dz mw mz hv hr
  exact ⟨e, he, L0, L1, h0, h1, hb⟩

theorem entJ (hE : ESound ev (loOf m) (WOf m) (Eof I m)) {w1 w2 z : List Peg} {w1N w2N zN : Node}
    (m1 : Match (loOf m) w1N w1) (d1 : w1N.dig.length = WOf m)
    (m2 : Match (loOf m) w2N w2) (d2 : w2N.dig.length = WOf m) (k2 : KindOK w2N)
    (mz : Match (loOf m) zN z) (dz : zN.dig.length = WOf m)
    (hv1 : Valid allowed w1) (hv2 : Valid allowed w2) {ka kb : ℕ}
    (hra : Reach allowed w1 w2 ka) (hrb : Reach allowed w2 z kb) :
    ∃ e ∈ reduce I.toNum pairCode (junc I.toNum I.tcX w2N (Eof I m w1N w2N) (Eof I m w2N zN) I.toNum.zero),
      ∃ L0 L1, SemS e.1.1 (prX 0 (w1.drop (WOf m))) (prX 0 (z.drop (WOf m))) L0 ∧
      SemS e.1.2 (prX 1 (w1.drop (WOf m))) (prX 1 (z.drop (WOf m))) L1 ∧
        ev e.2 + L0 + L1 ≤ (ka : ℚ) + kb := by
  obtain ⟨a, ha, A0, A1, ga0, ga1, ia⟩ := hE w1N w2N w1 w2 ka d1 d2 m1 m2 hv1 hra
  obtain ⟨b, hb, B0, B1, gb0, gb1, ib⟩ := hE w2N zN w2 z kb d2 dz m2 mz (hra.valid hv1) hrb
  obtain ⟨f, hf, N0, N1, f0, f1, iff⟩ := junc_sound I.toNum ev hI.num I.tcX (loOf m) (tcOK_of hI) w2N
    (Eof I m w1N w2N) (Eof I m w2N zN) I.toNum.zero ha hb
    (low_len hI m1 d1) (low_len hI m2 d2) (low_len hI mz dz)
    (low_len hI m1 d1) (low_len hI m2 d2) (low_len hI mz dz)
    ga0 ga1 gb0 gb1 (tok_sound (loOf m) k2 m2 d2 0 (by norm_num)) (tok_sound (loOf m) k2 m2 d2 1 (by norm_num))
  obtain ⟨f', hf', hk, hle⟩ := reduce_sound I.toNum hI.num pairCode _ f hf
  refine ⟨f', hf', N0, N1, by rw [hk]; exact f0, by rw [hk]; exact f1, ?_⟩
  rw [hI.num.zero] at iff
  linarith

end Second

end PE

end Mehiri
