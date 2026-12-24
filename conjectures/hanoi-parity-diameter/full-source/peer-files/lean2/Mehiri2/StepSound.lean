/-
  **Proposition E** of extraction.md (= Proposition G3.2 of derivation.md): validity of the step.
  If the table of level `m - 1` satisfies its five claims, the E-tables of level `m` are sound, and
  `checkStep I m prev cur = true`, then the table `cur` satisfies its five claims at level `m`.
  Branches (B1)-(B9), (βA), Det of β, (obj) of extraction.md Section 4.
-/
import Mehiri2.PEBranch

namespace Mehiri

namespace PE

section Main
variable {V : Type} {I : Inst V} {ev : V → ℚ} {m : ℕ} (hI : InstOK I ev m) (hm : 1 ≤ m)
  {prev : Tbl V} (hprev : TblOK ev (m - 1) prev)
  (hE : ESound ev (loOf m) (WOf m) (Eof I m))
include hI hm hprev hE

/-- the terms of `F_m` bound `d(0^m, z)` (B1)-(B4) -/
theorem F_good {z : List Peg} {D : ℕ} (hv : Valid allowed z) (hl : z.length = m)
    (hg : InG (1 - m % 2) 2 z) (hr : Reach allowed (start m) z D) :
    ∃ t ∈ (mkStep I m prev).F, t.1 = (prX (m % 2) z).take (ndc (m % 2) m - ndc (m % 2) (loOf m)) ∧
      ∃ L, EW (t.2.sh.cfg (ndc (m % 2) (loOf m))) t.2.po (prX (m % 2) (z.drop (m - loOf m))) L ∧
        ev t.2.κ + L ≤ D := by
  obtain ⟨q, z', rfl, hl', hv', hg', hq, hcond, hzl⟩ := tgt_FSI hm hv hl hg
  rw [hcond, hzl]
  rw [start_pred hm] at hr
  have hX : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hc : 1 - m % 2 < 2 := by omega
  have hLW : z'.length = loOf m + WOf m := by rw [hl', lvl_W]
  obtain ⟨hzp, mzp, dzp, kzp⟩ := node_of_inG hc (by decide : (2 : Fin 3) ≠ 1) hLW hg'
  obtain ⟨k', t, hk', hn⟩ := reach_norm atMostThree_allowed hr
  have hne : Peg.N1 ≠ q := by
    rcases hq with rfl | rfl
    · decide
    · exact (parPeg_ne_N1 m).symm
  rcases hn.cases_ne hne with ⟨w, k1, k2, hlg, h1, h2, hk⟩ |
      ⟨r, w1, w2, k1, k2, k3, hl1, hl2, h1, h2, h3, hk⟩
  · have hwl : w.length = m - 1 := by rw [h1.length_eq]; exact length_mk _ _
    have hvw : Valid allowed w := h1.valid (valid_start _)
    have hwLW : w.length = loOf m + WOf m := by rw [hwl, lvl_W]
    rcases hq with rfl | rfl
    · -- (B1): disc m moves 0 → 2 at sep
      have hws : w = sep (m - 1) := by rw [← hwl]; exact gate_sep hvw hlg.2.2.2.1 hlg.2.2.2.2
      subst hws
      have hb := hprev.β k1 h1
      obtain ⟨an, han, L, hw, hb2⟩ := legSII hm hprev 2 hv' hl' hg' h2
      refine ⟨_, mem_b1 hzp han, rfl, L, hw, ?_⟩
      simp only [hI.num.add, hI.num.nat]
      have : (k' : ℚ) ≤ D := by exact_mod_cast hk'
      rw [hk] at this; push_cast at this ⊢; linarith
    · -- (B3): disc m moves 0 → 1 at w ∈ 𝒯_{m-1}
      have hg1 : InG (m % 2) 2 w := inG_N1par hvw hlg.2.2.2.1 hlg.2.2.2.2
      obtain ⟨hwN, mw, dw, kw⟩ := node_of_inG hX (by decide) hwLW hg1
      obtain ⟨an, han, LA, hA, hbA⟩ := legF hm hprev 2 hvw hwl hg1 h1
      obtain ⟨t, ht, s, po, hs, L, hL, hbd⟩ := leg2 hI mw dw kw mzp dzp kzp
        (entE hI hE mw dw mzp dzp hvw h2) han hc hX (fun _ => ⟨2, tok_node hX 2 _ _⟩) hA (I.toNum.nat 1)
      refine ⟨_, mem_b3 hzp hwN ht hs, by rw [pf_parPeg], L, hL, ?_⟩
      rw [hI.num.nat] at hbd
      have : (k' : ℚ) ≤ D := by exact_mod_cast hk'
      rw [hk] at this; push_cast at this hbd ⊢; linarith
  · have hw1l : w1.length = m - 1 := by rw [h1.length_eq]; exact length_mk _ _
    have hw2l : w2.length = m - 1 := by rw [h2.length_eq, hw1l]
    have hv1 : Valid allowed w1 := h1.valid (valid_start _)
    have hv2 : Valid allowed w2 := h2.valid hv1
    have hrm := (hl_label hm hw1l hl1).2
    have hw2LW : w2.length = loOf m + WOf m := by rw [hw2l, lvl_W]
    have hD : (k' : ℚ) ≤ D := by exact_mod_cast hk'
    rw [hk] at hD; push_cast at hD
    rcases hq with rfl | rfl
    · -- (B2): 0 → 1 at w1 ∈ 𝒯_{m-1}, 1 → 2 at w2 ∈ σ𝒯_{m-1}
      have hr' : r = parPeg m := by
        rcases peg_cases hrm with h | h | h
        · exact absurd h.symm hl1.1
        · exact absurd h hl2.1
        · exact h
      subst hr'
      have hw1LW : w1.length = loOf m + WOf m := by rw [hw1l, lvl_W]
      have g1 : InG (m % 2) 2 w1 := inG_N1par hv1 hl1.2.2.2.1 hl1.2.2.2.2
      have g2 : InG (m % 2) 0 w2 := inG_N2par hv2 hl2.2.2.2.2 hl2.2.2.2.1
      obtain ⟨n1, m1, d1, k1N⟩ := node_of_inG hX (by decide) hw1LW g1
      obtain ⟨n2, m2, d2, k2N⟩ := node_of_inG hX (by decide) hw2LW g2
      obtain ⟨an, han, LA, hA, hbA⟩ := legF hm hprev 2 hv1 hw1l g1 h1
      obtain ⟨t, ht, s, po, hs, L, hL, hbd⟩ := leg2 hI m1 d1 k1N mzp dzp kzp
        (entJ hI hE m1 d1 m2 d2 k2N mzp dzp hv1 hv2 h2 h3) han hc hX
        (fun _ => ⟨2, tok_node hX 2 _ _⟩) hA (I.toNum.nat 2)
      refine ⟨_, mem_b2 hzp n1 n2 ht hs, rfl, L, hL, ?_⟩
      rw [hI.num.nat] at hbd
      push_cast at hbd ⊢; linarith
    · -- (B4): 0 → 2 at sep, 2 → 1 at w2 ∈ σ𝒯_{m-1}
      have hr' : r = .N2 := by
        rcases peg_cases hrm with h | h | h
        · exact absurd h.symm hl1.1
        · exact h
        · exact absurd h hl2.1
      subst hr'
      have hws : w1 = sep (m - 1) := by rw [← hw1l]; exact gate_sep hv1 hl1.2.2.2.1 hl1.2.2.2.2
      subst hws
      have hb := hprev.β k1 h1
      have g2 : InG (m % 2) 0 w2 := inG_N2par hv2 hl2.2.2.2.1 hl2.2.2.2.2
      obtain ⟨n2, m2, d2, k2N⟩ := node_of_inG hX (by decide) hw2LW g2
      obtain ⟨an, han, LA, hA, hbA⟩ := legSImir hm hprev hv2 hw2l g2 h2
      obtain ⟨t, ht, s, po, hs, L, hL, hbd⟩ := leg2 hI m2 d2 k2N mzp dzp kzp
        (entE hI hE m2 d2 mzp dzp hv2 h3) han hc hX (fun _ => ⟨0, tok_node hX 0 _ _⟩) hA
        (I.toNum.add (I.toNum.nat 2) prev.β)
      refine ⟨_, mem_b4 hzp n2 ht hs, by rw [pf_parPeg], L, hL, ?_⟩
      rw [hI.num.add, hI.num.nat] at hbd
      push_cast at hbd ⊢; linarith

/-- the terms of `SI_m` bound `d(sep_m, z)` (B5)-(B7) -/
theorem SI_good {z : List Peg} {D : ℕ} (hv : Valid allowed z) (hl : z.length = m)
    (hg : InG (1 - m % 2) 2 z) (hr : Reach allowed (sep m) z D) :
    ∃ t ∈ (mkStep I m prev).SI, t.1 = (prX (m % 2) z).take (ndc (m % 2) m - ndc (m % 2) (loOf m)) ∧
      ∃ L, EW (t.2.sh.cfg (ndc (m % 2) (loOf m))) t.2.po (prX (m % 2) (z.drop (m - loOf m))) L ∧
        ev t.2.κ + L ≤ D := by
  obtain ⟨q, z', rfl, hl', hv', hg', hq, hcond, hzl⟩ := tgt_FSI hm hv hl hg
  rw [hcond, hzl]
  rw [sep_pred hm] at hr
  have hX : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hc : 1 - m % 2 < 2 := by omega
  have hLW : z'.length = loOf m + WOf m := by rw [hl', lvl_W]
  obtain ⟨hzp, mzp, dzp, kzp⟩ := node_of_inG hc (by decide : (2 : Fin 3) ≠ 1) hLW hg'
  rcases hq with rfl | rfl
  swap
  · -- (B5): disc m stays on its parity peg
    obtain ⟨j, hj, hjD⟩ := reach_cons_delete hr
    obtain ⟨an, han, L, hw, hb2⟩ := legSII hm hprev 2 hv' hl' hg' hj
    refine ⟨_, mem_b5 hzp han, by rw [pf_parPeg], L, hw, ?_⟩
    have : (j : ℚ) ≤ D := by exact_mod_cast (show j ≤ D by simp at hjD; omega)
    linarith
  obtain ⟨k', t, hk', hn⟩ := reach_norm atMostThree_allowed hr
  have hne : parPeg m ≠ Peg.N2 := parPeg_ne_N2 m
  have hD0 : (k' : ℚ) ≤ D := by exact_mod_cast hk'
  rcases hn.cases_ne hne with ⟨w, k1, k2, hlg, h1, h2, hk⟩ |
      ⟨r, w1, w2, k1, k2, k3, hl1, hl2, h1, h2, h3, hk⟩
  · -- (B6): disc m moves 1 → 2 at w ∈ σ𝒯_{m-1}
    have hwl : w.length = m - 1 := by rw [h1.length_eq]; exact length_mk _ _
    have hvw : Valid allowed w := h1.valid (valid_sep _)
    have hwLW : w.length = loOf m + WOf m := by rw [hwl, lvl_W]
    have g : InG (m % 2) 0 w := inG_N2par hvw hlg.2.2.2.2 hlg.2.2.2.1
    obtain ⟨hwN, mw, dw, kw⟩ := node_of_inG hX (by decide) hwLW g
    obtain ⟨an, han, LA, hA, hbA⟩ := legSImir hm hprev hvw hwl g h1
    obtain ⟨t, ht, s, po, hs, L, hL, hbd⟩ := leg2 hI mw dw kw mzp dzp kzp
      (entE hI hE mw dw mzp dzp hvw h2) han hc hX (fun _ => ⟨0, tok_node hX 0 _ _⟩) hA (I.toNum.nat 1)
    refine ⟨_, mem_b6 hzp hwN ht hs, rfl, L, hL, ?_⟩
    rw [hI.num.nat] at hbd
    rw [hk] at hD0; push_cast at hD0 hbd ⊢; linarith
  · -- (B7): 1 → 0 at w1 ∈ 𝒯_{m-1}, 0 → 2 at sep
    have hw1l : w1.length = m - 1 := by rw [h1.length_eq]; exact length_mk _ _
    have hv1 : Valid allowed w1 := h1.valid (valid_sep _)
    have hrm := (hl_label hm hw1l hl1).2
    have hr' : r = .N1 := by
      rcases peg_cases hrm with h | h | h
      · exact h
      · exact absurd h hl2.1
      · exact absurd h.symm hl1.1
    subst hr'
    have hw2l : w2.length = m - 1 := by rw [h2.length_eq, hw1l]
    have hv2 : Valid allowed w2 := h2.valid hv1
    have hws : w2 = sep (m - 1) := by rw [← hw2l]; exact gate_sep hv2 hl2.2.2.2.1 hl2.2.2.2.2
    subst hws
    have g1 : InG (m % 2) 2 w1 := inG_N1par hv1 hl1.2.2.2.2 hl1.2.2.2.1
    have htw := twr (by decide) hw1l hv1 g1 h1 h2
    obtain ⟨an, han, L, hw, hb2⟩ := legSII hm hprev 2 hv' hl' hg' h3
    refine ⟨_, mem_b7 hzp han, rfl, L, hw, ?_⟩
    simp only [hI.num.add, hI.twoMu]
    rw [hk] at hD0; push_cast at hD0 ⊢; linarith

/-- the terms of `SII_m` bound `d(sep_m, z)` (B8), (B9) with the extension -/
theorem SII_good {z : List Peg} {D : ℕ} (hv : Valid allowed z) (hl : z.length = m)
    (hg : InG (m % 2) 2 z) (hr : Reach allowed (sep m) z D) :
    ∃ t ∈ (mkStep I m prev).SII,
      t.1 = (prX (1 - m % 2) z).take (ndc (1 - m % 2) m - ndc (1 - m % 2) (m - 3)) ∧
      ∃ L, EW (t.2.sh.cfg (ndc (1 - m % 2) (m - 3))) t.2.po (prX (1 - m % 2) (z.drop (m - (m - 3)))) L ∧
        ev t.2.κ + L ≤ D := by
  obtain ⟨z', rfl, hl', hv', hg', hcst, hzl, hh⟩ := tgt_SII hm hv hl hg
  rw [hcst, hzl, hh]
  rw [sep_pred hm] at hr
  have hX : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hc : 1 - m % 2 < 2 := by omega
  have hLW : z'.length = loOf m + WOf m := by rw [hl', lvl_W]
  obtain ⟨hzp, mzp, dzp, kzp⟩ := node_of_inG hX (by decide : (2 : Fin 3) ≠ 1) hLW hg'
  obtain ⟨k', t, hk', hn⟩ := reach_norm atMostThree_allowed hr
  have hne : parPeg m ≠ Peg.N2 := parPeg_ne_N2 m
  have hD0 : (k' : ℚ) ≤ D := by exact_mod_cast hk'
  rcases hn.cases_ne hne with ⟨w, k1, k2, hlg, h1, h2, hk⟩ |
      ⟨r, w1, w2, k1, k2, k3, hl1, hl2, h1, h2, h3, hk⟩
  · -- (B8): 1 → 2 at w ∈ σ𝒯_{m-1}
    have hwl : w.length = m - 1 := by rw [h1.length_eq]; exact length_mk _ _
    have hvw : Valid allowed w := h1.valid (valid_sep _)
    have hwLW : w.length = loOf m + WOf m := by rw [hwl, lvl_W]
    have g : InG (m % 2) 0 w := inG_N2par hvw hlg.2.2.2.2 hlg.2.2.2.1
    obtain ⟨hwN, mw, dw, kw⟩ := node_of_inG hX (by decide) hwLW g
    obtain ⟨an, han, LA, hA, hbA⟩ := legSImir hm hprev hvw hwl g h1
    obtain ⟨t, ht, s, po, hs, L, hL, hbd⟩ := leg2 hI mw dw kw mzp dzp kzp
      (entE hI hE mw dw mzp dzp hvw h2) han hc hc (fun h => absurd rfl h) hA (I.toNum.nat 1)
    refine ⟨_, mem_b8 hzp hwN ht hs, rfl, L, ext_sound _ hL, ?_⟩
    simp only [addx]
    rw [hI.num.nat] at hbd
    rw [hk] at hD0; push_cast at hD0 hbd ⊢; linarith
  · -- (B9): 1 → 0 at w1, 0 → 2 at sep
    have hw1l : w1.length = m - 1 := by rw [h1.length_eq]; exact length_mk _ _
    have hv1 : Valid allowed w1 := h1.valid (valid_sep _)
    have hrm := (hl_label hm hw1l hl1).2
    have hr' : r = .N1 := by
      rcases peg_cases hrm with h | h | h
      · exact h
      · exact absurd h hl2.1
      · exact absurd h.symm hl1.1
    subst hr'
    have hw2l : w2.length = m - 1 := by rw [h2.length_eq, hw1l]
    have hv2 : Valid allowed w2 := h2.valid hv1
    have hws : w2 = sep (m - 1) := by rw [← hw2l]; exact gate_sep hv2 hl2.2.2.2.1 hl2.2.2.2.2
    subst hws
    have g1 : InG (m % 2) 2 w1 := inG_N1par hv1 hl1.2.2.2.2 hl1.2.2.2.1
    have htw := twr (by decide) hw1l hv1 g1 h1 h2
    obtain ⟨an, han, L, hw, hb2⟩ := legSI hm hprev 2 hv' hl' hg' h3
    refine ⟨_, mem_b9 hzp han, rfl, L, ext_sound _ hw, ?_⟩
    simp only [addx, hI.num.add, hI.twoMu]
    rw [hk] at hD0; push_cast at hD0 ⊢; linarith

/-- (βA) and Det of β -/
theorem β_good {cur : Tbl V} (hc : checkStep I m prev cur = true) {D : ℕ}
    (hr : Reach allowed (start m) (sep m) D) : ev cur.β ≤ D := by
  unfold checkStep at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hβA⟩, hdet⟩, -⟩ := hc
  have hX : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hcl : 1 - m % 2 < 2 := by omega
  rw [start_pred hm, sep_pred hm] at hr
  obtain ⟨k', t, hk', hn⟩ := reach_norm atMostThree_allowed hr
  have hD0 : (k' : ℚ) ≤ D := by exact_mod_cast hk'
  rcases hn.cases_ne (parPeg_ne_N1 m).symm with ⟨w, k1, k2, hlg, h1, h2, hk⟩ |
      ⟨r, w1, w2, k1, k2, k3, hl1, hl2, h1, h2, h3, hk⟩
  · -- Dir: (βA)
    have hwl : w.length = m - 1 := by rw [h1.length_eq]; exact length_mk _ _
    have hvw : Valid allowed w := h1.valid (valid_start _)
    have hwLW : w.length = loOf m + WOf m := by rw [hwl, lvl_W]
    have g : InG (m % 2) 2 w := inG_N1par hvw hlg.2.2.2.1 hlg.2.2.2.2
    obtain ⟨hwN, -, -, -⟩ := node_of_inG hX (by decide) hwLW g
    obtain ⟨a1, ha1, L1, hA1, hb1⟩ := legF hm hprev 2 hvw hwl g h1
    obtain ⟨a2, ha2, L2, hA2, hb2⟩ := legSI hm hprev 2 hvw hwl g h2.symm
    have hmem := mem_βA (I := I) hwN ha1 ha2
    have hle := hI.num.le _ _ ((List.all_eq_true.mp hβA) _ hmem)
    have hsat : (⟨0, 0⟩ : Ev).Sat (prX (1 - m % 2) (w.drop (WOf m))) := by
      have := (inG_drop hX (WOf m) w g).2
      simp only [Ev.Sat, List.drop_zero]
      rwa [show 1 - m % 2 = 1 - m % 2 from rfl, show sw3 2 = 0 from rfl] at this
    have hwalk := (hA1.trans (EW.ev hsat (EW.nil _))).trans hA2.reverse
    have hlb := lb_sound hI hcl hwalk
    rw [hI.num.add, hI.num.nat, hI.num.add, hI.num.add] at hle
    rw [hk] at hD0; push_cast at hD0 hlb hle ⊢; linarith
  · -- Det: β⁻ + 2·2^μ
    have hw1l : w1.length = m - 1 := by rw [h1.length_eq]; exact length_mk _ _
    have hv1 : Valid allowed w1 := h1.valid (valid_start _)
    have hrm := (hl_label hm hw1l hl1).2
    have hr' : r = .N2 := by
      rcases peg_cases hrm with h | h | h
      · exact absurd h.symm hl1.1
      · exact h
      · exact absurd h hl2.1
    subst hr'
    have hws : w1 = sep (m - 1) := by rw [← hw1l]; exact gate_sep hv1 hl1.2.2.2.1 hl1.2.2.2.2
    subst hws
    have hw2l : w2.length = m - 1 := by rw [h2.length_eq, hw1l]
    have hv2 : Valid allowed w2 := h2.valid hv1
    have g2 : InG (m % 2) 0 w2 := inG_N2par hv2 hl2.2.2.2.1 hl2.2.2.2.2
    have htw := twr (by decide) hw2l hv2 g2 h2 h3
    have hb := hprev.β k1 h1
    have hle := hI.num.le _ _ hdet
    rw [mkStep_det, hI.num.add, hI.num.add, hI.twoMu] at hle
    rw [hk] at hD0; push_cast at hD0 ⊢; linarith

end Main


end PE

/-- **Proposition E** (validity of the step, extraction.md 4.5 = derivation.md G3.2): if the table of level
`m - 1` satisfies its five claims, the E-tables of level `m` are sound, and the check of hypotheses
(i)-(iii) succeeds, then the table of level `m` satisfies its five claims. -/
theorem step_sound {V : Type} (I : Inst V) (ev : V → ℚ) (m : ℕ) (hm : 1 ≤ m) (hI : InstOK I ev m)
    (prev cur : Tbl V) (hprev : TblOK ev (m - 1) prev) (hc : checkStep I m prev cur = true)
    (hE : ESound ev (loOf m) (WOf m) (topE I.toNum I.tcX (loOf m) (WOf m)
      (lookAt I.toNum I.tcX (loOf m) (WOf m - 1)))) :
    TblOK ev m cur := by
  have hc' := hc
  unfold checkStep at hc'
  simp only [Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨hF, hSI⟩, hSII⟩, -⟩, -⟩, hobj⟩ := hc'
  have hX : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hcl : 1 - m % 2 < 2 := by omega
  have hF' : ∀ z D, Valid allowed z → z.length = m → InG (1 - m % 2) 2 z → Reach allowed (start m) z D →
      PsiOK ev cur.F (ndc (m % 2) (loOf m))
        ((prX (m % 2) z).take (ndc (m % 2) m - ndc (m % 2) (loOf m))) (prX (m % 2) (z.drop (m - loOf m))) D := by
    intro z D hv hl hg hr
    obtain ⟨t, ht, h1, L, hw, hb⟩ := PE.F_good hI hm hprev hE hv hl hg hr
    rw [← h1]; exact PE.domAll_sound hI hX (off := 0) (by simp) hF ht hw hb
  refine ⟨hF', ?_, ?_, fun D hr => PE.β_good hI hm hprev hE hc hr, ?_⟩
  · intro z D hv hl hg hr
    obtain ⟨t, ht, h1, L, hw, hb⟩ := PE.SI_good hI hm hprev hE hv hl hg hr
    rw [← h1]; exact PE.domAll_sound hI hX (off := 0) (by simp) hSI ht hw hb
  · intro z D hv hl hg hr
    obtain ⟨t, ht, h1, L, hw, hb⟩ := PE.SII_good hI hm hprev hE hv hl hg hr
    rw [← h1]; exact PE.domAll_sound hI hcl (off := siiOff m) (PE.lvl_sii m) hSII ht hw hb
  · intro D hr
    obtain ⟨hg, hcond, hzl⟩ := PE.tgtObj_claim hm
    obtain ⟨hv, hl, -, -⟩ := PE.tgtObj_facts (m := m)
    have h := hF' (tgtObj m) D hv hl hg hr
    rw [hcond, hzl] at h
    obtain ⟨an, han, L, hw, hb⟩ := h
    have hle := hI.num.le _ _ (List.all_eq_true.mp hobj an han)
    rw [hI.num.add] at hle
    have hlb := PE.lb_sound hI hX hw
    linarith

/-- Proposition E with the soundness of the E-tables discharged by Lemma E3 (`topE_sound`). -/
theorem step_sound' {V : Type} (I : Inst V) (ev : V → ℚ) (m : ℕ) (hm : 1 ≤ m) (hI : InstOK I ev m)
    (prev cur : Tbl V) (hprev : TblOK ev (m - 1) prev) (hc : checkStep I m prev cur = true) :
    TblOK ev m cur :=
  step_sound I ev m hm hI prev cur hprev hc
    (topE_sound I.toNum ev hI.num I.tcX (loOf m) (PE.tcOK_of hI) (WOf m))


end Mehiri
