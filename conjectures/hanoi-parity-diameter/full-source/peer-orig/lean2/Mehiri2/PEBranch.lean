/-
  Step soundness (Proposition E), part 6: helpers for the branches on the largest disc `m`
  (initial and target states, the detour peg, tower bounds, the targets of the claims).
-/
import Mehiri2.PELegs

namespace Mehiri

namespace PE

theorem start_pred {m : ℕ} (hm : 1 ≤ m) : start m = .N1 :: start (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rfl

theorem sep_pred {m : ℕ} (hm : 1 ≤ m) : sep m = parPeg m :: sep (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rfl

theorem hl_label {P Q : Peg} {w : List Peg} {m : ℕ} (hm : 1 ≤ m) (hw : w.length = m - 1)
    (h : HeadLegal allowed P Q w) : allowed m P ∧ allowed m Q := by
  have e : w.length + 1 = m := by omega
  have := h.2.1; have := h.2.2.1
  rw [e] at *
  exact ⟨by assumption, by assumption⟩

/-- the third peg of a detour of disc `m` -/
theorem peg_cases {m : ℕ} {r : Peg} (h : allowed m r) : r = .N1 ∨ r = .N2 ∨ r = parPeg m :=
  allowed_cases h

theorem pf_N2' : pf .N2 = 2 := rfl

theorem two_pow_le {μ k : ℕ} (h : 2 ^ μ - 1 ≤ k) : (2 : ℚ) ^ μ ≤ k + 1 := by
  have h1 : 1 ≤ 2 ^ μ := Nat.one_le_two_pow
  have : 2 ^ μ ≤ k + 1 := by omega
  exact_mod_cast this

/-- class-`φ` towers: `sep → w → sep` with `w` in a gate set of class `φ` costs at least `2(2^μ - 1)` -/
theorem twr {m : ℕ} {j : Fin 3} (hj : j ≠ 1) {w : List Peg} (hl : w.length = m - 1)
    (hv : Valid allowed w) (hg : InG (m % 2) j w) {k1 k2 : ℕ}
    (h1 : Reach allowed (sep (m - 1)) w k1) (h2 : Reach allowed w (sep (m - 1)) k2) :
    2 * (2 : ℚ) ^ ndc (m % 2) (m - 1) ≤ k1 + k2 + 2 := by
  have hX : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hsl : (sep (m - 1)).length = m - 1 := length_mk _ _
  have hw := prX_rep_of_inG hg
  have a := tower_bound hX (valid_sep _) h1 (a := 1) (b := j) (Ne.symm hj)
    (by rw [hsl]; exact prX_sep _ _) (by rw [hsl, hw, hl])
  have b := tower_bound hX hv h2 (a := j) (b := 1) hj (by rw [hw])
    (by rw [hl, prX_sep])
  rw [hsl] at a; rw [hl] at b
  have := two_pow_le a; have := two_pow_le b
  linarith

/-- data of a target `z ∈ G_m(c, 2)` (claims F and SI) -/
theorem tgt_FSI {m : ℕ} (hm : 1 ≤ m) {z : List Peg} (hv : Valid allowed z) (hl : z.length = m)
    (hg : InG (1 - m % 2) 2 z) :
    ∃ q z', z = q :: z' ∧ z'.length = m - 1 ∧ Valid allowed z' ∧ InG (1 - m % 2) 2 z' ∧
      (q = .N2 ∨ q = parPeg m) ∧
      (prX (m % 2) z).take (ndc (m % 2) m - ndc (m % 2) (loOf m)) =
        pf q :: condOf (loOf m) (nodeOf (1 - m % 2) 2 (WOf m) z') ∧
      prX (m % 2) (z.drop (m - loOf m)) = prX (m % 2) (z'.drop (WOf m)) := by
  obtain _ | ⟨q, z'⟩ := z
  · simp at hl; omega
  simp only [List.length_cons] at hl
  have hz' : z'.length = m - 1 := by omega
  obtain ⟨hg', -, h3⟩ := inG_cons (by omega) hg
  have hq0 : pf q ≠ 0 := by
    have := h3 (by omega)
    simpa [sw3] using this
  have hal : allowed m q := by have := hv.1; rwa [hl] at this
  have hq : q = .N2 ∨ q = parPeg m := by
    rcases allowed_cases hal with h | h | h
    · subst h; exact absurd rfl hq0
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨q, z', rfl, hz', hv.2, hg', hq, ?_, ?_⟩
  · rw [prX_cons, if_pos (by omega)]
    have hc := cond_take (X := 1 - m % 2) (lo := loOf m) (W := WOf m) (by omega) 2 (w := z')
      (by rw [hz', lvl_W])
    rw [lvl_W, show 1 - (1 - m % 2) = m % 2 by omega] at hc
    have e : ndc (m % 2) m - ndc (m % 2) (loOf m) = (ndc (m % 2) (m - 1) - ndc (m % 2) (loOf m)) + 1 := by
      rw [ndc_eq _ _ (by omega), ndc_eq _ _ (by omega), ndc_eq _ _ (by omega)]
      unfold loOf; omega
    rw [e, List.take_succ_cons, hc]
  · rw [show m - loOf m = WOf m + 1 by unfold WOf loOf; omega, List.drop_succ_cons]

/-- data of a target `z ∈ G_m(φ, 2)` (claim SII) -/
theorem tgt_SII {m : ℕ} (hm : 1 ≤ m) {z : List Peg} (hv : Valid allowed z) (hl : z.length = m)
    (hg : InG (m % 2) 2 z) :
    ∃ z', z = .N2 :: z' ∧ z'.length = m - 1 ∧ Valid allowed z' ∧ InG (m % 2) 2 z' ∧
      (prX (1 - m % 2) z).take (ndc (1 - m % 2) m - ndc (1 - m % 2) (m - 3)) =
        cstOf m (nodeOf (m % 2) 2 (WOf m) z') ∧
      prX (1 - m % 2) (z.drop (m - (m - 3))) =
        extOf m (nodeOf (m % 2) 2 (WOf m) z') ++ prX (1 - m % 2) (z'.drop (WOf m)) ∧
      ndc (1 - m % 2) (m - 3) = (extOf m (nodeOf (m % 2) 2 (WOf m) z')).length + ndc (1 - m % 2) (loOf m) := by
  obtain _ | ⟨q, z'⟩ := z
  · simp at hl; omega
  simp only [List.length_cons] at hl
  have hz' : z'.length = m - 1 := by omega
  obtain ⟨hg', h2, -⟩ := inG_cons (by omega) hg
  have hq2 : pf q = 2 := h2 (by omega)
  have hal : allowed m q := by have := hv.1; rwa [hl] at this
  have hq : q = .N2 := by
    rcases allowed_cases hal with h | h | h
    · subst h; simp [pf] at hq2
    · exact h
    · subst h; rw [pf_parPeg] at hq2; exact absurd hq2 (by decide)
  subst hq
  have hX : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hLW : z'.length = loOf m + WOf m := by rw [hz', lvl_W]
  have hlo : loOf m ≤ m - 3 := by unfold loOf; omega
  have hhi : m - 3 ≤ loOf m + WOf m := by rw [lvl_W]; omega
  have hc := cst_app (lo := loOf m) (hi := m - 3) hX 2 (WOf m) z' hLW hlo hhi
  have he := ext_app (lo := loOf m) (hi := m - 3) hX 2 (WOf m) z' hLW hlo hhi
  have hd : m - (m - 3) = (loOf m + WOf m - (m - 3)) + 1 := by rw [lvl_W]; omega
  have hpz : prX (1 - m % 2) (Peg.N2 :: z') = prX (1 - m % 2) z' := by
    rw [prX_cons, if_neg (by omega)]
  have A : (prX (1 - m % 2) (z'.drop (loOf m + WOf m - (m - 3)))).length = ndc (1 - m % 2) (m - 3) :=
    prX_length (by simp only [List.length_drop]; rw [hLW]; omega)
  have B : (prX (1 - m % 2) z').length = ndc (1 - m % 2) (m - 1) := prX_length hz'
  have C : (prX (1 - m % 2) (z'.drop (WOf m))).length = ndc (1 - m % 2) (loOf m) :=
    prX_length (by simp only [List.length_drop]; rw [hLW]; omega)
  have hl1 := congrArg List.length hc
  have hl2 := congrArg List.length he
  rw [List.length_append, A, B] at hl1
  rw [List.length_append, A, C] at hl2
  refine ⟨z', rfl, hz', hv.2, hg', ?_, ?_, ?_⟩
  · rw [hpz, ← hc]
    apply List.take_left'
    rw [ndc_eq _ _ (by omega), ndc_eq _ _ (by omega)] at hl1 ⊢
    omega
  · rw [hd, List.drop_succ_cons, ← he]; rfl
  · exact hl2.symm

/-- the target of the objective -/
theorem tgtObj_facts {m : ℕ} :
    Valid allowed (tgtObj m) ∧ (tgtObj m).length = m ∧
      prX (m % 2) (tgtObj m) = rep (ndc (m % 2) m) 1 ∧
      prX (1 - m % 2) (tgtObj m) = rep (ndc (1 - m % 2) m) 2 := by
  unfold tgtObj
  split_ifs with h
  · refine ⟨valid_tgtC m, length_mk _ _, ?_, ?_⟩
    · rw [h]; exact proj_mk (fun L hL => by simp [hL, pf]) m
    · rw [h]; exact proj_mk (fun L hL => by simp [show ¬ L % 2 = 1 by omega, pf]) m
  · have h0 : m % 2 = 0 := by omega
    refine ⟨valid_tgtD m, length_mk _ _, ?_, ?_⟩
    · rw [h0]; exact proj_mk (fun L hL => by simp [show ¬ L % 2 = 1 by omega, pf]) m
    · rw [h0]; exact proj_mk (fun L hL => by simp [show L % 2 = 1 by omega, pf]) m

theorem tgtObj_claim {m : ℕ} (hm : 1 ≤ m) :
    InG (1 - m % 2) 2 (tgtObj m) ∧
      (prX (m % 2) (tgtObj m)).take (ndc (m % 2) m - ndc (m % 2) (loOf m)) = objCond m ∧
      prX (m % 2) ((tgtObj m).drop (m - loOf m)) = (Shape.tw 1).cfg (ndc (m % 2) (loOf m)) := by
  obtain ⟨hv, hl, h1, h2⟩ := tgtObj_facts (m := m)
  refine ⟨⟨by rw [h2]; simp, ?_⟩, ?_, ?_⟩
  · rw [show 1 - (1 - m % 2) = m % 2 by omega, h1]
    simp [sw3]
  · rw [h1, List.take_replicate, ndc_eq _ _ (by omega), ndc_eq _ _ (by omega)]
    unfold objCond loOf
    split_ifs with h3
    · rw [show min ((m + m % 2) / 2 - (m - 4 + m % 2) / 2) ((m + m % 2) / 2) = 2 by omega]; rfl
    · rw [show min ((m + m % 2) / 2 - (m - 4 + m % 2) / 2) ((m + m % 2) / 2) = 1 by omega]; rfl
  · rw [tw_cfg]
    have hs := prX_drop_suffix (m % 2) (m - loOf m) (tgtObj m)
    rw [h1] at hs
    have hlen : (prX (m % 2) ((tgtObj m).drop (m - loOf m))).length = ndc (m % 2) (loOf m) :=
      prX_length (by simp [hl]; unfold loOf; omega)
    rw [← hlen]
    apply List.eq_replicate_iff.mpr ⟨rfl, ?_⟩
    intro x hx
    exact List.eq_of_mem_replicate (hs.subset hx)

end PE

end Mehiri
