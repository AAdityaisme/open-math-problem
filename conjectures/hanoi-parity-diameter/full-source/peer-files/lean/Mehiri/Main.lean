/-
  Proposition 10.2, Theorem H (A_n = 2 B_{n-1} + 1), the Det lower bounds of Theorems G and I,
  and Conjecture 1 for every n (Theorem I of proof.md).
-/
import Mehiri.AnchorStep
import Mehiri.ThmE

namespace Mehiri

theorem splitm (m : ℕ) {u v : List Peg} {K : ℕ} (h : Reach allowed u v K) (hv : Valid allowed u) :
    d3 (PC m u) (PC m v) + d3 (PO m u) (PO m v) ≤ K := by
  obtain ⟨k₁, k₂, he, h1, h2⟩ := reach_split (m % 2) (Nat.mod_lt _ (by norm_num)) h hv
  omega

theorem lenPC (m : ℕ) {w : List Peg} (hw : w.length = m) : (PC m w).length = (m + 1) / 2 := by
  rw [length_proj, hw, cnt_self]
theorem lenPO (m : ℕ) {w : List Peg} (hw : w.length = m) : (PO m w).length = m / 2 := by
  rw [length_proj, hw, cnt_other]

theorem PC_mk (m : ℕ) {f : ℕ → Peg} {j : Fin 3} (h : ∀ L, L % 2 = m % 2 → pf (f L) = j) :
    PC m (mk f m) = rep ((m + 1) / 2) j := by
  rw [proj_mk h, cnt_self]
theorem PO_mk (m : ℕ) {f : ℕ → Peg} {j : Fin 3} (h : ∀ L, ¬ L % 2 = m % 2 → pf (f L) = j) :
    PO m (mk f m) = rep (m / 2) j := by
  rw [proj_mk h, cnt_other]

/-- Projection of the class of `m + 1` (= `PO m`) of a state avoiding `X` and `Y`. -/
theorem PO_tower (m : ℕ) {w : List Peg} (hv : Valid allowed w) (hw : w.length = m)
    {X Y : Peg} (hX : ∀ L, ¬ L % 2 = m % 2 → allowed L X) (hY : ∀ L, ¬ L % 2 = m % 2 → allowed L Y)
    (hXw : X ∉ w) (hYw : Y ∉ w) {c : Fin 3} (hXY : pf X ≠ pf Y) (hcX : c ≠ pf X) (hcY : c ≠ pf Y) :
    PO m w = rep (m / 2) c := by
  rw [proj_tower hv hX hY hXw hYw hXY hcX hcY, lenPO m hw]

theorem PC_tower (m : ℕ) {w : List Peg} (hv : Valid allowed w) (hw : w.length = m)
    {X Y : Peg} (hX : ∀ L, L % 2 = m % 2 → allowed L X) (hY : ∀ L, L % 2 = m % 2 → allowed L Y)
    (hXw : X ∉ w) (hYw : Y ∉ w) {c : Fin 3} (hXY : pf X ≠ pf Y) (hcX : c ≠ pf X) (hcY : c ≠ pf Y) :
    PC m w = rep ((m + 1) / 2) c := by
  rw [proj_tower hv hX hY hXw hYw hXY hcX hcY, lenPC m hw]

theorem det_rm {m : ℕ} {r q : Peg} {w : List Peg} (hw : w.length = m)
    (hl : HeadLegal allowed .N1 r w) (hrq : r ≠ q) : r = .N2 ∨ r = parPeg (m + 1) := by
  have := hl.2.2.1; rw [hw] at this
  rcases allowed_cases this with h | h | h
  · exact absurd h.symm hl.1
  · exact Or.inl h
  · exact Or.inr h

theorem pf_N1 : pf .N1 = 0 := rfl
theorem pf_N2 : pf .N2 = 2 := rfl

theorem tw (g : ℕ) {a b : Fin 3} (h : a ≠ b) : d3 (rep g a) (rep g b) = 2 ^ g - 1 := d3_tower h

/-! ## Proposition 10.2: the bound (10.4) on `Det_a` -/

theorem map_sw3_tat (j q : Fin 3) (g : ℕ) : (tat j q g).map sw3 = tat (sw3 j) (sw3 q) g := by
  simp [List.map_replicate]

/-- The arithmetic of Proposition 10.2: combining the two anchor bounds with the sixteen pairwise
three-peg bounds gives the ten-term minimum of (10.4) (here `X = Xm + 1`). -/
theorem combine16 {U W Y Z Xm k₁ k₃ D : ℕ} {u1 w1 y1 z1 u3 w3 y3 z3 : ℕ}
    (p11 : Xm ≤ u1 + D + u3) (p12 : Xm + 1 ≤ u1 + D + w3) (p13 : 1 ≤ u1 + D + y3)
    (p21 : Xm + 1 ≤ w1 + D + u3) (p22 : 1 ≤ w1 + D + w3) (p23 : Xm + 1 ≤ w1 + D + y3)
    (p24 : Xm + 1 ≤ w1 + D + z3)
    (p31 : 1 ≤ y1 + D + u3) (p32 : Xm + 1 ≤ y1 + D + w3) (p33 : Xm + 1 ≤ y1 + D + y3)
    (p34 : Xm + 1 ≤ y1 + D + z3)
    (p42 : Xm + 1 ≤ z1 + D + w3) (p43 : Xm + 1 ≤ z1 + D + y3) (p44 : Xm ≤ z1 + D + z3)
    (h1 : min (min (U + u1) (W + w1)) (min (Y + y1) (Z + z1)) ≤ k₁)
    (h3 : min (min (U + u3) (W + w3)) (min (Y + y3) (Z + z3)) ≤ k₃) :
    min (min (min (U + Z) (U + Y + 1)) (min (2 * U + (Xm + 1) - 1) (U + W + (Xm + 1))))
      (min (min (2 * W + 1) (W + Y + (Xm + 1)))
        (min (min (W + Z + (Xm + 1)) (2 * Y + (Xm + 1)))
          (min (Y + Z + (Xm + 1)) (2 * Z + (Xm + 1) - 1)))) ≤ k₁ + k₃ + D := by
  generalize hM : min (min (min (U + Z) (U + Y + 1)) (min (2 * U + (Xm + 1) - 1) (U + W + (Xm + 1))))
      (min (min (2 * W + 1) (W + Y + (Xm + 1)))
        (min (min (W + Z + (Xm + 1)) (2 * Y + (Xm + 1)))
          (min (Y + Z + (Xm + 1)) (2 * Z + (Xm + 1) - 1)))) = M
  have f1 : M ≤ U + Z := by rw [← hM]; simp only [min_le_iff, le_refl, true_or, or_true]
  have f2 : M ≤ U + Y + 1 := by rw [← hM]; simp only [min_le_iff, le_refl, true_or, or_true]
  have f3 : M ≤ 2 * U + (Xm + 1) - 1 := by rw [← hM]; simp only [min_le_iff, le_refl, true_or, or_true]
  have f4 : M ≤ U + W + (Xm + 1) := by rw [← hM]; simp only [min_le_iff, le_refl, true_or, or_true]
  have f5 : M ≤ 2 * W + 1 := by rw [← hM]; simp only [min_le_iff, le_refl, true_or, or_true]
  have f6 : M ≤ W + Y + (Xm + 1) := by rw [← hM]; simp only [min_le_iff, le_refl, true_or, or_true]
  have f7 : M ≤ W + Z + (Xm + 1) := by rw [← hM]; simp only [min_le_iff, le_refl, true_or, or_true]
  have f8 : M ≤ 2 * Y + (Xm + 1) := by rw [← hM]; simp only [min_le_iff, le_refl, true_or, or_true]
  have f9 : M ≤ Y + Z + (Xm + 1) := by rw [← hM]; simp only [min_le_iff, le_refl, true_or, or_true]
  have f10 : M ≤ 2 * Z + (Xm + 1) - 1 := by rw [← hM]; simp only [min_le_iff, le_refl, true_or, or_true]
  clear hM
  rcases min_le_iff.mp h1 with h1 | h1 <;> rcases min_le_iff.mp h1 with h1 | h1 <;>
  rcases min_le_iff.mp h3 with h3 | h3 <;> rcases min_le_iff.mp h3 with h3 | h3 <;> omega

set_option maxHeartbeats 1000000 in
theorem detA_bound {m : ℕ} (hm : 1 ≤ m) {z₁ z₂ : List Peg} {r : Peg} {k₁ k₂ k₃ : ℕ}
    (hl1 : HeadLegal allowed .N1 r z₁) (hl2 : HeadLegal allowed r .N2 z₂)
    (h1 : Reach allowed (start m) z₁ k₁) (h2 : Reach allowed z₁ z₂ k₂)
    (h3 : Reach allowed z₂ (tgtA m) k₃) : detAlb m ≤ k₁ + k₂ + k₃ + 2 := by
  have lz1 : z₁.length = m := h1.length_eq.trans (length_start _)
  have lz2 : z₂.length = m := h2.length_eq.trans lz1
  have v1 := h1.valid (valid_start _)
  have v2 := h2.valid v1
  rcases det_rm lz1 hl1 hl2.1 with rfl | rfl
  · exact absurd rfl hl2.1
  have hT1 : Tgate m z₁ := ⟨v1, hl1.2.2.2.1, hl1.2.2.2.2⟩
  have a1 := (anchor m hm).2 z₁ lz1 hT1 k₁ h1
  -- the mirror image of the last leg
  have hT2 : Tgate m (z₂.map swP) := by
    refine ⟨valid_swP v2, ?_, ?_⟩
    · rw [mem_swP]; exact hl2.2.2.2.2
    · rw [mem_swP]
      have : swP (parPeg (m + 1)) = parPeg (m + 1) := by unfold parPeg; split_ifs <;> rfl
      rw [this]; exact hl2.2.2.2.1
  have h3' : Reach allowed (start m) (z₂.map swP) k₃ := by
    have := reach_swP h3; rw [swP_tgtA] at this; exact this.symm
  have a3 := (anchor m hm).2 _ (by simp [lz2]) hT2 k₃ h3'
  rw [proj_swP] at a3
  -- the middle leg
  have s2 := splitm m h2 v1
  have e1 : PO m z₁ = rep (m / 2) 2 :=
    PO_tower m v1 lz1 (X := .N1) (Y := parPeg (m + 1)) (fun _ _ => trivial)
      (fun _ hL => allowed_par_class hL) hl1.2.2.2.1 hl1.2.2.2.2 (by rw [pf_parPeg]; decide)
      (by decide) (by rw [pf_parPeg]; decide)
  have e2 : PO m z₂ = rep (m / 2) 0 :=
    PO_tower m v2 lz2 (X := parPeg (m + 1)) (Y := .N2) (fun _ hL => allowed_par_class hL)
      (fun _ _ => trivial) hl2.2.2.2.1 hl2.2.2.2.2 (by rw [pf_parPeg]; decide)
      (by rw [pf_parPeg]; decide) (by decide)
  rw [e1, e2, tw _ (by decide)] at s2
  -- anchors
  set g := (m + 1) / 2 - 1 with hg
  set w₁ := PC m z₁
  set w₂ := PC m z₂
  have lw1 : w₁.length = g + 1 := by rw [lenPC m lz1]; omega
  have lw2 : w₂.length = g + 1 := by rw [lenPC m lz2]; omega
  have key : ∀ j q j' q' : Fin 3, d3 (tat j q g) (tat (sw3 j') (sw3 q') g) ≤
      d3 (tat j q g) w₁ + d3 w₁ w₂ + d3 (tat j' q' g) (w₂.map sw3) := by
    intro j q j' q'
    have t1 := tri (u := tat j q g) (v := w₁) (w := tat (sw3 j') (sw3 q') g)
      (by simp [lw1]) (by simp [lw1])
    have t2 := tri (u := w₁) (v := w₂) (w := tat (sw3 j') (sw3 q') g) (by simp [lw1, lw2])
      (by simp [lw2])
    have e : d3 (tat j' q' g) (w₂.map sw3) = d3 w₂ (tat (sw3 j') (sw3 q') g) := by
      rw [d3_symm (tat j' q' g), ← d3_sw w₂ (tat (sw3 j') (sw3 q') g) (by simp [lw2]),
        map_sw3_tat, sw3_sw3, sw3_sw3]
    omega
  have pair : ∀ j q j' q' : Fin 3,
      (if q = sw3 q' then 0 else 1) + (if j = sw3 j' then 0 else 2 ^ g - 1) ≤
      d3 (tat j q g) w₁ + d3 w₁ w₂ + d3 (tat j' q' g) (w₂.map sw3) := by
    intro j q j' q'
    have := key j q j' q'
    have := le_d3 (u := tat j q g) (v := tat (sw3 j') (sw3 q') g) (by simp)
      (fun _ h => tat_tat_lb h)
    omega
  have hX : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  have hg' : (m + 1) / 2 - 1 = g := rfl
  unfold Psi at a1 a3
  rw [hg'] at a1 a3
  have ePm : 2 ^ ((m + 1) / 2 - 1) = 2 ^ g := rfl
  obtain ⟨Xm, hXm⟩ : ∃ Xm, 2 ^ g = Xm + 1 := ⟨2 ^ g - 1, by omega⟩
  have pp : ∀ j q j' q' : Fin 3,
      (if j = sw3 j' then 0 else Xm) + (if q = sw3 q' then 0 else 1) ≤
      d3 (tat j q g) w₁ + d3 w₁ w₂ + d3 (tat j' q' g) (w₂.map sw3) := by
    intro j q j' q'
    have := pair j q j' q'
    rw [hXm, Nat.add_sub_cancel] at this
    omega
  have := combine16 (U := (anc m).U) (W := (anc m).W) (Y := (anc m).Y) (Z := (anc m).Z) (Xm := Xm)
    (pp 2 1 2 1) (pp 2 1 1 2) (pp 2 1 0 2) (pp 1 2 2 1) (pp 1 2 1 2) (pp 1 2 0 2) (pp 1 2 0 1)
    (pp 0 2 2 1) (pp 0 2 1 2) (pp 0 2 0 2) (pp 0 2 0 1) (pp 0 1 1 2) (pp 0 1 0 2) (pp 0 1 0 1)
    a1 a3
  have := Nat.one_le_two_pow (n := m / 2)
  dsimp only [detAlb]
  rw [ePm, hXm]
  omega

/-! ## Theorem H -/

theorem reach_sep_tgtA {m k : ℕ} (h : Reach allowed (start m) (sep m) k) :
    Reach allowed (sep m) (tgtA m) k := by
  have := reach_swP h; rw [swP_start, swP_sep] at this; exact this.symm

theorem reach_tgtA_sep {m k : ℕ} (h : Reach allowed (sep m) (tgtA m) k) :
    Reach allowed (start m) (sep m) k := by
  have := reach_swP h; rw [swP_tgtA, swP_sep] at this; exact this.symm

/-- Every two-move (detour) path for objective (a) is longer than `2 b_m + 1`. -/
theorem detA_gt (m : ℕ) {K : ℕ} (h : Norm allowed (start m) .N1 (tgtA m) .N2 K 2) :
    2 * b m + 1 < K := by
  obtain ⟨r, z₁, z₂, k₁, k₂, k₃, hl1, hl2, h1, h2, h3, rfl⟩ := h.two_inv
  rcases m with _ | m
  · simp [b]
  · have := detA_bound (by omega) hl1 hl2 h1 h2 h3
    have := thmH_arith (m + 1) (by omega)
    omega

/-- **Theorem H** (proof.md Section 10.4): `A_n = 2 B_{n-1} + 1` for every `n ≥ 1`. -/
theorem thmH (m : ℕ) : A (m + 1) = 2 * B m + 1 := by
  apply le_antisymm
  · have hb := reach_B m
    have := (hb.lift .N1).trans (Reach.step (Step.head (headLegal_sep m))
      ((reach_sep_tgtA hb).lift .N2))
    exact dist_le (by rw [start_succ, tgtA_succ]; convert this using 1 <;> omega)
  · apply le_dist (reach_A (m + 1))
    intro K hK
    rw [start_succ, tgtA_succ] at hK
    obtain ⟨K', t, hKK, hn⟩ := reach_norm atMostThree_allowed hK
    rcases hn.cases_ne (by decide) with ⟨z, k₁, k₂, hl, h1, h2, rfl⟩ |
      ⟨r, z₁, z₂, k₁, k₂, k₃, hl1, hl2, h1, h2, h3, rfl⟩
    · have lz : z.length = m := h1.length_eq.trans (length_start _)
      have e := gate_sep (h1.valid (valid_start _)) hl.2.2.2.1 hl.2.2.2.2
      rw [lz] at e; subst e
      have := dist_le h1
      have := dist_le (reach_tgtA_sep h2)
      unfold B; omega
    · have := detA_gt m (Norm.det r hl1 hl2 (by decide) h1 h2 h3)
      have := B_le m
      omega

end Mehiri
