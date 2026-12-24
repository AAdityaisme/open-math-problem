/-
  Step soundness (Proposition E), part 2: index bookkeeping.  Class projections of states and of their
  low parts, free digits of window nodes (`freeIdx`, `condOf`), gate sets read on states, the change of
  level `m - 1 → m`, tower bounds for the detours.
-/
import Mehiri2.PEBasic

namespace Mehiri

namespace PE

/-! ## Counting -/

theorem ndc_eq (X l : ℕ) (hX : X < 2) : ndc X l = (l + X) / 2 := cnt_mod X hX l

theorem prX_cons (X : ℕ) (a : Peg) (z : List Peg) :
    prX X (a :: z) = if (z.length + 1) % 2 = X then pf a :: prX X z else prX X z := rfl

theorem prX_drop_suffix (X : ℕ) : ∀ (k : ℕ) (w : List Peg), prX X (w.drop k) <:+ prX X w
  | 0, w => by simp
  | _ + 1, [] => by simp
  | k + 1, a :: w => by
    rw [List.drop_succ_cons]
    refine (prX_drop_suffix X k w).trans ?_
    rw [prX_cons]; split_ifs
    · exact List.suffix_cons _ _
    · exact List.suffix_refl _

theorem prX_drop_succ_of_ne {X : ℕ} {w : List Peg} {k : ℕ} (hk : k < w.length)
    (hc : ¬ (w.length - k) % 2 = X) : prX X (w.drop k) = prX X (w.drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk, prX_cons, if_neg]
  simp only [List.length_drop]
  intro h; apply hc; rwa [show w.length - (k + 1) + 1 = w.length - k by omega] at h

/-! ## Free digits of window nodes -/

theorem freeIdx_nil (lo : ℕ) (X : ℕ) (j : Fin 3) : freeIdx lo ⟨.g X j, []⟩ = [] := rfl

theorem freeIdx_cons (lo X : ℕ) (j : Fin 3) (a : Fin 3) (d : List (Fin 3)) :
    freeIdx lo ⟨.g X j, a :: d⟩ =
      (if (lo + d.length + 1) % 2 = X then [] else [(lo + d.length + 1, a)]) ++
        freeIdx lo ⟨.g X j, d⟩ := by
  simp only [freeIdx, List.length_cons, List.range_succ, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, List.zip_cons_cons,
    List.filterMap_cons]
  split_ifs <;> simp

theorem freeIdx_labels (lo X : ℕ) (j : Fin 3) :
    ∀ (d : List (Fin 3)), ∀ e ∈ freeIdx lo ⟨.g X j, d⟩, lo < e.1 ∧ e.1 ≤ lo + d.length
  | [] => by simp [freeIdx_nil]
  | a :: d => by
    intro e he
    rw [freeIdx_cons] at he
    rcases List.mem_append.mp he with h | h
    · split_ifs at h
      · simp at h
      · simp at h; subst h; simp
    · have := freeIdx_labels lo X j d e h
      simp; omega

theorem take_map_succ (a : Peg) (w : List Peg) (k : ℕ) :
    ((a :: w).take (k + 1)).map pf = pf a :: (w.take k).map pf := rfl

/-- the free digits of the window node of a state, followed by the low part, are the class projection -/
theorem cond_app {lo X : ℕ} (hX : X < 2) (j : Fin 3) :
    ∀ (k : ℕ) (w : List Peg), w.length = lo + k →
      condOf lo ⟨.g X j, (w.take k).map pf⟩ ++ prX (1 - X) (w.drop k) = prX (1 - X) w
  | 0, w, _ => by simp [condOf, freeIdx_nil]
  | k + 1, [], h => by simp at h
  | k + 1, a :: w, h => by
    simp only [List.length_cons] at h
    have ih := cond_app (lo := lo) hX j k w (by omega)
    have hl : ((w.take k).map pf).length = k := by simp; omega
    rw [take_map_succ, condOf, freeIdx_cons, hl, List.drop_succ_cons, prX_cons, h]
    rw [condOf] at ih
    split_ifs with h1 h2 h2
    · omega
    · simpa only [List.nil_append] using ih
    · simp only [List.singleton_append, List.nil_append, List.map_cons, List.cons_append, ih]
    · omega

theorem filter_lt_nil {lo X hi : ℕ} {j : Fin 3} {d : List (Fin 3)} (h : lo + d.length ≤ hi) :
    (freeIdx lo ⟨.g X j, d⟩).filter (fun e => decide (hi < e.1)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro e he
  have := freeIdx_labels lo X j d e he
  simp; omega

theorem filter_le_all {lo X hi : ℕ} {j : Fin 3} {d : List (Fin 3)} (h : lo + d.length ≤ hi) :
    (freeIdx lo ⟨.g X j, d⟩).filter (fun e => decide (e.1 ≤ hi)) = freeIdx lo ⟨.g X j, d⟩ := by
  rw [List.filter_eq_self]
  intro e he
  have := freeIdx_labels lo X j d e he
  simp; omega

/-- the free digits above `hi` (`cst` of `mkStep`) -/
theorem cst_app {lo X hi : ℕ} (hX : X < 2) (j : Fin 3) :
    ∀ (k : ℕ) (w : List Peg), w.length = lo + k → lo ≤ hi → hi ≤ lo + k →
      ((freeIdx lo ⟨.g X j, (w.take k).map pf⟩).filter (fun e => decide (hi < e.1))).map (·.2) ++
        prX (1 - X) (w.drop (lo + k - hi)) = prX (1 - X) w
  | 0, w, _, h1, h2 => by
    obtain rfl : hi = lo := by omega
    simp [freeIdx_nil]
  | k + 1, [], h, _, _ => by simp at h
  | k + 1, a :: w, h, h1, h2 => by
    simp only [List.length_cons] at h
    have hl : ((w.take k).map pf).length = k := by simp; omega
    by_cases hh : hi = lo + k + 1
    · rw [filter_lt_nil (by simp; omega)]
      simp [show lo + (k + 1) - hi = 0 by omega]
    have ih := cst_app hX j k w (by omega) h1 (by omega)
    rw [take_map_succ, freeIdx_cons, hl, List.filter_append,
      show lo + (k + 1) - hi = (lo + k - hi) + 1 by omega, List.drop_succ_cons, prX_cons, h]
    split_ifs with c1 c2 c2
    · omega
    · simpa only [List.filter_nil, List.nil_append] using ih
    · simp only [List.filter_cons, List.filter_nil]
      rw [if_pos (by simp; omega)]
      simp only [List.singleton_append, List.nil_append, List.map_cons, List.cons_append, ih]
    · omega

/-- the free digits at or below `hi` (`ext` of `mkStep`) -/
theorem ext_app {lo X hi : ℕ} (hX : X < 2) (j : Fin 3) :
    ∀ (k : ℕ) (w : List Peg), w.length = lo + k → lo ≤ hi → hi ≤ lo + k →
      ((freeIdx lo ⟨.g X j, (w.take k).map pf⟩).filter (fun e => decide (e.1 ≤ hi))).map (·.2) ++
        prX (1 - X) (w.drop k) = prX (1 - X) (w.drop (lo + k - hi))
  | 0, w, _, h1, h2 => by
    obtain rfl : hi = lo := by omega
    simp [freeIdx_nil]
  | k + 1, [], h, _, _ => by simp at h
  | k + 1, a :: w, h, h1, h2 => by
    simp only [List.length_cons] at h
    have hl : ((w.take k).map pf).length = k := by simp; omega
    by_cases hh : hi = lo + k + 1
    · have hk : ((a :: w).take (k + 1)).map pf = pf a :: (w.take k).map pf := rfl
      rw [filter_le_all (by rw [hk]; simp; omega), show lo + (k + 1) - hi = 0 by omega,
        List.drop_zero]
      have := cond_app (lo := lo) hX j (k + 1) (a :: w) (by simp; omega)
      exact this
    have ih := ext_app hX j k w (by omega) h1 (by omega)
    rw [take_map_succ, freeIdx_cons, hl, List.filter_append,
      show lo + (k + 1) - hi = (lo + k - hi) + 1 by omega, List.drop_succ_cons, List.drop_succ_cons]
    split_ifs with c1
    · simpa only [List.filter_nil, List.nil_append] using ih
    · simp only [List.filter_cons, List.filter_nil]
      rw [if_neg (by simp; omega)]
      simpa only [List.nil_append] using ih

/-! ## Gate sets on states -/

theorem inG_cons {X : ℕ} {j : Fin 3} {a : Peg} {z : List Peg} (hX : X < 2) (h : InG X j (a :: z)) :
    InG X j z ∧ ((z.length + 1) % 2 = X → pf a = j) ∧ (¬ (z.length + 1) % 2 = X → pf a ≠ sw3 j) := by
  obtain ⟨h1, h2⟩ := h
  rw [prX_cons] at h1 h2
  by_cases hc : (z.length + 1) % 2 = X
  · rw [if_pos hc] at h1
    have hc' : ¬ (z.length + 1) % 2 = 1 - X := by omega
    rw [if_neg hc'] at h2
    simp only [List.length_cons, List.replicate_succ, List.cons.injEq] at h1
    exact ⟨⟨h1.2, h2⟩, fun _ => h1.1, fun h => absurd hc h⟩
  · rw [if_neg hc] at h1
    have hc' : (z.length + 1) % 2 = 1 - X := by omega
    rw [if_pos hc'] at h2
    simp only [List.mem_cons, not_or] at h2
    exact ⟨⟨h1, h2.2⟩, fun h => absurd h hc, fun _ e => h2.1 (e ▸ rfl)⟩

theorem inG_drop {X : ℕ} {j : Fin 3} (hX : X < 2) : ∀ (k : ℕ) (z : List Peg), InG X j z → InG X j (z.drop k)
  | 0, _, h => h
  | _ + 1, [], h => h
  | k + 1, a :: z, h => inG_drop hX k z (inG_cons hX h).1

theorem prX_rep_of_inG {X : ℕ} {j : Fin 3} {z : List Peg} (h : InG X j z) :
    prX X z = rep (ndc X z.length) j := by
  rw [h.1, prX_length rfl]

theorem parPeg_eq_of_class {L m : ℕ} (h : L % 2 = m % 2) : parPeg m = parPeg L := by
  unfold parPeg; split_ifs <;> first | rfl | omega

theorem allowed_par_same {L m : ℕ} (h : L % 2 = m % 2) : allowed L (parPeg m) := by
  rw [parPeg_eq_of_class h]; exact allowed_parPeg L

/-- the smaller discs at a move of disc `m` between `N1` and its parity peg: `G(φ, 2)` -/
theorem inG_N1par {m : ℕ} {w : List Peg} (hv : Valid allowed w) (h1 : Peg.N1 ∉ w)
    (h2 : parPeg m ∉ w) : InG (m % 2) 2 w := by
  have a1 : pf .N1 ∉ prX (m % 2) w := notMem_proj (fun _ _ => by simp [allowed]) hv h1
  have a2 : pf (parPeg m) ∉ prX (m % 2) w := notMem_proj (fun L hL => allowed_par_same hL) hv h2
  rw [pf_parPeg] at a2
  refine ⟨eq_rep_of_avoid (a := 0) (b := 1) (by decide) (by decide) (by decide) a1 a2, ?_⟩
  exact notMem_proj (fun _ _ => by simp [allowed]) hv h1

/-- the smaller discs at a move of disc `m` between `N2` and its parity peg: `G(φ, 0)` -/
theorem inG_N2par {m : ℕ} {w : List Peg} (hv : Valid allowed w) (h1 : Peg.N2 ∉ w)
    (h2 : parPeg m ∉ w) : InG (m % 2) 0 w := by
  have a1 : pf .N2 ∉ prX (m % 2) w := notMem_proj (fun _ _ => by simp [allowed]) hv h1
  have a2 : pf (parPeg m) ∉ prX (m % 2) w := notMem_proj (fun L hL => allowed_par_same hL) hv h2
  rw [pf_parPeg] at a2
  refine ⟨eq_rep_of_avoid (a := 2) (b := 1) (by decide) (by decide) (by decide) a1 a2, ?_⟩
  exact notMem_proj (fun _ _ => by simp [allowed]) hv h1

theorem prX_swP (X : ℕ) (w : List Peg) : prX X (w.map swP) = (prX X w).map sw3 := proj_swP _ w

theorem inG_swP {X : ℕ} {w : List Peg} (h : InG X 0 w) : InG X 2 (w.map swP) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [prX_swP, h1]; simp [List.map_replicate, sw3]
  · rw [prX_swP]; intro hm
    rw [show (sw3 2 : Fin 3) = sw3 (sw3 0) by decide, mem_map_sw3] at hm
    exact h2 hm

theorem prX_sep (X : ℕ) (n : ℕ) : prX X (sep n) = rep (ndc X n) 1 :=
  proj_mk (fun L _ => pf_parPeg L) n

theorem prX_start (X : ℕ) (n : ℕ) : prX X (start n) = rep (ndc X n) 0 :=
  proj_mk (fun _ _ => rfl) n

/-- class-`X` tower bound along a path -/
theorem tower_bound {X : ℕ} (hX : X < 2) {x y : List Peg} {k : ℕ} (hv : Valid allowed x)
    (h : Reach allowed x y k) {a b : Fin 3} (hab : a ≠ b)
    (hx : prX X x = rep (ndc X x.length) a) (hy : prX X y = rep (ndc X x.length) b) :
    2 ^ ndc X x.length - 1 ≤ k := by
  obtain ⟨k1, k2, he, h1, -⟩ := Reach.proj2 (classInj X) (classInj' X hX) h hv
  have h1' : Reach al3 (prX X x) (prX X y) k1 := h1
  rw [hx, hy] at h1'
  have := tower_lb _ hab k1 h1'
  omega

/-! ## Levels -/

theorem loOf_pred {m : ℕ} (hm : 5 ≤ m) : loOf (m - 1) + 1 = loOf m := by unfold loOf; omega

theorem lvl_ndc {m : ℕ} : ndc (1 - m % 2) (loOf (m - 1)) = ndc (1 - m % 2) (loOf m) := by
  rw [ndc_eq _ _ (by omega), ndc_eq _ _ (by omega)]
  unfold loOf; omega

theorem lvl_drop {m : ℕ} (hm : 1 ≤ m) {w : List Peg} (hw : w.length = m - 1) :
    prX (1 - m % 2) (w.drop ((m - 1) - loOf (m - 1))) = prX (1 - m % 2) (w.drop (WOf m)) := by
  unfold WOf
  by_cases h5 : 5 ≤ m
  · rw [show (m - 1) - loOf (m - 1) = (m - 1 - loOf m) + 1 by unfold loOf; omega]
    symm
    apply prX_drop_succ_of_ne
    · unfold loOf; omega
    · unfold loOf; omega
  · rw [show loOf (m - 1) = loOf m by unfold loOf; omega]

theorem lvl_sii (m : ℕ) : (ndc (1 - m % 2) (loOf m) : ℤ) + siiOff m = (ndc (1 - m % 2) (m - 3) : ℕ) := by
  rw [ndc_eq _ _ (by omega), ndc_eq _ _ (by omega)]
  unfold loOf siiOff
  split_ifs <;> omega

theorem lvl_W (m : ℕ) : loOf m + WOf m = m - 1 := by simp only [WOf, loOf]; omega

end PE

end Mehiri
