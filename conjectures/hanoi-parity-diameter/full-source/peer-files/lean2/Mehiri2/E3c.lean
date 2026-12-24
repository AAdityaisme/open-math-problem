/-
  Lemma E3 of extraction.md (Section 4.2) for the computed tables: `base0`, `expand`, `lookAt`, `topE`
  are sound E-tables (`ESound`).
-/
import Mehiri2.E3b

namespace Mehiri

/-! ## Deleting the window discs -/

theorem reach_append_delete {x y : List Peg} :
    ∀ (p q : List Peg) {k : ℕ}, p.length = q.length → Reach allowed (p ++ x) (q ++ y) k →
      ∃ j, Reach allowed x y j ∧ j ≤ k
  | [], [], k, _, h => ⟨k, h, le_rfl⟩
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | a :: p, b :: q, k, hl, h => by
    obtain ⟨j, hj, hjk⟩ := reach_cons_delete h
    obtain ⟨i, hi, hij⟩ := reach_append_delete p q (by simpa using hl) hj
    exact ⟨i, hi, by split_ifs at hjk <;> omega⟩

theorem valid_append_right : ∀ (a b : List Peg), Valid allowed (a ++ b) → Valid allowed b
  | [], _, h => h
  | _ :: a, b, h => valid_append_right a b h.2

theorem prX_one (z : List Peg) : prX 1 z = proj (fun L => ¬ L % 2 = 0) pf z :=
  proj_congr (fun L => by omega) pf z

section E3
variable {V : Type} (N : Num V) (ev : V → ℚ) (hN : NumOK N ev)
  (tcX : ℕ → Fin 3 → List Ev → Fin 3 → V) (lo : ℕ) (htc : TcOK ev tcX lo)

/-- the low parts of two states joined by a path: class-wise three-peg walks -/
theorem low_walks {x y : List Peg} {k : ℕ} (hv : Valid allowed x) (h : Reach allowed x y k) :
    ∃ k0 k1, EW (prX 0 x) [] (prX 0 y) k0 ∧ EW (prX 1 x) [] (prX 1 y) k1 ∧ k0 + k1 = k := by
  obtain ⟨k0, k1, he, h0, h1⟩ := Reach.proj2 (classInj 0) (classInj' 0 (by norm_num)) h hv
  refine ⟨k0, k1, EW.of_reach h0, ?_, he⟩
  rw [prX_one, prX_one]; exact EW.of_reach h1

include hN in
/-- **Base case** (P3): no window disc is followed; class projection of the low parts. -/
theorem base0_sound (w : ℕ) : ESound ev lo w (fun _ _ => base0 N) := by
  intro X Y x y D hX hY mX mY hv hr
  have hx : x.length = lo + w := by rw [mX.1, hX]
  have hy : y.length = lo + w := by rw [mY.1, hY]
  have hr' : Reach allowed (x.take w ++ x.drop w) (y.take w ++ y.drop w) D := by
    simpa only [List.take_append_drop] using hr
  obtain ⟨j, hj, hjD⟩ := reach_append_delete _ _ (by simp [hx, hy]) hr'
  have hv' : Valid allowed (x.take w ++ x.drop w) := by rw [List.take_append_drop]; exact hv
  have hvd : Valid allowed (x.drop w) := valid_append_right _ _ hv'
  obtain ⟨k0, k1, h0, h1, he⟩ := low_walks hvd hj
  refine ⟨_, List.mem_singleton_self _, k0, k1, h0, h1, ?_⟩
  simp only [hN.zero, zero_add]
  exact_mod_cast (he ▸ hjD)

/-! ## The recursion step (Lemma E3) -/

theorem match_tail {lo w : ℕ} {X : Node} {P : Peg} {x' : List Peg} (hX : X.dig.length = w + 1)
    (mX : Match lo X (P :: x')) :
    nodeHead X = pf P ∧ (nodeTail X).dig.length = w ∧ Match lo (nodeTail X) x' ∧
      x'.length = lo + w := by
  obtain ⟨m1, m2, m3⟩ := mX
  rw [hX] at m1 m2 m3
  have hx' : x'.length = lo + w := by simp at m1; omega
  have hd : X.dig = pf P :: (x'.take w).map pf := by rw [← m2]; simp
  have ht : (nodeTail X).dig = (x'.take w).map pf := by simp [nodeTail, hd]
  have htl : (nodeTail X).dig.length = w := by rw [ht]; simp; omega
  refine ⟨by simp [nodeHead, hd], htl, ⟨by rw [htl, hx'], by rw [htl, ht], ?_⟩, hx'⟩
  rw [htl]
  simpa [nodeTail] using m3

include hN htc in
/-- **Lemma E3** (one level): `expand` of a sound table is sound. -/
theorem expand_sound (w : ℕ) (look : Look V) (hl : ESound ev lo w look) :
    ESound ev lo (w + 1) (fun X Y => expand N tcX lo w look X Y) := by
  intro X Y x y D hX hY mX mY hv hr
  obtain ⟨P, x', rfl⟩ : ∃ P x', x = P :: x' := by
    cases x with
    | nil => have := mX.1; rw [hX, List.length_nil] at this; omega
    | cons P x' => exact ⟨P, x', rfl⟩
  obtain ⟨Q, y', rfl⟩ : ∃ Q y', y = Q :: y' := by
    cases y with
    | nil => have := mY.1; rw [hY, List.length_nil] at this; omega
    | cons Q y' => exact ⟨Q, y', rfl⟩
  obtain ⟨hhX, htX, mX', hx'⟩ := match_tail hX mX
  obtain ⟨hhY, htY, mY', hy'⟩ := match_tail hY mY
  have hvy : Valid allowed (Q :: y') := hr.valid hv
  have hvx' : Valid allowed x' := hv.2
  have hPa : allowed (lo + w + 1) P := by have := hv.1; rwa [hx'] at this
  have hQa : allowed (lo + w + 1) Q := by have := hvy.1; rwa [hy'] at this
  simp only [List.drop_succ_cons]
  have l0 : ∀ z : List Peg, z.length = lo + w → (prX 0 (z.drop w)).length = ndc 0 lo :=
    fun z hz => prX_length (by simp [hz])
  have l1 : ∀ z : List Peg, z.length = lo + w → (prX 1 (z.drop w)).length = ndc 1 lo :=
    fun z hz => prX_length (by simp [hz])
  show ∃ e ∈ expand N tcX lo w look X Y, _
  unfold expand
  simp only [hhX, hhY]
  by_cases hpq : pf P = pf Q
  · -- the head disc does not move (P1)
    rw [if_pos hpq]
    have hPQ : P = Q := pf_inj_of_allowed hPa hQa hpq
    subst hPQ
    obtain ⟨j, hj, hjD⟩ := reach_cons_delete hr
    obtain ⟨e, he, L0, L1, h0, h1, hb⟩ := hl _ _ x' y' j htX htY mX' mY' hvx' hj
    refine ⟨e, he, L0, L1, h0, h1, ?_⟩
    simp only [if_true, add_zero] at hjD
    have : (j : ℚ) ≤ D := by exact_mod_cast hjD
    linarith
  rw [if_neg hpq]
  have hPQ : P ≠ Q := fun e => hpq (e ▸ rfl)
  obtain ⟨k', t, hk'D, hn⟩ := reach_norm atMostThree_allowed hr
  have hk'D' : (k' : ℚ) ≤ D := by exact_mod_cast hk'D
  -- the final reduction
  apply fun (h : ∃ f : (Summ × Summ) × V, f ∈ _ ∧ ∃ N0 N1, SemS f.1.1 (prX 0 (x'.drop w)) (prX 0 (y'.drop w)) N0 ∧
      SemS f.1.2 (prX 1 (x'.drop w)) (prX 1 (y'.drop w)) N1 ∧ ev f.2 + N0 + N1 ≤ D) => by
    obtain ⟨f, hf, N0, N1, h0, h1, hb⟩ := h
    obtain ⟨f', hf', he1, he2⟩ := reduce_sound N hN pairCode _ f hf
    refine ⟨f', hf', N0, N1, he1 ▸ h0, he1 ▸ h1, by linarith⟩
  rcases hn.cases_ne hPQ with ⟨z, k1, k2, hlg, h1, h2, hk⟩ |
      ⟨R, z1, z2, k1, k2, k3, hl1, hl2, h1, h2, h3, hk⟩
  · -- Dir: one move of the head disc, through one gate node
    have hz : z.length = lo + w := by rw [h1.length_eq, hx']
    have hvz : Valid allowed z := h1.valid hvx'
    obtain ⟨U, hU, mU, hUl⟩ := gate_mem hlg hvz hz
    obtain ⟨e1, he1, L0, L1, a0, a1, b1⟩ := hl _ _ x' z k1 htX hUl mX' mU hvx' h1
    obtain ⟨e2, he2, M0, M1, c0, c1, b2⟩ := hl _ _ z y' k2 hUl htY mU mY' hvz h2
    obtain ⟨f, hf, N0, N1, d0, d1, b3⟩ := junc_sound N ev hN tcX lo htc U _ _ (N.nat 1) he1 he2
      (l0 _ hx') (l0 _ hz) (l0 _ hy') (l1 _ hx') (l1 _ hz) (l1 _ hy') a0 a1 c0 c1
      (tok_sound lo (gate_kind hU) mU hUl 0 (by norm_num))
      (tok_sound lo (gate_kind hU) mU hUl 1 (by norm_num))
    refine ⟨f, List.mem_append_left _ (List.mem_flatMap.mpr ⟨U, hU, hf⟩), N0, N1, d0, d1, ?_⟩
    rw [hN.nat] at b3
    have : ((k1 + 1 + k2 : ℕ) : ℚ) ≤ D := by rw [← hk]; exact hk'D'
    push_cast at this b3
    linarith
  · -- Det: two moves of the head disc, through two gate nodes
    have hz1 : z1.length = lo + w := by rw [h1.length_eq, hx']
    have hz2 : z2.length = lo + w := by rw [h2.length_eq, hz1]
    have hvz1 : Valid allowed z1 := h1.valid hvx'
    have hvz2 : Valid allowed z2 := h2.valid hvz1
    have hRa : allowed (lo + w + 1) R := by have := hl1.2.2.1; rwa [hz1] at this
    have hthird : pf R = third (pf P) (pf Q) := pf_third hPa hQa hRa hPQ hl1.1 (fun e => hl2.1 e.symm)
    obtain ⟨U1, hU1, mU1, hU1l⟩ := gate_mem hl1 hvz1 hz1
    obtain ⟨U2, hU2, mU2, hU2l⟩ := gate_mem hl2 hvz2 hz2
    rw [hthird] at hU1 hU2
    obtain ⟨e1, he1, L0, L1, a0, a1, b1⟩ := hl _ _ x' z1 k1 htX hU1l mX' mU1 hvx' h1
    obtain ⟨e2, he2, M0, M1, c0, c1, b2⟩ := hl _ _ z1 z2 k2 hU1l hU2l mU1 mU2 hvz1 h2
    obtain ⟨g, hg, G0, G1, d0, d1, b3⟩ := junc_sound N ev hN tcX lo htc U1 _ _ N.zero he1 he2
      (l0 _ hx') (l0 _ hz1) (l0 _ hz2) (l1 _ hx') (l1 _ hz1) (l1 _ hz2) a0 a1 c0 c1
      (tok_sound lo (gate_kind hU1) mU1 hU1l 0 (by norm_num))
      (tok_sound lo (gate_kind hU1) mU1 hU1l 1 (by norm_num))
    obtain ⟨g', hg', hge1, hge2⟩ := reduce_sound N hN pairCode _ g hg
    obtain ⟨e3, he3, K0, K1, i0, i1, b4⟩ := hl _ _ z2 y' k3 hU2l htY mU2 mY' hvz2 h3
    obtain ⟨f, hf, N0, N1, j0, j1, b5⟩ := junc_sound N ev hN tcX lo htc U2 _ _ (N.nat 2) hg' he3
      (l0 _ hx') (l0 _ hz2) (l0 _ hy') (l1 _ hx') (l1 _ hz2) (l1 _ hy')
      (hge1 ▸ d0) (hge1 ▸ d1) i0 i1
      (tok_sound lo (gate_kind hU2) mU2 hU2l 0 (by norm_num))
      (tok_sound lo (gate_kind hU2) mU2 hU2l 1 (by norm_num))
    refine ⟨f, List.mem_append_right _ (List.mem_flatMap.mpr ⟨U1, hU1,
      List.mem_flatMap.mpr ⟨U2, hU2, hf⟩⟩), N0, N1, j0, j1, ?_⟩
    rw [hN.nat] at b5
    rw [hN.zero] at b3
    have : ((k1 + k2 + k3 + 2 : ℕ) : ℚ) ≤ D := by rw [← hk]; exact hk'D'
    push_cast at this b5
    linarith

/-! ## Memo tables and the lookup of every level -/

theorem ESound.of_cases {w : ℕ} {look l1 l2 : Look V} (h1 : ESound ev lo w l1)
    (h2 : ESound ev lo w l2) (h : ∀ X Y, look X Y = l1 X Y ∨ look X Y = l2 X Y) :
    ESound ev lo w look := by
  intro X Y x y D hX hY mX mY hv hr
  rcases h X Y with e | e
  · rw [e]; exact h1 X Y x y D hX hY mX mY hv hr
  · rw [e]; exact h2 X Y x y D hX hY mX mY hv hr

theorem getD_mem_or {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => right; rfl
  | some a => left; exact List.mem_of_getElem? h

theorem memoLook_cases (f : Node → Node → Tab V) (ns : List Node) (X Y : Node) :
    memoLook N (ns.map (fun X => ns.map (fun Y => ((X, Y), f X Y)))) ns X Y = f X Y ∨
      memoLook N (ns.map (fun X => ns.map (fun Y => ((X, Y), f X Y)))) ns X Y = base0 N := by
  unfold memoLook
  simp only
  split
  · rename_i e he
    have hmem := List.mem_of_getElem? he
    split_ifs with hxy
    · left
      rcases getD_mem_or (ns.map (fun X => ns.map (fun Y => ((X, Y), f X Y)))) (ns.idxOf X) [] with
        hr | hr
      · obtain ⟨X0, -, hX0⟩ := List.mem_map.mp hr
        rw [← hX0] at hmem
        obtain ⟨Y0, -, rfl⟩ := List.mem_map.mp hmem
        simp only at hxy ⊢
        rw [hxy.1, hxy.2]
      · rw [hr] at hmem; simp at hmem
    · right; rfl
  · right; rfl

include hN htc in
/-- **Every lookup level is sound.** -/
theorem lookAt_sound : ∀ w, ESound ev lo w (lookAt N tcX lo w)
  | 0 => base0_sound N ev hN lo 0
  | w + 1 => by
    have ih := lookAt_sound w
    refine ESound.of_cases ev lo (expand_sound N ev hN tcX lo htc w _ ih) (base0_sound N ev hN lo (w + 1)) ?_
    intro X Y
    exact memoLook_cases N _ _ X Y

include hN htc in
/-- **The top table is sound.** -/
theorem topE_sound (W : ℕ) : ESound ev lo W (topE N tcX lo W (lookAt N tcX lo (W - 1))) := by
  cases W with
  | zero => exact base0_sound N ev hN lo 0
  | succ w =>
    simp only [Nat.add_sub_cancel]
    exact expand_sound N ev hN tcX lo htc w _ (lookAt_sound N ev hN tcX lo htc w)

end E3

end Mehiri
