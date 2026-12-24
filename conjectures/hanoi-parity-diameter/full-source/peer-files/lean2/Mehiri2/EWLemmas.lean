/-
  Basic lemmas on constrained three-peg walks `EW` (extraction.md Section 2, (W1)-(W7)), the trimming of
  event lists (`evNorm`, `trimEv`), and the decomposition of a walk at the first move of the largest disc
  (the combinatorial core of Lemma E1).
-/
import Mehiri2.Walk3

namespace Mehiri

/-! ## Walks -/

theorem EW.toReach {u v : List (Fin 3)} {es : List Ev} {L : ℕ} (h : EW u es v L) :
    Reach al3 u v L := by
  induction h with
  | nil u => exact Reach.refl u
  | ev _ _ ih => exact ih
  | step hs _ ih => exact Reach.step hs ih

theorem EW.of_reach {u v : List (Fin 3)} {L : ℕ} (h : Reach al3 u v L) : EW u [] v L := by
  obtain ⟨π, rfl⟩ := h
  induction π with
  | nil x => exact EW.nil x
  | cons hs _ ih => exact EW.step hs ih

theorem EW.length_eq {u v : List (Fin 3)} {es : List Ev} {L : ℕ} (h : EW u es v L) :
    v.length = u.length :=
  h.toReach.length_eq

theorem EW.trans {u v w : List (Fin 3)} {es es' : List Ev} {L L' : ℕ} (h : EW u es v L)
    (h' : EW v es' w L') : EW u (es ++ es') w (L + L') := by
  induction h with
  | nil u => simpa using h'
  | ev hs _ ih => exact EW.ev hs (ih h')
  | step hs _ ih => rw [Nat.add_right_comm]; exact EW.step hs (ih h')

theorem EW.reach_trans {u v w : List (Fin 3)} {es : List Ev} {L L' : ℕ} (h : Reach al3 u v L)
    (h' : EW v es w L') : EW u es w (L + L') := by
  simpa using (EW.of_reach h).trans h'

theorem EW.trans_reach {u v w : List (Fin 3)} {es : List Ev} {L L' : ℕ} (h : EW u es v L)
    (h' : Reach al3 v w L') : EW u es w (L + L') := by
  simpa using h.trans (EW.of_reach h')

theorem EW.sublist {u v : List (Fin 3)} {es es' : List Ev} {L : ℕ} (hs : List.Sublist es' es)
    (h : EW u es v L) : EW u es' v L := by
  induction h generalizing es' with
  | nil u => rw [List.sublist_nil.mp hs]; exact EW.nil u
  | ev hsat _ ih =>
    rcases List.sublist_cons_iff.mp hs with h1 | ⟨r, rfl, h2⟩
    · exact ih h1
    · exact EW.ev hsat (ih h2)
  | step hst _ ih => exact EW.step hst (ih hs)

theorem mem_map_sw3 {a : Fin 3} {l : List (Fin 3)} : sw3 a ∈ l.map sw3 ↔ a ∈ l := by
  constructor
  · intro h
    obtain ⟨b, hb, he⟩ := List.mem_map.mp h
    rwa [← sw3_inj he]
  · intro h; exact List.mem_map.mpr ⟨a, h, rfl⟩

theorem Ev.Sat.mir {e : Ev} {u : List (Fin 3)} (h : e.Sat u) : e.mir.Sat (u.map sw3) := by
  unfold Ev.Sat Ev.mir at *
  rw [← List.map_drop]
  rwa [mem_map_sw3]

theorem EW.mirror {u v : List (Fin 3)} {es : List Ev} {L : ℕ} (h : EW u es v L) :
    EW (u.map sw3) (es.map Ev.mir) (v.map sw3) L := by
  induction h with
  | nil u => exact EW.nil _
  | ev hsat _ ih => exact EW.ev hsat.mir ih
  | step hst _ ih => exact EW.step (hst.map sw3 sw3_inj (fun _ _ _ => trivial)) ih

theorem EW.reverse {u v : List (Fin 3)} {es : List Ev} {L : ℕ} (h : EW u es v L) :
    EW v es.reverse u L := by
  induction h with
  | nil u => exact EW.nil u
  | ev hsat _ ih => simpa using ih.trans (EW.ev hsat (EW.nil _))
  | step hst _ ih => simpa using ih.trans (EW.step hst.symm (EW.nil _))

theorem EW.lift (p : Fin 3) {u v : List (Fin 3)} {es : List Ev} {L : ℕ} (h : EW u es v L) :
    EW (p :: u) (es.map fun e => ⟨e.p, e.δ + 1⟩) (p :: v) L := by
  induction h with
  | nil u => exact EW.nil _
  | ev hsat _ ih => exact EW.ev hsat ih
  | step hst _ ih => exact EW.step (Step.tail p hst) ih

/-! ## Trimming -/

theorem evNorm_sublist : ∀ es : List Ev, List.Sublist (evNorm es) es
  | [] => List.Sublist.slnil
  | e :: es => by
    have ih := evNorm_sublist es
    rw [evNorm]
    split
    · exact List.Sublist.cons_cons e (List.nil_sublist _)
    · rename_i f fs hfs
      rw [hfs] at ih
      split
      · exact ih.cons e
      · exact ih.cons_cons e

theorem dropSat_suffix (s : Shape) : ∀ l : List Ev, dropSat s l <:+ l
  | [] => List.suffix_refl _
  | e :: es => by
    rw [dropSat]
    split
    · exact (dropSat_suffix s es).trans (List.suffix_cons e es)
    · exact List.suffix_refl _

theorem trimEv_sublist_filter (x y : Shape) (es : List Ev) :
    List.Sublist (trimEv x y es) (es.filter evOk) := by
  unfold trimEv
  have h1 := (dropSat_suffix y (dropSat x (evNorm (es.filter evOk))).reverse).sublist.reverse
  rw [List.reverse_reverse] at h1
  exact h1.trans ((dropSat_suffix x _).sublist.trans (evNorm_sublist _))

theorem trimEv_sublist (x y : Shape) (es : List Ev) : List.Sublist (trimEv x y es) es :=
  (trimEv_sublist_filter x y es).trans List.filter_sublist

theorem trimEv_delta {x y : Shape} {es : List Ev} {e : Ev} (he : e ∈ trimEv x y es) : e.δ = 0 := by
  have h := (trimEv_sublist_filter x y es).subset he
  rw [List.mem_filter] at h
  have h2 := h.2
  simp only [evOk, Bool.and_eq_true, beq_iff_eq] at h2
  exact h2.1

theorem altList_length (a : Fin 3) : ∀ n, (altList a n).length = n
  | 0 => rfl
  | n + 1 => by simp [altList, altList_length _ n]

theorem take_altList : ∀ (a : Fin 3) (k n : ℕ), (altList a n).take k = altList a (min k n)
  | _, 0, n => by simp [altList]
  | _, k + 1, 0 => by simp [altList]
  | a, k + 1, n + 1 => by
    simp only [altList, List.take_succ_cons, take_altList (sw3 a) k n]
    rw [Nat.add_min_add_right, altList]

theorem prefix_altList {l : List Ev} {a : Fin 3} {n : ℕ} (h : l <+: altList a n) :
    l = altList a l.length := by
  have h1 := List.prefix_iff_eq_take.mp h
  rw [take_altList] at h1
  have h2 := congrArg List.length h1
  rw [altList_length] at h2
  calc l = altList a (min l.length n) := h1
    _ = altList a l.length := by rw [← h2]

theorem sw3_of_ne {a b : Fin 3} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b) : b = sw3 a := by
  revert a b; decide

theorem evNorm_alt : ∀ es : List Ev, (∀ e ∈ es, e.δ = 0 ∧ e.p ≠ 1) →
    ∀ f fs, evNorm es = f :: fs → f :: fs = altList f.p (fs.length + 1)
  | [], _, f, fs, h => by simp [evNorm] at h
  | e :: es, hes, f, fs, h => by
    have he := hes e (List.mem_cons_self ..)
    have hes' : ∀ e ∈ es, e.δ = 0 ∧ e.p ≠ 1 := fun e' h' => hes e' (List.mem_cons_of_mem _ h')
    have ih := evNorm_alt es hes'
    rw [evNorm] at h
    split at h
    · obtain ⟨h1, h2⟩ := List.cons.inj h
      subst h1 h2
      obtain ⟨p, δ⟩ := e
      simp only at he
      simp [altList, he.1]
    · rename_i g gs hgs
      have hg := ih g gs hgs
      split at h
      · obtain ⟨h1, h2⟩ := List.cons.inj h
        subst h1 h2; exact hg
      · rename_i hne
        obtain ⟨h1, h2⟩ := List.cons.inj h
        subst h1 h2
        have hgm : g ∈ es := (evNorm_sublist es).subset (by rw [hgs]; exact List.mem_cons_self ..)
        have hg' := hes' g hgm
        have hp : g.p = sw3 e.p := by
          refine sw3_of_ne he.2 hg'.2 ?_
          intro hpe
          apply hne
          obtain ⟨p1, d1⟩ := e; obtain ⟨p2, d2⟩ := g
          simp only at hpe he hg'
          rw [hpe, he.1, hg'.1]
        obtain ⟨p, δ⟩ := e
        simp only at he hp ⊢
        have e2 : altList p ((g :: gs).length + 1) = ⟨p, 0⟩ :: altList (sw3 p) (gs.length + 1) := rfl
        rw [e2, ← hp, ← hg, he.1]

theorem dropSat_tw_alt (a : Fin 3) : ∀ (c : Fin 3) (n : ℕ), ∃ m,
    dropSat (Shape.tw a) (altList c n) = altList a m
  | _, 0 => ⟨0, rfl⟩
  | c, n + 1 => by
    by_cases h : a = c
    · subst h
      exact ⟨n + 1, by simp [altList, dropSat, shSat, Shape.tw]⟩
    · obtain ⟨m, hm⟩ := dropSat_tw_alt a (sw3 c) n
      refine ⟨m, ?_⟩
      have : shSat (Shape.tw a) ⟨c, 0⟩ = true := by simp [shSat, Shape.tw, h]
      rw [altList, dropSat, if_pos this, hm]

theorem trimEv_tower (a b : Fin 3) (es : List Ev) :
    trimEv (Shape.tw a) (Shape.tw b) es = altList a (trimEv (Shape.tw a) (Shape.tw b) es).length := by
  have hN : ∃ c n, evNorm (es.filter evOk) = altList c n := by
    rcases hn : evNorm (es.filter evOk) with _ | ⟨f, fs⟩
    · exact ⟨0, 0, rfl⟩
    · refine ⟨f.p, fs.length + 1, evNorm_alt _ ?_ f fs hn⟩
      intro e he
      rw [List.mem_filter] at he
      have h2 := he.2
      simp only [evOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h2
      exact h2
  obtain ⟨c, n, hcn⟩ := hN
  obtain ⟨m, hm⟩ := dropSat_tw_alt a c n
  apply prefix_altList (n := m)
  unfold trimEv
  rw [hcn, hm]
  have := List.reverse_prefix.mpr (dropSat_suffix (Shape.tw b) (altList a m).reverse)
  rwa [List.reverse_reverse] at this

/-! ## Decomposition at the first move of the largest disc -/

theorem third_ne {d d' : Fin 3} (h : d ≠ d') : third d d' ≠ d ∧ third d d' ≠ d' := by
  revert d d'; decide

/-- If all events have `δ = 0`, a walk from `d :: u` to `q :: v` either never moves the largest disc
(and then no event is on peg `d`), or splits at the first move `d → d'` of the largest disc, at which the
smaller discs form the tower on the third peg. -/
theorem EW.decomp {U V : List (Fin 3)} {es : List Ev} {L : ℕ} (h : EW U es V L) :
    ∀ d u q v, U = d :: u → V = q :: v → (∀ e ∈ es, e.δ = 0) →
    (d = q ∧ (∀ e ∈ es, e.p ≠ d) ∧ EW u es v L) ∨
    (∃ j d' L1 L2, j ≤ es.length ∧ d' ≠ d ∧ (∀ e ∈ es.take j, e.p ≠ d) ∧
      EW u (es.take j) (rep u.length (third d d')) L1 ∧
      EW (d' :: rep u.length (third d d')) (es.drop j) (q :: v) L2 ∧ L = L1 + 1 + L2) := by
  induction h with
  | nil w =>
    intro d u q v hU hV _
    subst hU
    obtain ⟨rfl, rfl⟩ := List.cons.inj hV
    exact Or.inl ⟨rfl, by simp, EW.nil _⟩
  | @ev w e es w' L hsat _ ih =>
    intro d u q v hU hV hδ
    subst hU hV
    have he0 : e.δ = 0 := hδ e (List.mem_cons_self ..)
    have hsat' : e.p ∉ d :: u := by simpa [Ev.Sat, he0] using hsat
    have hpd : e.p ≠ d := fun h => hsat' (h ▸ List.mem_cons_self ..)
    have hsu : e.Sat u := by
      simp only [Ev.Sat, he0, List.drop_zero]
      exact fun h => hsat' (List.mem_cons_of_mem _ h)
    rcases ih d u q v rfl rfl (fun e' he' => hδ e' (List.mem_cons_of_mem _ he')) with
      ⟨hdq, hno, hw'⟩ | ⟨j, d', L1, L2, hj, hd', hno, h1, h2, hL⟩
    · refine Or.inl ⟨hdq, ?_, EW.ev hsu hw'⟩
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact hpd
      · exact hno e' he'
    · refine Or.inr ⟨j + 1, d', L1, L2, by simp; omega, hd', ?_, ?_, ?_, hL⟩
      · intro e' he'
        simp only [List.take_succ_cons, List.mem_cons] at he'
        rcases he' with rfl | he'
        · exact hpd
        · exact hno e' he'
      · rw [List.take_succ_cons]; exact EW.ev hsu h1
      · rw [List.drop_succ_cons]; exact h2
  | @step w w' es v' L hst hw ih =>
    intro d u q v hU hV hδ
    subst hU hV
    obtain ⟨r, u', rfl⟩ := hst.cons_left
    rcases hst.cons_inv with ⟨hl, rfl⟩ | ⟨rfl, hs'⟩
    · right
      obtain ⟨h1, h2⟩ := third_ne hl.1
      have hz := gate3 hl h1 h2
      refine ⟨0, r, 0, L, by simp, hl.1.symm, by simp, ?_, ?_, by omega⟩
      · rw [List.take_zero, ← hz]; exact EW.nil _
      · rw [List.drop_zero, ← hz]; exact hw
    · rcases ih _ u' q v rfl rfl hδ with
        ⟨hdq, hno, hw'⟩ | ⟨j, d', L1, L2, hj, hd', hno, h1, h2, hL⟩
      · exact Or.inl ⟨hdq, hno, EW.step hs' hw'⟩
      · have hlen := hs'.length_eq
        rw [hlen] at h1 h2
        exact Or.inr ⟨j, d', L1 + 1, L2, hj, hd', hno, EW.step hs' h1, h2, by omega⟩

end Mehiri
