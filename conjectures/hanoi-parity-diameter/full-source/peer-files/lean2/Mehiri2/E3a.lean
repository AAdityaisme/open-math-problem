/-
  Soundness of the combinatorial pieces of the recursion `E` (extraction.md Section 4.2):
  the reduction `reduce`, the concatenation `cat` of summaries, the tokens of a node, one junction `junc`.
-/
import Mehiri2.Sem4
import Mehiri2.EWLemmas

namespace Mehiri

/-! ## Reduction -/

section Reduce
variable {V : Type} (N : Num V) (ev : V → ℚ) (hN : NumOK N ev)

/-- every entry of `A` is dominated by an entry of `B` with the same key -/
def Dom {K : Type} (A B : List (K × V)) : Prop :=
  ∀ e ∈ A, ∃ e' ∈ B, e'.1 = e.1 ∧ ev e'.2 ≤ ev e.2

variable {ev}

theorem Dom.refl {K : Type} (A : List (K × V)) : Dom ev A A := fun e he => ⟨e, he, rfl, le_rfl⟩

theorem Dom.trans {K : Type} {A B C : List (K × V)} (h1 : Dom ev A B) (h2 : Dom ev B C) :
    Dom ev A C := by
  intro e he
  obtain ⟨e', he', h1a, h1b⟩ := h1 e he
  obtain ⟨e'', he'', h2a, h2b⟩ := h2 e' he'
  exact ⟨e'', he'', h2a.trans h1a, h2b.trans h1b⟩

theorem Dom.mono {K : Type} {A B C : List (K × V)} (h : Dom ev A B) (hs : ∀ x ∈ B, x ∈ C) :
    Dom ev A C := by
  intro e he
  obtain ⟨e', he', h1, h2⟩ := h e he
  exact ⟨e', hs _ he', h1, h2⟩

theorem Dom.append {K : Type} {A B C : List (K × V)} (h1 : Dom ev A C) (h2 : Dom ev B C) :
    Dom ev (A ++ B) C := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h

theorem sfilter_eq {α : Type} (p : α → Bool) : ∀ l : List α, sfilter p l = l.filter p
  | [] => rfl
  | x :: xs => by
    have ih := sfilter_eq p xs
    rw [sfilter, ih]
    cases h : xs.filter p with
    | nil => cases hx : p x <;> simp [hx, h]
    | cons y ys => cases hx : p x <;> simp [hx, h]

section K
variable {K : Type} [DecidableEq K]

include hN in
theorem insVs_dom (k : K) (c : V) (vs : List (K × V)) :
    Dom ev vs (insVs N k c vs) ∧ ∃ e' ∈ insVs N k c vs, e'.1 = k ∧ ev e'.2 ≤ ev c := by
  unfold insVs
  split_ifs with h
  · refine ⟨Dom.refl _, ?_⟩
    obtain ⟨e, he, h1⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨e, he, h1.1, hN.le _ _ h1.2⟩
  · refine ⟨?_, ⟨(k, c), List.mem_cons_self .., rfl, le_rfl⟩⟩
    intro e he
    by_cases hq : (decide (e.1 = k) && N.le c e.2) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      exact ⟨(k, c), List.mem_cons_self .., hq.1.symm, hN.le _ _ hq.2⟩
    · refine ⟨e, List.mem_cons_of_mem _ ?_, rfl, le_rfl⟩
      rw [sfilter_eq]
      exact List.mem_filter.mpr ⟨he, by revert hq; cases (decide (e.1 = k) && N.le c e.2) <;> simp⟩

theorem trIns_toList (h : ℕ) (k : K) (c : V) (l : Tr (K × V)) (h' : ℕ) (vs : List (K × V))
    (r : Tr (K × V)) :
    (trIns N h k c (.node l h' vs r)).toList =
      if h < h' then (trIns N h k c l).toList ++ vs ++ r.toList
      else if h' < h then l.toList ++ vs ++ (trIns N h k c r).toList
      else l.toList ++ insVs N k c vs ++ r.toList := by
  rw [trIns]
  split_ifs with h1 h2
  · split <;> rename_i heq <;> simp [Tr.toList, heq]
  · split <;> rename_i heq <;> simp [Tr.toList, heq]
  · split <;> rename_i heq <;> simp [Tr.toList, heq]

include hN in
theorem trIns_dom (h : ℕ) (k : K) (c : V) : ∀ t : Tr (K × V),
    Dom ev t.toList (trIns N h k c t).toList ∧
      ∃ e' ∈ (trIns N h k c t).toList, e'.1 = k ∧ ev e'.2 ≤ ev c
  | .leaf => by
    refine ⟨fun e he => by simp [Tr.toList] at he, ⟨(k, c), by simp [trIns, Tr.toList], rfl, le_rfl⟩⟩
  | .node l h' vs r => by
    obtain ⟨ihl1, ihl2⟩ := trIns_dom h k c l
    obtain ⟨ihr1, ihr2⟩ := trIns_dom h k c r
    obtain ⟨iv1, iv2⟩ := insVs_dom N hN k c vs
    rw [trIns_toList]
    have hT : (Tr.node l h' vs r).toList = l.toList ++ vs ++ r.toList := rfl
    rw [hT]
    split_ifs with h1 h2
    · refine ⟨Dom.append (Dom.append (ihl1.mono ?_) ((Dom.refl vs).mono ?_)) ((Dom.refl _).mono ?_), ?_⟩
      · intro x hx; simp [hx]
      · intro x hx; simp [hx]
      · intro x hx; simp [hx]
      · obtain ⟨e', he', h3, h4⟩ := ihl2
        exact ⟨e', by simp [he'], h3, h4⟩
    · refine ⟨Dom.append (Dom.append ((Dom.refl _).mono ?_) ((Dom.refl vs).mono ?_)) (ihr1.mono ?_), ?_⟩
      · intro x hx; simp [hx]
      · intro x hx; simp [hx]
      · intro x hx; simp [hx]
      · obtain ⟨e', he', h3, h4⟩ := ihr2
        exact ⟨e', by simp [he'], h3, h4⟩
    · refine ⟨Dom.append (Dom.append ((Dom.refl _).mono ?_) (iv1.mono ?_)) ((Dom.refl _).mono ?_), ?_⟩
      · intro x hx; simp [hx]
      · intro x hx; simp [hx]
      · intro x hx; simp [hx]
      · obtain ⟨e', he', h3, h4⟩ := iv2
        exact ⟨e', by simp [he'], h3, h4⟩

theorem trInsAll_cons (code : K → ℕ) (t : Tr (K × V)) (e : K × V) (es : List (K × V)) :
    trInsAll N code t (e :: es) = trInsAll N code (trIns N (code e.1) e.1 e.2 t) es := by
  rw [trInsAll]
  split <;> rename_i heq <;> rw [heq]

include hN in
theorem trInsAll_dom (code : K → ℕ) : ∀ (L : List (K × V)) (t : Tr (K × V)),
    Dom ev (t.toList ++ L) (trInsAll N code t L).toList
  | [], t => by simpa [trInsAll] using Dom.refl t.toList
  | e :: es, t => by
    rw [trInsAll_cons]
    obtain ⟨h1, h2⟩ := trIns_dom N hN (code e.1) e.1 e.2 t
    have ih := trInsAll_dom code es (trIns N (code e.1) e.1 e.2 t)
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (h1.trans (fun y hy => ih y (List.mem_append_left _ hy))) x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨e', he', h3, h4⟩ := h2
        obtain ⟨e'', he'', h5, h6⟩ := ih e' (List.mem_append_left _ he')
        exact ⟨e'', he'', h5.trans h3, h6.trans h4⟩
      · exact ih x (List.mem_append_right _ hx)

include hN in
/-- **Reduction is sound**: every entry is dominated by a kept entry with the same key. -/
theorem reduce_sound (code : K → ℕ) (L : List (K × V)) :
    ∀ e ∈ L, ∃ e' ∈ reduce N code L, e'.1 = e.1 ∧ ev e'.2 ≤ ev e.2 := by
  intro e he
  exact trInsAll_dom N hN code L .leaf e (by simpa [Tr.toList] using he)

end K
end Reduce

/-! ## Concatenation, tokens, junctions -/

section Cat
variable {V : Type} (N : Num V) (ev : V → ℚ) (hN : NumOK N ev)
  (tcX : ℕ → Fin 3 → List Ev → Fin 3 → V) (lo : ℕ) (htc : TcOK ev tcX lo)

include hN htc in
/-- **Concatenation is sound** (W1, W2, and the tower oracle in the closed/closed case). -/
theorem cat_sound {X : ℕ} (hX : X < 2) {s1 s2 : Summ} {u v w : List (Fin 3)} {L1 L2 : ℕ}
    (hu : u.length = ndc X lo) (hv : v.length = ndc X lo) (hw : w.length = ndc X lo)
    (h1 : SemS s1 u v L1) (h2 : SemS s2 v w L2) :
    ∃ L, SemS (cat N tcX X s1 s2).1 u w L ∧ ev (cat N tcX X s1 s2).2 + L ≤ L1 + L2 := by
  cases s1 with
  | op e1 =>
    cases s2 with
    | op e2 =>
      refine ⟨L1 + L2, ?_, ?_⟩
      · simp only [cat, SemS] at h1 h2 ⊢
        exact (h1.trans h2).sublist (evNorm_sublist _)
      · simp [cat, hN.zero]
    | cl pre a b post =>
      simp only [SemS] at h1 h2
      obtain ⟨M1, M2, rfl, ha, hb⟩ := h2
      refine ⟨L1 + M1 + M2, ?_, ?_⟩
      · simp only [cat, SemS]
        refine ⟨L1 + M1, M2, rfl, ?_, ?_⟩
        · rw [hu, ← hv]; exact (h1.trans ha).sublist (evNorm_sublist _)
        · rw [hu, ← hv]; exact hb
      · simp only [cat, hN.zero]; push_cast; linarith
  | cl pre a b post =>
    cases s2 with
    | op e2 =>
      simp only [SemS] at h1 h2
      obtain ⟨M1, M2, rfl, ha, hb⟩ := h1
      refine ⟨M1 + (M2 + L2), ?_, ?_⟩
      · simp only [cat, SemS]
        exact ⟨M1, M2 + L2, rfl, ha, (hb.trans h2).sublist (evNorm_sublist _)⟩
      · simp only [cat, hN.zero]; push_cast; linarith
    | cl pre' a' b' post' =>
      simp only [SemS] at h1 h2
      obtain ⟨M1, M2, rfl, ha, hb⟩ := h1
      obtain ⟨M3, M4, rfl, ha', hb'⟩ := h2
      refine ⟨M1 + M4, ?_, ?_⟩
      · simp only [cat, SemS]
        refine ⟨M1, M4, rfl, ha, ?_⟩
        rw [hu, ← hv]; exact hb'
      · simp only [cat]
        have hw' := (hb.trans ha')
        rw [hu, hv] at hw'
        have := htc X b (post ++ pre') a' (M2 + M3) hX hw'
        push_cast at this ⊢; linarith

/-- the kinds of the nodes used by the recursion: classes are `0` or `1` -/
def KindOK (U : Node) : Prop := ∀ X' j, U.kind = .g X' j → X' < 2

/-- **Tokens**: at a low part matching `U`, the token of `U` holds with an empty walk. -/
theorem tok_sound {w : ℕ} {U : Node} {u : List Peg} (hU : KindOK U) (hm : Match lo U u)
    (hw : U.dig.length = w) (X : ℕ) (hX : X < 2) :
    SemS (tok U X) (prX X (u.drop w)) (prX X (u.drop w)) 0 := by
  obtain ⟨-, -, hk⟩ := hm
  rw [hw] at hk
  rcases U with ⟨kind, dig⟩
  cases kind with
  | sep =>
    simp only [tok, SemS]
    simp only [KindW] at hk
    refine ⟨0, 0, rfl, ?_, ?_⟩
    · interval_cases X
      · rw [← hk.1]; exact EW.nil _
      · rw [← hk.2]; exact EW.nil _
    · interval_cases X
      · rw [← hk.1]; exact EW.nil _
      · rw [← hk.2]; exact EW.nil _
  | g X' j =>
    have hX' : X' < 2 := hU X' j rfl
    simp only [KindW, InG] at hk
    simp only [tok]
    split_ifs with h
    · subst h
      simp only [SemS]
      refine ⟨0, 0, rfl, ?_, ?_⟩
      · rw [← hk.1]; exact EW.nil _
      · rw [← hk.1]; exact EW.nil _
    · simp only [SemS]
      have h1 : 1 - X' = X := by omega
      rw [h1] at hk
      refine EW.ev ?_ (EW.nil _)
      simpa [Ev.Sat] using hk.2

include hN htc in
/-- **One junction is sound**: entries `a` (to the node) and `e` (from the node), with the tokens of the
node holding at the low part `u`, give an entry of `junc` bounding the sum. -/
theorem junc_sound (U : Node) (cur nxt : Tab V) (add : V) {a e : (Summ × Summ) × V}
    (ha : a ∈ cur) (he : e ∈ nxt) {x0 u0 y0 x1 u1 y1 : List (Fin 3)}
    (hx0 : x0.length = ndc 0 lo) (hu0 : u0.length = ndc 0 lo) (hy0 : y0.length = ndc 0 lo)
    (hx1 : x1.length = ndc 1 lo) (hu1 : u1.length = ndc 1 lo) (hy1 : y1.length = ndc 1 lo)
    {L0 L1 M0 M1 : ℕ}
    (h0 : SemS a.1.1 x0 u0 L0) (h1 : SemS a.1.2 x1 u1 L1)
    (k0 : SemS e.1.1 u0 y0 M0) (k1 : SemS e.1.2 u1 y1 M1)
    (t0 : SemS (tok U 0) u0 u0 0) (t1 : SemS (tok U 1) u1 u1 0) :
    ∃ f ∈ junc N tcX U cur nxt add, ∃ N0 N1, SemS f.1.1 x0 y0 N0 ∧ SemS f.1.2 x1 y1 N1 ∧
      ev f.2 + N0 + N1 ≤ ev a.2 + L0 + L1 + ev e.2 + M0 + M1 + ev add := by
  obtain ⟨K0, hK0, iK0⟩ := cat_sound N ev hN tcX lo htc (by norm_num) hx0 hu0 hu0 h0 t0
  obtain ⟨K1, hK1, iK1⟩ := cat_sound N ev hN tcX lo htc (by norm_num) hx1 hu1 hu1 h1 t1
  obtain ⟨F0, hF0, iF0⟩ := cat_sound N ev hN tcX lo htc (by norm_num) hx0 hu0 hy0 hK0 k0
  obtain ⟨F1, hF1, iF1⟩ := cat_sound N ev hN tcX lo htc (by norm_num) hx1 hu1 hy1 hK1 k1
  refine ⟨_, List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨e, he, rfl⟩⟩, F0, F1, hF0, hF1, ?_⟩
  simp only [hN.add]
  push_cast at iK0 iK1 iF0 iF1 ⊢
  linarith

end Cat

end Mehiri
