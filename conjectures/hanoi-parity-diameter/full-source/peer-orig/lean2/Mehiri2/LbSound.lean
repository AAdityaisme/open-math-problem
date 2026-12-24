/-
  Soundness of the three-peg lower-bound function `lbW` (Lemma E1 of extraction.md with a checked
  potential) and of the tower tables `twTabRec`.
-/
import Mehiri2.EWLemmas

namespace Mehiri

/-! ## Small list / shape facts -/

theorem mem_allD (d : Fin 3) : d ∈ allD := by fin_cases d <;> simp [allD]

theorem mem_allSrc (s : Src) : s ∈ allSrc := by
  rcases s with _ | l
  · simp [allSrc]
  · fin_cases l <;> simp [allSrc]

theorem getD_allSrc_map {α : Type} (g : Src → α) (z : α) (s : Src) :
    (allSrc.map g).getD (srcIdx s) z = g s := by
  rcases s with _ | l
  · rfl
  · fin_cases l <;> rfl

theorem getD_allD_map {α : Type} (g : Fin 3 → α) (z : α) (l : Fin 3) :
    (allD.map g).getD l.val z = g l := by
  fin_cases l <;> rfl

theorem getD_range_map {α : Type} (g : ℕ → α) (z : α) {n i : ℕ} (h : i < n) :
    ((List.range n).map g).getD i z = g i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem tw_cfg (l : Fin 3) (h : ℕ) : (Shape.tw l).cfg h = rep h l := by
  simp [Shape.tw, Shape.cfg]

theorem cfg_length {s : Shape} {h : ℕ} (hs : s.top.length ≤ h) : (s.cfg h).length = h := by
  simp [Shape.cfg]; omega

theorem padShape_top_length {s : Shape} {e : ℕ} (hs : s.top.length ≤ e) :
    (padShape s e).top.length = e := by
  simp [padShape]; omega

theorem cfg_pad (s : Shape) (e h' : ℕ) (he : 1 ≤ e) (hs : s.top.length ≤ e) (hh : e ≤ h' + 1) :
    s.cfg (h' + 1) =
      (padShape s e).top.headD 0 :: (⟨(padShape s e).top.tail, s.base⟩ : Shape).cfg h' := by
  obtain ⟨t, b⟩ := s
  simp only [Shape.cfg, padShape] at *
  have hT : (t ++ List.replicate (e - t.length) b).length = e := by simp; omega
  generalize hT' : t ++ List.replicate (e - t.length) b = T at hT
  obtain _ | ⟨c, T'⟩ := T
  · simp at hT; omega
  · simp only [List.headD_cons, List.tail_cons, List.length_cons] at *
    rw [← List.cons_append, ← hT', List.append_assoc, ← List.replicate_add]
    congr 2; omega

theorem blocks_false {d : Fin 3} {l : List Ev} (h : ∀ e ∈ l, e.p ≠ d) : blocks d l = false := by
  simp only [blocks, List.any_eq_false, decide_eq_true_eq]
  exact h

theorem evRange_eq (es : List Ev) (i j : ℕ) : evRange es i (i + j) = (es.drop i).take j := by
  simp [evRange]

theorem srcShape_len {xs : Shape} {h : ℕ} (hx : xs.top.length ≤ h) (s : Src) :
    (srcShape xs s).top.length ≤ h := by
  rcases s with _ | l
  · exact hx
  · simp [srcShape, Shape.tw]

theorem twGet_mkTw {V : Type} (N : Num V) (R : ℕ) (f : Fin 3 → Fin 3 → ℕ → V) (a b : Fin 3)
    (r : ℕ) : twGet N (mkTw N R f) a b r = f a b r ∨ twGet N (mkTw N R f) a b r = N.zero := by
  unfold twGet mkTw
  rw [getD_allD_map, getD_allD_map]
  by_cases hr : r < R + 1
  · rw [getD_range_map _ _ hr]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · right
    rw [List.getD_eq_default]
    simp; omega

/-! ## The potential conditions -/

section Pot
variable {V : Type} (N : Num V)

theorem potOK_spec {r : ℕ} {q : Fin 3} {es : List Ev} {fin : Src → ℕ → V}
    {mv : Src → ℕ → ℕ → Fin 3 → V} {rows : List (Row V)} (h : potOK N r q es fin mv rows = true)
    (i : ℕ) (hi : i ≤ r) (d : Fin 3) (s : Src) :
    ((d = q ∧ blocks d (es.drop i) = false) →
      ∃ φ, rowGet (rows.getD i []) d s = some φ ∧ N.le φ (fin s i) = true) ∧
    (∀ d', d' ≠ d → ∀ j, j ≤ r - i → blocks d (evRange es i (i + j)) = false → ∀ φ',
      rowGet (rows.getD (i + j) []) d' (some (third d d')) = some φ' →
      ∃ φ, rowGet (rows.getD i []) d s = some φ ∧
        N.le φ (N.add (mv s i (i + j) (third d d')) φ') = true) := by
  unfold potOK at h
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 d (mem_allD d)
  rw [List.all_eq_true] at h2
  have h3 := h2 s (mem_allSrc s)
  simp only [Bool.and_eq_true] at h3
  obtain ⟨hA, hB⟩ := h3
  constructor
  · intro hc
    rw [Bool.or_eq_true] at hA
    rcases hA with hA | hA
    · obtain ⟨rfl, hb⟩ := hc
      simp [hb] at hA
    · revert hA
      cases rowGet (rows.getD i []) d s with
      | none => simp
      | some φ => intro hA; exact ⟨φ, rfl, hA⟩
  · intro d' hd' j hj hb φ' hφ'
    rw [List.all_eq_true] at hB
    have h4 := hB d' (by simp [List.mem_filter, hd', mem_allD])
    rw [List.all_eq_true] at h4
    have h5 := h4 j (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hb⟩)
    rw [hφ'] at h5
    revert h5
    cases rowGet (rows.getD i []) d s with
    | none => simp
    | some φ => intro h5; exact ⟨φ, rfl, h5⟩

end Pot

/-! ## Soundness -/

section Sound
variable {V : Type} (N : Num V) (ev : V → ℚ) (hN : NumOK N ev)
include hN

theorem ev_zero_le (L : ℕ) : ev N.zero ≤ L := by
  rw [hN.zero]; exact Nat.cast_nonneg L

/-- The potential lemma: if the potential conditions hold, the value at a node bounds every walk
from that node to the target. -/
theorem pot_sound (r : ℕ) (q : Fin 3) (es : List Ev) (fin : Src → ℕ → V)
    (mv : Src → ℕ → ℕ → Fin 3 → V) (rows : List (Row V))
    (hpot : potOK N r q es fin mv rows = true)
    (hr : es.length = r) (hδ : ∀ e ∈ es, e.δ = 0) (h' : ℕ) (xs ys : Shape)
    (hlen : ∀ s, ((srcShape xs s).cfg h').length = h')
    (hfin : ∀ s i L, i ≤ r → EW ((srcShape xs s).cfg h') (es.drop i) (ys.cfg h') L →
      ev (fin s i) ≤ L)
    (hmv : ∀ s i j l L, i + j ≤ r → EW ((srcShape xs s).cfg h') ((es.drop i).take j) (rep h' l) L →
      ev (mv s i (i + j) l) ≤ L + 1) :
    ∀ L i d s, i ≤ r → EW (d :: (srcShape xs s).cfg h') (es.drop i) (q :: ys.cfg h') L →
      ∃ φ, rowGet (rows.getD i []) d s = some φ ∧ ev φ ≤ L := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ihL =>
  intro i d s hi hw
  have hδ' : ∀ e ∈ es.drop i, e.δ = 0 := fun e he => hδ e (List.mem_of_mem_drop he)
  obtain ⟨hA, hB⟩ := potOK_spec N hpot i hi d s
  rcases hw.decomp d _ q _ rfl rfl hδ' with
    ⟨hdq, hno, hw'⟩ | ⟨j, d', L1, L2, hj, hd', hno, h1, h2, hL⟩
  · obtain ⟨φ, hφ, hle⟩ := hA ⟨hdq, blocks_false hno⟩
    exact ⟨φ, hφ, (hN.le _ _ hle).trans (hfin s i L hi hw')⟩
  · rw [hlen] at h1 h2
    rw [List.drop_drop] at h2
    have hj' : j ≤ r - i := by rw [List.length_drop] at hj; omega
    have h2' : EW (d' :: (srcShape xs (some (third d d'))).cfg h') (es.drop (i + j))
        (q :: ys.cfg h') L2 := by
      rwa [srcShape, tw_cfg]
    obtain ⟨φ', hφ', hle'⟩ := ihL L2 (by omega) (i + j) d' _ (by omega) h2'
    obtain ⟨φ, hφ, hle⟩ := hB d' hd' j hj' (by rw [evRange_eq]; exact blocks_false hno) φ' hφ'
    refine ⟨φ, hφ, ?_⟩
    have e1 := hN.le _ _ hle
    rw [hN.add] at e1
    have e2 := hmv s i j _ L1 (by omega) h1
    rw [hL]; push_cast; linarith

theorem lbW_sound (orc : Orc V) (H : ℕ) (horc : OrcOK ev orc H) :
    ∀ f dp x es y L, dp ≤ H → x.top.length ≤ H - dp → y.top.length ≤ H - dp →
      EW (x.cfg (H - dp)) es (y.cfg (H - dp)) L → ev (lbW N orc f dp x es y) ≤ L := by
  intro f
  induction f with
  | zero =>
    intro dp x es y L hdp hx hy hw
    by_cases hxy : ∃ a b, x = ⟨[], a⟩ ∧ y = ⟨[], b⟩
    · obtain ⟨a, b, rfl, rfl⟩ := hxy
      rw [lbW.eq_1]
      exact horc dp a es b L hdp (by simpa [Shape.cfg] using hw)
    · rw [lbW.eq_2 N orc dp x es y (fun a b h1 h2 => hxy ⟨a, b, h1, h2⟩)]
      exact ev_zero_le N ev hN L
  | succ f ih =>
    intro dp x es0 y L hdp hx hy hw
    by_cases hxy : ∃ a b, x = ⟨[], a⟩ ∧ y = ⟨[], b⟩
    · obtain ⟨a, b, rfl, rfl⟩ := hxy
      rw [lbW.eq_1]
      exact horc dp a es0 b L hdp (by simpa [Shape.cfg] using hw)
    rw [lbW.eq_3 N orc dp x es0 y f (fun a b h1 h2 => hxy ⟨a, b, h1, h2⟩)]
    have he1 : 1 ≤ max x.top.length y.top.length := by
      rcases x with ⟨_ | _, a⟩ <;> rcases y with ⟨_ | _, b⟩ <;> simp_all
    set e := max x.top.length y.top.length with he
    set es := trimEv x y es0 with hes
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
    have hw1 : EW (p :: xs.cfg (H - (dp + 1))) es (q :: ys.cfg (H - (dp + 1))) L := by
      have := EW.sublist (trimEv_sublist x y es0) hw
      rw [hH, cfg_pad x e _ he1 hxe heH, cfg_pad y e _ he1 hye heH] at this
      exact this
    split
    · rename_i hpot
      split
      · rename_i φ hφ
        obtain ⟨φ0, hφ0, hle⟩ := pot_sound N ev hN _ _ _ _ _ _ hpot rfl
          (fun e he => trimEv_delta he) (H - (dp + 1)) xs ys
          (fun s => cfg_length (srcShape_len hxs_len s))
          (by
            intro s i L' hi hw'
            beta_reduce
            rw [getD_allSrc_map, getD_range_map _ _ (by omega)]
            exact ih (dp + 1) _ _ _ L' (by omega) (srcShape_len hxs_len s) hys_len hw')
          (by
            intro s i j l L' hij hw'
            beta_reduce
            rw [getD_allSrc_map, getD_range_map _ _ (by omega), getD_range_map _ _ (by omega),
              getD_allD_map, hN.add, hN.nat, evRange_eq]
            have := ih (dp + 1) (srcShape xs s) ((es.drop i).take j) (Shape.tw l) L' (by omega) (srcShape_len hxs_len s)
              (by simp [Shape.tw]) (by rwa [tw_cfg])
            push_cast; linarith)
          L 0 p none (Nat.zero_le _) hw1
        rw [hφ0] at hφ
        cases hφ
        exact hle
      · exact ev_zero_le N ev hN L
    · exact ev_zero_le N ev hN L

/-! ## Tower tables -/

theorem twLook_sound (tab : TwTab V) (h : ℕ) (ht : TwOK ev N tab h) :
    ∀ a es b L, EW (rep h a) es (rep h b) L → ev (twLook N tab a es b) ≤ L := by
  intro a es b L hw
  have hw' := EW.sublist (trimEv_sublist (Shape.tw a) (Shape.tw b) es) hw
  rw [trimEv_tower] at hw'
  unfold twLook
  exact ht a b _ L hw'

theorem mkTw_sound (R h : ℕ) (f : Fin 3 → Fin 3 → ℕ → V)
    (hf : ∀ a b r L, EW (rep h a) (altList a r) (rep h b) L → ev (f a b r) ≤ L) :
    TwOK ev N (mkTw N R f) h := by
  intro a b r L hw
  rcases twGet_mkTw N R f a b r with e | e <;> rw [e]
  · exact hf a b r L hw
  · exact ev_zero_le N ev hN L

theorem twTabRec_sound (R : ℕ) : ∀ h, TwOK ev N (twTabRec N R h) h
  | 0 => mkTw_sound N ev hN R 0 _ (fun _ _ _ L _ => ev_zero_le N ev hN L)
  | h + 1 => by
    have ht := twTabRec_sound R h
    rw [twTabRec, twNext]
    apply mkTw_sound N ev hN
    intro a b r L hw
    apply lbW_sound N ev hN _ (h + 1) ?_ 1 0 ⟨[a], a⟩ (altList a r) ⟨[b], b⟩ L (Nat.zero_le _)
      (by simp) (by simp)
    · simpa [Shape.cfg, List.replicate_succ] using hw
    · intro d a' es b' L' _ hw'
      by_cases hd1 : d = 1
      · subst hd1
        dsimp only
        rw [if_pos rfl]
        exact twLook_sound N ev hN _ h ht a' es b' L' (by simpa using hw')
      · dsimp only
        rw [if_neg hd1]
        exact ev_zero_le N ev hN L'

end Sound

end Mehiri
