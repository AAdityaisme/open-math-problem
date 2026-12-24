/-
  Step soundness (Proposition E), part 3: soundness of the completion rule `finish` (extraction.md 4.3).
  The local functions of `finish` are restated as top-level definitions (`finish_eq` is `rfl`).
-/
import Mehiri2.PEIndex

namespace Mehiri

namespace PE

variable {V : Type}

section Defs
variable (I : Inst V)

def full (w zend : Node) (Xv : Option ℕ) (e : (Summ × Summ) × V) (X : ℕ) : Summ × V :=
  let f := cat I.toNum I.tcX X (tok w X) (if X = 0 then e.1.1 else e.1.2)
  if Xv = some X then f
  else
    let g := cat I.toNum I.tcX X f.1 (tok zend X)
    (g.1, I.toNum.add f.2 g.2)

def keyOf (fa : Summ) : KeyA := match fa with
  | .op es => .op es
  | .cl pre a _ _ => .cl pre a

def nbOf (Xa : ℕ) (Xv : Option ℕ) (fa fo : Summ) : NB := match Xv with
  | none => .none
  | some X => if X = Xa then
      (match fa with
        | .op _ => .same
        | .cl _ _ b post => .tw b (stripTail post))
    else
      (match fo with
        | .op _ => .none
        | .cl _ _ b post => .tw b (stripTail post))

def step1 (w zend : Node) (Xa : ℕ) (Xv : Option ℕ) (e : (Summ × Summ) × V) : (KeyA × NB) × V :=
  ((keyOf (if Xa = 0 then (full I w zend Xv e 0).1 else (full I w zend Xv e 1).1),
    nbOf Xa Xv (if Xa = 0 then (full I w zend Xv e 0).1 else (full I w zend Xv e 1).1)
      (if Xa = 0 then (full I w zend Xv e 1).1 else (full I w zend Xv e 0).1)),
    I.toNum.add e.2 (I.toNum.add (full I w zend Xv e 0).2 (full I w zend Xv e 1).2))

def firstOf (Xa : ℕ) (an : Anch V) (k : KeyA) : V := match k with
  | .op _ => I.toNum.zero
  | .cl pre a => I.lb Xa 0 an.sh (an.po ++ pre) (Shape.tw a)

def naOf (an : Anch V) (k : KeyA × NB) : Option (Shape × List Ev) := match k.2 with
  | .none => none
  | .same => some (an.sh, stripTail (an.po ++ (match k.1 with | .op es => es | .cl pre _ => pre)))
  | .tw b post => some (Shape.tw b, post)

def term (Xa : ℕ) (C0 : V) (kv : (KeyA × NB) × V) (an : Anch V) : V × Option (Shape × List Ev) :=
  (I.toNum.add (I.toNum.add C0 an.κ) (I.toNum.add kv.2 (firstOf I Xa an kv.1.1)), naOf an kv.1)

theorem finish_eq (E : Tab V) (w zend : Node) (anchors : List (Anch V)) (Xa : ℕ) (Xv : Option ℕ)
    (C0 : V) : finish I E w zend anchors Xa Xv C0 =
      (reduce I.toNum finCode (E.map (step1 I w zend Xa Xv))).flatMap
        (fun kv => anchors.map (term I Xa C0 kv)) := rfl

end Defs

theorem cat_cl {V : Type} (N : Num V) (tcX : ℕ → Fin 3 → List Ev → Fin 3 → V) (X : ℕ)
    (pre : List Ev) (a b : Fin 3) (post : List Ev) (s : Summ) :
    ∃ pre' a' b' post', (cat N tcX X (.cl pre a b post) s).1 = .cl pre' a' b' post' := by
  cases s <;> simp [cat]

section Sound
variable {I : Inst V} {ev : V → ℚ} {m : ℕ} (hI : InstOK I ev m)
include hI

theorem full_sound {w zend : Node} {Xv : Option ℕ} {e : (Summ × Summ) × V} {Y : ℕ} (hY : Y < 2)
    {u v : List (Fin 3)} (hu : u.length = ndc Y (loOf m)) (hv : v.length = ndc Y (loOf m))
    (tw : SemS (tok w Y) u u 0) (tz : SemS (tok zend Y) v v 0) {L : ℕ}
    (h : SemS (if Y = 0 then e.1.1 else e.1.2) u v L) :
    ∃ L', SemS (full I w zend Xv e Y).1 u v L' ∧ ev (full I w zend Xv e Y).2 + L' ≤ L := by
  have htc := tcOK_of hI
  obtain ⟨L1, h1, i1⟩ := cat_sound I.toNum ev hI.num I.tcX (loOf m) htc hY hu hu hv tw h
  unfold full
  dsimp only
  by_cases hXv : Xv = some Y
  · rw [if_pos hXv]; exact ⟨L1, h1, by push_cast at i1 ⊢; linarith⟩
  · rw [if_neg hXv]
    obtain ⟨L2, h2, i2⟩ := cat_sound I.toNum ev hI.num I.tcX (loOf m) htc hY hu hv hv h1 tz
    refine ⟨L2, h2, ?_⟩
    rw [hI.num.add]; push_cast at i1 i2 ⊢; linarith

omit hI in
theorem full_cl {w zend : Node} {Xv : Option ℕ} {e : (Summ × Summ) × V} {Y : ℕ} {j : Fin 3}
    (hw : tok w Y = .cl [] j j []) :
    ∃ pre a b post, (full I w zend Xv e Y).1 = .cl pre a b post := by
  unfold full
  dsimp only
  rw [hw]
  obtain ⟨p1, a1, b1, q1, e1⟩ := cat_cl I.toNum I.tcX Y [] j j [] (if Y = 0 then e.1.1 else e.1.2)
  by_cases hXv : Xv = some Y
  · rw [if_pos hXv]; exact ⟨_, _, _, _, e1⟩
  · rw [if_neg hXv]; dsimp only; rw [e1]; exact cat_cl I.toNum I.tcX Y _ _ _ _ _

/-- the anchor-level part of the completion rule -/
theorem term_sound {Xa X : ℕ} (hXa : Xa < 2) {fa fo : Summ} {an : Anch V}
    {ua va uo vo vt : List (Fin 3)} (hua : ua.length = ndc Xa (loOf m))
    (huo : X ≠ Xa → uo.length = ndc X (loOf m))
    (hva : X = Xa → vt = va) (hvo : X ≠ Xa → vt = vo) {La Lo LA : ℕ}
    (ha : SemS fa ua va La) (ho : SemS fo uo vo Lo) (hA : EW (an.sh.cfg (ndc Xa (loOf m))) an.po ua LA)
    (hcl : X ≠ Xa → ∃ pre a b post, fo = .cl pre a b post) :
    ∃ s po, naOf an (keyOf fa, nbOf Xa (some X) fa fo) = some (s, po) ∧
      ∃ L, EW (s.cfg (ndc X (loOf m))) po vt L ∧ ev (firstOf I Xa an (keyOf fa)) + L ≤ LA + La + Lo := by
  -- the class-`X ≠ Xa` case: the new anchor comes from `fo`
  have other : X ≠ Xa → ∀ (fv : V), (ev fv ≤ LA + La) →
      ∃ s po, naOf an (keyOf fa, nbOf Xa (some X) fa fo) = some (s, po) ∧
        ∃ L, EW (s.cfg (ndc X (loOf m))) po vt L ∧ ev fv + L ≤ LA + La + Lo := by
    intro hXX fv hfv
    obtain ⟨pre, a, b, post, rfl⟩ := hcl hXX
    obtain ⟨L1, L2, hL, -, h2⟩ := ho
    refine ⟨Shape.tw b, stripTail post, ?_, L2, ?_, ?_⟩
    · cases fa <;> simp [nbOf, naOf, hXX]
    · rw [tw_cfg, ← huo hXX, hvo hXX]; exact h2.sublist (stripTail_sublist _)
    · push_cast; rw [hL] at *; push_cast; linarith
  cases fa with
  | op es =>
    have hf : ev (firstOf I Xa an (keyOf (.op es))) = 0 := by simp [keyOf, firstOf, hI.num.zero]
    by_cases hXX : X = Xa
    · subst hXX
      refine ⟨an.sh, stripTail (an.po ++ es), by simp [nbOf, naOf, keyOf], LA + La, ?_, ?_⟩
      · rw [hva rfl]; exact (hA.trans ha).sublist (stripTail_sublist _)
      · rw [hf]; push_cast; linarith [(Nat.cast_nonneg Lo : (0 : ℚ) ≤ Lo)]
    · exact other hXX _ (by rw [hf]; positivity)
  | cl pre a b post =>
    obtain ⟨L1, L2, hL, h1, h2⟩ := ha
    have hf : ev (firstOf I Xa an (keyOf (.cl pre a b post))) ≤ LA + L1 := by
      simp only [keyOf, firstOf]
      have := lb_sound hI hXa (x := an.sh) (y := Shape.tw a) (es := an.po ++ pre) (L := LA + L1)
        (by rw [tw_cfg]; rw [hua] at h1; exact hA.trans h1)
      exact_mod_cast this
    by_cases hXX : X = Xa
    · subst hXX
      refine ⟨Shape.tw b, stripTail post, by simp [nbOf, naOf, keyOf], L2, ?_, ?_⟩
      · rw [tw_cfg, ← hua, hva rfl]; exact h2.sublist (stripTail_sublist _)
      · rw [hL]; push_cast; linarith [(Nat.cast_nonneg Lo : (0 : ℚ) ≤ Lo)]
    · exact other hXX _ (by rw [hL]; push_cast; linarith [(Nat.cast_nonneg L2 : (0 : ℚ) ≤ L2)])

/-- **Completion rule** (extraction.md 4.3): an anchor bound for the first leg (class `Xa`), an entry of
the E-table for the second leg, and the tokens of the junction node `w` and of the end node `zend`
give a term of `finish` bounding the total. -/
theorem finish_sound {E : Tab V} {w zend : Node} {anchors : List (Anch V)} {Xa X : ℕ} (C0 : V)
    (hXa : Xa < 2) (hX : X < 2) (hXX : X ≠ Xa → ∃ j, tok w X = .cl [] j j [])
    (u v : ℕ → List (Fin 3)) (hu : ∀ Y, Y < 2 → (u Y).length = ndc Y (loOf m))
    (hv : ∀ Y, Y < 2 → (v Y).length = ndc Y (loOf m))
    (tw : ∀ Y, Y < 2 → SemS (tok w Y) (u Y) (u Y) 0) (tz : ∀ Y, Y < 2 → SemS (tok zend Y) (v Y) (v Y) 0)
    {e : (Summ × Summ) × V} (he : e ∈ E) {L0 L1 : ℕ} (h0 : SemS e.1.1 (u 0) (v 0) L0)
    (h1 : SemS e.1.2 (u 1) (v 1) L1) {an : Anch V} (han : an ∈ anchors) {LA : ℕ}
    (hA : EW (an.sh.cfg (ndc Xa (loOf m))) an.po (u Xa) LA) :
    ∃ t ∈ finish I E w zend anchors Xa (some X) C0, ∃ s po, t.2 = some (s, po) ∧
      ∃ L, EW (s.cfg (ndc X (loOf m))) po (v X) L ∧
        ev t.1 + L ≤ ev C0 + (ev an.κ + LA) + (ev e.2 + L0 + L1) := by
  obtain ⟨M0, g0, i0⟩ := full_sound hI (w := w) (zend := zend) (Xv := some X) (e := e) (Y := 0)
    (by norm_num) (hu 0 (by norm_num)) (hv 0 (by norm_num)) (tw 0 (by norm_num)) (tz 0 (by norm_num))
    (by simpa using h0)
  obtain ⟨M1, g1, i1⟩ := full_sound hI (w := w) (zend := zend) (Xv := some X) (e := e) (Y := 1)
    (by norm_num) (hu 1 (by norm_num)) (hv 1 (by norm_num)) (tw 1 (by norm_num)) (tz 1 (by norm_num))
    (by simpa using h1)
  obtain ⟨kv, hkv, hk1, hk2⟩ := reduce_sound I.toNum hI.num finCode
    (E.map (step1 I w zend Xa (some X))) _ (List.mem_map_of_mem he)
  refine ⟨term I Xa C0 kv an, ?_, ?_⟩
  · rw [finish_eq]; exact List.mem_flatMap.mpr ⟨kv, hkv, List.mem_map.mpr ⟨an, han, rfl⟩⟩
  have hclX : X ≠ Xa → ∃ pre a b post, (full I w zend (some X) e X).1 = .cl pre a b post :=
    fun h => by obtain ⟨j, hj⟩ := hXX h; exact full_cl hj
  have hval : ev (term I Xa C0 kv an).1 =
      ev C0 + ev an.κ + ev kv.2 + ev (firstOf I Xa an kv.1.1) := by
    simp only [term, hI.num.add]; ring
  have hkv2 : ev kv.2 ≤ ev e.2 + ev (full I w zend (some X) e 0).2 + ev (full I w zend (some X) e 1).2 := by
    have := hk2; simp only [step1, hI.num.add] at this; linarith
  rcases (show Xa = 0 ∨ Xa = 1 by omega) with rfl | rfl
  · have hk : kv.1 = (keyOf (full I w zend (some X) e 0).1,
        nbOf 0 (some X) (full I w zend (some X) e 0).1 (full I w zend (some X) e 1).1) := by
      rw [hk1]; rfl
    obtain ⟨s, po, hna, L, hL, hfL⟩ := term_sound hI (Xa := 0) (X := X) (by norm_num)
      (vt := v X) (hu 0 (by norm_num))
      (fun h => by obtain rfl : X = 1 := by omega
                   exact hu 1 (by norm_num))
      (fun h => by rw [h]) (fun h => by obtain rfl : X = 1 := by omega
                                        rfl) g0 g1 hA
      (fun h => by obtain rfl : X = 1 := by omega
                   exact hclX h)
    refine ⟨s, po, by simp only [term]; rw [hk]; exact hna, L, hL, ?_⟩
    rw [hval, hk]; push_cast at i0 i1 hfL ⊢; linarith
  · have hk : kv.1 = (keyOf (full I w zend (some X) e 1).1,
        nbOf 1 (some X) (full I w zend (some X) e 1).1 (full I w zend (some X) e 0).1) := by
      rw [hk1]; rfl
    obtain ⟨s, po, hna, L, hL, hfL⟩ := term_sound hI (Xa := 1) (X := X) (by norm_num)
      (vt := v X) (hu 1 (by norm_num))
      (fun h => by obtain rfl : X = 0 := by omega
                   exact hu 0 (by norm_num))
      (fun h => by rw [h]) (fun h => by obtain rfl : X = 0 := by omega
                                        rfl) g1 g0 hA
      (fun h => by obtain rfl : X = 0 := by omega
                   exact hclX h)
    refine ⟨s, po, by simp only [term]; rw [hk]; exact hna, L, hL, ?_⟩
    rw [hval, hk]; push_cast at i0 i1 hfL ⊢; linarith

end Sound

end PE

end Mehiri
