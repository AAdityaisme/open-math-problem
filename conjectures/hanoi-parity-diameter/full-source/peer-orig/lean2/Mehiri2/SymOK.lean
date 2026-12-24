/-
  The symbolic instance and the closed-form tables:
  * `instS_ok`: soundness of `instS (m % 2)` at every level `m ≥ 14` (valuation `evF (m / 2)`);
  * `tblOK_shift`: rewriting a table in `k + 1` (`shiftTbl`) preserves its claims;
  * `tblOK_junction`: the claims of the integer table of level 13 give those of the closed-form table of
    residue 1 at `k = 6` (kernel-checked inclusion);
  * `beta_closed`, `obj_closed`: the closed forms of `β`, `obj` evaluate to `b m`, `c m` / `d m` for `m ≥ 13`.
-/
import Mehiri2.SymInst
import Mehiri2.Sem4
import Mehiri2.DataInt
import Mehiri.AnchorArith

namespace Mehiri

/-! ## The symbolic instance -/

/-- Lemma E4: the heights `n_X(lo)` as offsets from `k = ⌊m/2⌋` -/
theorem ndc_sym {m X : ℕ} (hm : 4 ≤ m) (hX : X < 2) :
    (ndc X (loOf m) : ℤ) = ((m / 2 : ℕ) : ℤ) + nOff (m % 2) X := by
  unfold ndc loOf nOff
  rw [cnt_mod X hX]
  split_ifs <;> omega

theorem evF_zero (k : ℕ) : evF k ((0, 0, 0) : Form) = 0 := by simp [evF]

theorem evF_one (k : ℕ) : evF k ((0, 0, 5376) : Form) = 1 := by simp [evF]

theorem evF_pow (k : ℕ) : evF k ((5376, 0, 0) : Form) = 2 ^ k := by
  unfold evF; push_cast; ring

theorem evF_half (k : ℕ) : evF (k + 1) ((2688, 0, 0) : Form) = 2 ^ k := by
  unfold evF; push_cast; rw [pow_succ]; ring

theorem instS_ok (m : ℕ) (hm : 14 ≤ m) : InstOK (instS (m % 2)) (evF (m / 2)) m where
  num := NF_ok KS (m / 2) (by unfold KS; omega)
  tc X off a es b L hX h0 hw := by
    have hn := ndc_sym (m := m) (by omega) hX
    have hs : (ndc X (loOf m) : ℤ) + off = ((m / 2 : ℕ) : ℤ) + (nOff (m % 2) X + off) := by
      rw [hn]; ring
    rw [hs] at hw
    simp only [instS]
    split_ifs with hg
    · have ht := twForm_ok KS (m / 2) (nOff (m % 2) X + off) (by unfold KS; omega)
        (by unfold KS at hg; omega) hg.2
      exact twLook_sound (NF KS) (evF (m / 2)) (NF_ok KS (m / 2) (by unfold KS; omega)) _ _ ht
        a es b L hw
    · rw [evF_zero]; exact Nat.cast_nonneg L
  td X off hX h0 := by
    have hn := ndc_sym (m := m) (by omega) hX
    have hs : (ndc X (loOf m) : ℤ) + off = ((m / 2 : ℕ) : ℤ) + (nOff (m % 2) X + off) := by
      rw [hn]; ring
    rw [hs] at h0 ⊢
    simp only [instS]
    split_ifs with h8
    · rw [evF_fsub, evF_pow2F _ _ h8 h0, evF_one]
    · rw [evF_pow]
      have ht : (((m / 2 : ℕ) : ℤ) + (nOff (m % 2) X + off)).toNat ≤ m / 2 := by omega
      have := pow_le_pow_right₀ (show (1 : ℚ) ≤ 2 by norm_num) ht
      linarith
  twoMu := by
    simp only [instS]
    unfold ndc
    rw [cnt_mod (m % 2) (Nat.mod_lt _ (by norm_num)) (m - 1)]
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have e1 : 2 * j % 2 = 0 := by omega
      have e2 : (2 * j - 1 + 0) / 2 = j - 1 := by omega
      have e3 : 2 * j / 2 = j := by omega
      rw [e1, e2, e3, if_pos rfl]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [Nat.add_sub_cancel, evF_half]
    · have e1 : (2 * j + 1) % 2 = 1 := by omega
      have e2 : (2 * j + 1 - 1 + 1) / 2 = j := by omega
      have e3 : (2 * j + 1) / 2 = j := by omega
      rw [e1, e2, e3, if_neg (by norm_num), evF_pow]
  hmin X off hX := by
    simp only [instS]
    rw [ndc_sym (m := m) (by omega) hX]
    unfold KS
    omega

/-! ## Shifting a table to `k + 1` -/

theorem evF_shiftF {f : Form} (k : ℕ) (h : f.1 % 2 = 0) : evF (k + 1) (shiftF f) = evF k f := by
  obtain ⟨a, b, c⟩ := f
  simp only at h
  obtain ⟨j, rfl⟩ : ∃ j, a = 2 * j := ⟨a / 2, by omega⟩
  simp only [evF, shiftF]
  rw [show 2 * j / 2 = j by omega]
  push_cast
  rw [pow_succ]
  ring

def evenProf (P : Prof Form) : Bool := P.all (fun e => e.2.all (fun a => decide (a.κ.1 % 2 = 0)))

def evenTblB (T : Tbl Form) : Bool :=
  evenProf T.F && evenProf T.SI && evenProf T.SII && decide (T.β.1 % 2 = 0) && decide (T.obj.1 % 2 = 0)

/-- all first components (coefficients of `2^k`) of the table are even -/
def EvenTbl (T : Tbl Form) : Prop := evenTblB T = true

instance : DecidablePred EvenTbl := fun T => inferInstanceAs (Decidable (evenTblB T = true))

theorem evenSym0 : EvenTbl (tblSym 0) := by decide +kernel
theorem evenSym1 : EvenTbl (tblSym 1) := by decide +kernel
theorem evenSym2 : EvenTbl (tblSym 2) := by decide +kernel
theorem evenSym3 : EvenTbl (tblSym 3) := by decide +kernel
theorem evenSym4 : EvenTbl (tblSym 4) := by decide +kernel
theorem evenSym5 : EvenTbl (tblSym 5) := by decide +kernel

theorem evenSym (r : ℕ) : EvenTbl (tblSym r) := by
  rcases r with _ | _ | _ | _ | _ | r
  · exact evenSym0
  · exact evenSym1
  · exact evenSym2
  · exact evenSym3
  · exact evenSym4
  · exact evenSym5

theorem EvenTbl.β {T : Tbl Form} (h : EvenTbl T) : T.β.1 % 2 = 0 := by
  simp only [EvenTbl, evenTblB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem EvenTbl.obj {T : Tbl Form} (h : EvenTbl T) : T.obj.1 % 2 = 0 := by
  simp only [EvenTbl, evenTblB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem mem_get {V : Type} {P : Prof V} {c : List (Fin 3)} {an : Anch V} (h : an ∈ P.get c) :
    ∃ e ∈ P, e.1 = c ∧ an ∈ e.2 := by
  unfold Prof.get at h
  split at h
  · rename_i e he
    exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he, h⟩
  · simp at h

theorem get_shiftProf (P : Prof Form) (c : List (Fin 3)) :
    (shiftProf P).get c = (P.get c).map shiftAnch := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    unfold shiftProf at *
    simp only [Prof.get, List.map_cons, List.find?_cons] at *
    by_cases h : e.1 = c
    · simp [h]
    · simp only [h, decide_false]
      exact ih

theorem evenProf_spec {P : Prof Form} (hE : evenProf P = true) {e : List (Fin 3) × List (Anch Form)}
    (he : e ∈ P) {an : Anch Form} (ha : an ∈ e.2) : an.κ.1 % 2 = 0 := by
  simp only [evenProf, List.all_eq_true, decide_eq_true_eq] at hE
  exact hE e he an ha

theorem psi_shift {k h : ℕ} {P : Prof Form} (hE : evenProf P = true) {cond zl : List (Fin 3)} {D : ℕ}
    (hP : PsiOK (evF k) P h cond zl D) : PsiOK (evF (k + 1)) (shiftProf P) h cond zl D := by
  obtain ⟨an, han, L, hw, hle⟩ := hP
  refine ⟨shiftAnch an, by rw [get_shiftProf]; exact List.mem_map_of_mem han, L, hw, ?_⟩
  obtain ⟨e, he, -, hae⟩ := mem_get han
  show evF (k + 1) (shiftF an.κ) + L ≤ D
  rw [evF_shiftF k (evenProf_spec hE he hae)]
  exact hle

theorem tblOK_shift {T : Tbl Form} {k m : ℕ} (hE : EvenTbl T) (hT : TblOK (evF k) m T) :
    TblOK (evF (k + 1)) m (shiftTbl T) := by
  have hβ := hE.β
  have ho := hE.obj
  simp only [EvenTbl, evenTblB, Bool.and_eq_true] at hE
  obtain ⟨⟨⟨⟨hF, hSI⟩, hSII⟩, -⟩, -⟩ := hE
  refine ⟨fun z D h1 h2 h3 h4 => psi_shift hF (hT.F z D h1 h2 h3 h4),
    fun z D h1 h2 h3 h4 => psi_shift hSI (hT.SI z D h1 h2 h3 h4),
    fun z D h1 h2 h3 h4 => psi_shift hSII (hT.SII z D h1 h2 h3 h4), fun D hD => ?_, fun D hD => ?_⟩
  · show evF (k + 1) (shiftF T.β) ≤ D
    rw [evF_shiftF k hβ]; exact hT.β D hD
  · show evF (k + 1) (shiftF T.obj) ≤ D
    rw [evF_shiftF k ho]; exact hT.obj D hD

/-! ## Junction: integer table of level 13 ⊆ closed-form table of residue 1 at `k = 6` -/

/-- the numerator of `evF` -/
def evZ (k : ℕ) (f : Form) : ℤ := f.1 * 2 ^ k + f.2.1 * k + f.2.2

theorem evF_eq_of_evZ {k : ℕ} {f : Form} {n : ℕ} (h : evZ k f = 5376 * n) : evF k f = n := by
  unfold evF
  unfold evZ at h
  have h' : ((f.1 * 2 ^ k + f.2.1 * k + f.2.2 : ℤ) : ℚ) = ((5376 * n : ℤ) : ℚ) := by rw [h]
  push_cast at h'
  rw [div_eq_iff (by norm_num)]
  linarith

/-- the anchor `b` (a form) has the configuration, events and value (at `k`) of the integer anchor `a` -/
def anchMatch (k h : ℕ) (a : Anch ℕ) (b : Anch Form) : Bool :=
  decide (b.sh.cfg h = a.sh.cfg h) && decide (b.po = a.po) && decide (evZ k b.κ = 5376 * (a.κ : ℤ))

def profIncl (k h : ℕ) (P : Prof ℕ) (Q : Prof Form) : Bool :=
  P.all (fun e => e.2.all (fun a => (Q.get e.1).any (fun b => anchMatch k h a b)))

def juncChk (k hF hS : ℕ) (T : Tbl ℕ) (S : Tbl Form) : Bool :=
  profIncl k hF T.F S.F && profIncl k hF T.SI S.SI && profIncl k hS T.SII S.SII &&
  decide (evZ k S.β = 5376 * (T.β : ℤ)) && decide (evZ k S.obj = 5376 * (T.obj : ℤ))

theorem juncChk13 :
    juncChk 6 (ndc (13 % 2) (loOf 13)) (ndc (1 - 13 % 2) (13 - 3)) tblInt13 (tblSym 1) = true := by
  decide +kernel

theorem psi_incl {k h : ℕ} {P : Prof ℕ} {Q : Prof Form} (hI : profIncl k h P Q = true)
    {cond zl : List (Fin 3)} {D : ℕ} (hP : PsiOK (fun v : ℕ => (v : ℚ)) P h cond zl D) :
    PsiOK (evF k) Q h cond zl D := by
  obtain ⟨an, han, L, hw, hle⟩ := hP
  obtain ⟨e, he, hc, hae⟩ := mem_get han
  simp only [profIncl, List.all_eq_true, List.any_eq_true] at hI
  obtain ⟨b, hb, hm⟩ := hI e he an hae
  simp only [anchMatch, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨h1, h2⟩, h3⟩ := hm
  subst hc
  refine ⟨b, hb, L, by rw [h1, h2]; exact hw, ?_⟩
  rw [evF_eq_of_evZ h3]
  exact hle

theorem tblOK_junction (h : TblOK (fun v : ℕ => (v : ℚ)) 13 tblInt13) : TblOK (evF 6) 13 (tblSym 1) := by
  have hc := juncChk13
  simp only [juncChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hF, hSI⟩, hSII⟩, hβ⟩, ho⟩ := hc
  refine ⟨fun z D h1 h2 h3 h4 => psi_incl hF (h.F z D h1 h2 h3 h4),
    fun z D h1 h2 h3 h4 => psi_incl hSI (h.SI z D h1 h2 h3 h4),
    fun z D h1 h2 h3 h4 => psi_incl hSII (h.SII z D h1 h2 h3 h4), fun D hD => ?_, fun D hD => ?_⟩
  · rw [evF_eq_of_evZ hβ]; exact h.β D hD
  · rw [evF_eq_of_evZ ho]; exact h.obj D hD

/-! ## Closed forms of `β` and `obj` -/

theorem evF_fadd (k : ℕ) (f g : Form) : evF k (fadd f g) = evF k f + evF k g := by
  simp only [evF, fadd]; push_cast; ring

/-- the recursions `β_m = obj_{m-1} + 2^⌊(m-1)/2⌋`, `obj_m = β_{m-2} + (5 or 3)·2^(k-1) - 1` between the
closed forms, as exact identities of forms in `k = ⌊m/2⌋` -/
def recChk : Bool := (List.range 6).all (fun r =>
  if r % 2 = 0 then
    decide ((tblSym r).β = fadd (shiftF (tblSym ((r + 5) % 6)).obj) (2688, 0, 0)) &&
    decide ((tblSym r).obj = fadd (shiftF (tblSym ((r + 4) % 6)).β) (8064, 0, -5376))
  else
    decide ((tblSym r).β = fadd (tblSym ((r + 5) % 6)).obj (5376, 0, 0)) &&
    decide ((tblSym r).obj = fadd (shiftF (tblSym ((r + 4) % 6)).β) (13440, 0, -5376)))

theorem recChk_true : recChk = true := by decide +kernel

theorem rec_even {r : ℕ} (hr : r < 6) (h : r % 2 = 0) :
    (tblSym r).β = fadd (shiftF (tblSym ((r + 5) % 6)).obj) (2688, 0, 0) ∧
    (tblSym r).obj = fadd (shiftF (tblSym ((r + 4) % 6)).β) (8064, 0, -5376) := by
  have := recChk_true
  simp only [recChk, List.all_eq_true, List.mem_range] at this
  have h2 := this r hr
  simpa [h] using h2

theorem rec_odd {r : ℕ} (hr : r < 6) (h : r % 2 = 1) :
    (tblSym r).β = fadd (tblSym ((r + 5) % 6)).obj (5376, 0, 0) ∧
    (tblSym r).obj = fadd (shiftF (tblSym ((r + 4) % 6)).β) (13440, 0, -5376) := by
  have := recChk_true
  simp only [recChk, List.all_eq_true, List.mem_range] at this
  have h2 := this r hr
  simpa [h] using h2

theorem evF_c3 (k : ℕ) : evF (k + 1) ((13440, 0, -5376) : Form) = 5 * 2 ^ k - 1 := by
  unfold evF; push_cast; rw [pow_succ]; ring

theorem evF_c4 (k : ℕ) : evF (k + 1) ((8064, 0, -5376) : Form) = 3 * 2 ^ k - 1 := by
  unfold evF; push_cast; rw [pow_succ]; ring

theorem closed_aux : ∀ m, 13 ≤ m → evF (m / 2) (tblSym (m % 6)).β = b m ∧
    evF (m / 2) (tblSym (m % 6)).obj = (if m % 2 = 1 then c m else d m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  by_cases h14 : m ≤ 14
  · interval_cases m
    · exact ⟨evF_eq_of_evZ (by decide +kernel), evF_eq_of_evZ (by decide +kernel)⟩
    · exact ⟨evF_eq_of_evZ (by decide +kernel), evF_eq_of_evZ (by decide +kernel)⟩
  · have ih1 := ih (m - 1) (by omega) (by omega)
    have ih2 := ih (m - 2) (by omega) (by omega)
    rcases Nat.even_or_odd' m with ⟨j, hj | hj⟩
    · -- m = 2j + 2
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      subst hj
      obtain ⟨hβ, ho⟩ := rec_even (r := (2 * (i + 1)) % 6) (by omega) (by omega)
      rw [show ((2 * (i + 1)) % 6 + 5) % 6 = (2 * i + 1) % 6 by omega] at hβ
      rw [show ((2 * (i + 1)) % 6 + 4) % 6 = (2 * i) % 6 by omega] at ho
      rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega] at ih1
      rw [show 2 * (i + 1) - 2 = 2 * i by omega] at ih2
      rw [show (2 * i + 1) / 2 = i by omega, if_pos (by omega)] at ih1
      rw [show (2 * i) / 2 = i by omega] at ih2
      rw [show 2 * (i + 1) / 2 = i + 1 by omega, if_neg (by omega), hβ, ho, evF_fadd, evF_fadd,
        evF_shiftF _ (evenSym _).obj, evF_shiftF _ (evenSym _).β, ih1.2, ih2.1, evF_half, evF_c4]
      have e1 := b_even_eq i
      have e2 := h3_add_one i
      have e3 := d_even_rec i
      have n1 : b (2 * (i + 1)) = c (2 * i + 1) + 2 ^ i := by
        rw [show 2 * (i + 1) = 2 * i + 2 by ring]; omega
      have n2 : d (2 * (i + 1)) + 1 = b (2 * i) + 3 * 2 ^ i := by
        rw [show 2 * (i + 1) = 2 * i + 2 by ring]; omega
      constructor
      · rw [n1]; push_cast; ring
      · have q : ((d (2 * (i + 1)) : ℕ) : ℚ) + 1 = (b (2 * i) : ℚ) + 3 * 2 ^ i := by exact_mod_cast n2
        linarith
    · -- m = 2j + 1
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      subst hj
      obtain ⟨hβ, ho⟩ := rec_odd (r := (2 * (i + 1) + 1) % 6) (by omega) (by omega)
      rw [show ((2 * (i + 1) + 1) % 6 + 5) % 6 = (2 * i + 2) % 6 by omega] at hβ
      rw [show ((2 * (i + 1) + 1) % 6 + 4) % 6 = (2 * i + 1) % 6 by omega] at ho
      rw [show 2 * (i + 1) + 1 - 1 = 2 * i + 2 by omega] at ih1
      rw [show 2 * (i + 1) + 1 - 2 = 2 * i + 1 by omega] at ih2
      rw [show (2 * i + 2) / 2 = i + 1 by omega, if_neg (by omega)] at ih1
      rw [show (2 * i + 1) / 2 = i by omega] at ih2
      rw [show (2 * (i + 1) + 1) / 2 = i + 1 by omega, if_pos (by omega), hβ, ho, evF_fadd, evF_fadd,
        evF_shiftF _ (evenSym _).β, ih1.2, ih2.1, evF_pow, evF_c3]
      have e1 := b_odd_eq i
      have e2 := h3_add_one (i + 1)
      have e3 := c_odd_rec i
      have n1 : b (2 * (i + 1) + 1) = d (2 * i + 2) + 2 ^ (i + 1) := by
        rw [show 2 * (i + 1) + 1 = 2 * i + 3 by ring]; omega
      have n2 : c (2 * (i + 1) + 1) + 1 = b (2 * i + 1) + 5 * 2 ^ i := by
        rw [show 2 * (i + 1) + 1 = 2 * i + 3 by ring]; omega
      constructor
      · rw [n1]; push_cast; ring
      · have q : ((c (2 * (i + 1) + 1) : ℕ) : ℚ) + 1 = (b (2 * i + 1) : ℚ) + 5 * 2 ^ i := by
          exact_mod_cast n2
        linarith

theorem beta_closed : ∀ m, 13 ≤ m → evF (m / 2) (tblSym (m % 6)).β = b m :=
  fun m hm => (closed_aux m hm).1

theorem obj_closed : ∀ m, 13 ≤ m →
    evF (m / 2) (tblSym (m % 6)).obj = (if m % 2 = 1 then c m else d m) :=
  fun m hm => (closed_aux m hm).2

end Mehiri
