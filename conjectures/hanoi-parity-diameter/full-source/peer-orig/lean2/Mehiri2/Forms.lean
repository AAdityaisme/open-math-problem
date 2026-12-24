/-
  Symbolic values ("forms" α·2^k + β·k + γ) and Lemma E2 (tower costs) of extraction.md.

  * `NN`, `NN_ok`: natural-number values.
  * `Form`, `evF`, `NF`, `NF_ok`: forms with a scale `5376 = 2^8·21`, certified comparison (Lemma E5).
  * `pow2F`, `twVal`, `twEnt`, `twForm`: the tower table of height `k + s` as forms.
  * `E2`: for `n ≥ 4`, every walk between towers of height `n` with the alternating events `altList a r`
    (`r ≤ 8`, `twKey a b r`) has length at least `twVal n a b r` (base `n = 4` and the induction step are
    both single kernel evaluations, `decide +kernel`).
  * `twForm_ok`: the form table is a sound tower table at every height `k + s ≥ 4`.

  Note on `NF.meet`: a pure componentwise minimum is sound but too weak for the step of E2 (it mixes the
  constant terms of incomparable-looking candidates and the step check fails).  `NF.meet f g` is `f` if
  `f ≤ g` is certified, else `g` if `g ≤ f` is certified, else the componentwise minimum.
-/
import Mehiri2.LbSound

namespace Mehiri

/-! ## Natural-number values -/

def NN : Num ℕ := ⟨0, id, (· + ·), Nat.ble, min⟩

theorem NN_ok : NumOK NN (fun v : ℕ => (v : ℚ)) where
  zero := by simp [NN]
  nat n := by simp [NN]
  add a b := by simp [NN]
  le a b h := by
    have : a ≤ b := Nat.le_of_ble_eq_true h
    exact_mod_cast this
  meet_left a b := by simp [NN]
  meet_right a b := by simp [NN]

/-! ## Forms -/

/-- `(α, β, γ)` stands for `(α·2^k + β·k + γ) / 5376`. -/
abbrev Form := ℤ × ℤ × ℤ

/-- the common denominator `2^8·21` -/
def Dsc : ℤ := 5376

def evF (k : ℕ) (f : Form) : ℚ := ((f.1 : ℚ) * 2 ^ k + (f.2.1 : ℚ) * k + f.2.2) / 5376

def fadd (f g : Form) : Form := (f.1 + g.1, f.2.1 + g.2.1, f.2.2 + g.2.2)
def fsub (f g : Form) : Form := (f.1 - g.1, f.2.1 - g.2.1, f.2.2 - g.2.2)
def fmin (f g : Form) : Form := (min f.1 g.1, min f.2.1 g.2.1, min f.2.2 g.2.2)

/-- the hypothesis of Lemma E5 for `d` and `K = K0` (with `f(K0) ≥ 0` instead of `> 0`) -/
def fcert (K0 : ℕ) (d : Form) : Bool :=
  decide (0 ≤ d.1 ∧ 0 ≤ d.1 * ((2 ^ K0 : ℕ) : ℤ) + d.2.1 ∧
    0 ≤ d.1 * ((2 ^ K0 : ℕ) : ℤ) + d.2.1 * (K0 : ℤ) + d.2.2)

/-- certified `f ≤ g` for all `k ≥ K0` -/
def fle (K0 : ℕ) (f g : Form) : Bool := fcert K0 (fsub g f)

def fmeet (K0 : ℕ) (f g : Form) : Form :=
  if fle K0 f g then f else if fle K0 g f then g else fmin f g

def NF (K0 : ℕ) : Num Form :=
  ⟨(0, 0, 0), fun n => (0, 0, 5376 * (n : ℤ)), fadd, fle K0, fmeet K0⟩

/-- Lemma E5 over `ℤ`. -/
theorem certInt (α β γ : ℤ) (K k : ℕ) (h1 : 0 ≤ α) (h2 : 0 ≤ α * 2 ^ K + β)
    (h3 : 0 ≤ α * 2 ^ K + β * K + γ) (hk : K ≤ k) : 0 ≤ α * 2 ^ k + β * k + γ := by
  induction k, hk using Nat.le_induction with
  | base => exact h3
  | succ m hm ih =>
    have e1 : (2 : ℤ) ^ K ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
    have e2 : α * 2 ^ K ≤ α * 2 ^ m := mul_le_mul_of_nonneg_left e1 h1
    push_cast
    rw [pow_succ]
    nlinarith

theorem fcert_sound {K0 k : ℕ} (hk : K0 ≤ k) {d : Form} (h : fcert K0 d = true) :
    0 ≤ evF k d := by
  simp only [fcert, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  push_cast at h2 h3
  have := certInt d.1 d.2.1 d.2.2 K0 k h1 h2 h3 hk
  unfold evF
  apply div_nonneg _ (by norm_num)
  exact_mod_cast this

theorem evF_fsub (k : ℕ) (f g : Form) : evF k (fsub g f) = evF k g - evF k f := by
  simp only [evF, fsub]; push_cast; ring

theorem fle_sound {K0 k : ℕ} (hk : K0 ≤ k) {f g : Form} (h : fle K0 f g = true) :
    evF k f ≤ evF k g := by
  have := fcert_sound hk h
  rw [evF_fsub] at this
  linarith

theorem evF_fmin_left (k : ℕ) (f g : Form) : evF k (fmin f g) ≤ evF k f := by
  unfold evF fmin
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h1 : ((min f.1 g.1 : ℤ) : ℚ) ≤ f.1 := by exact_mod_cast min_le_left _ _
  have h2 : ((min f.2.1 g.2.1 : ℤ) : ℚ) ≤ f.2.1 := by exact_mod_cast min_le_left _ _
  have h3 : ((min f.2.2 g.2.2 : ℤ) : ℚ) ≤ f.2.2 := by exact_mod_cast min_le_left _ _
  have p : (0 : ℚ) ≤ 2 ^ k := by positivity
  have q : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  dsimp only
  nlinarith [mul_le_mul_of_nonneg_right h1 p, mul_le_mul_of_nonneg_right h2 q]

theorem fmin_comm (f g : Form) : fmin f g = fmin g f := by
  simp [fmin, min_comm]

theorem NF_ok (K0 k : ℕ) (hk : K0 ≤ k) : NumOK (NF K0) (evF k) where
  zero := by simp [NF, evF]
  nat n := by simp [NF, evF]
  add a b := by simp only [NF, evF, fadd]; push_cast; ring
  le a b h := fle_sound hk h
  meet_left a b := by
    simp only [NF, fmeet]
    split_ifs with h1 h2
    · exact le_refl _
    · exact fle_sound hk h2
    · exact evF_fmin_left k a b
  meet_right a b := by
    simp only [NF, fmeet]
    split_ifs with h1 h2
    · exact fle_sound hk h1
    · exact le_refl _
    · rw [fmin_comm]; exact evF_fmin_left k b a

/-! ## Powers of two and tower tables as forms -/

/-- the form of `2^(k+s)` (exact for `-8 ≤ s`) -/
def pow2F (s : ℤ) : Form := (if 0 ≤ s then 5376 * 2 ^ s.toNat else 5376 / 2 ^ (-s).toNat, 0, 0)

/-- the tower costs of Lemma E2 at height `n` -/
def twVal (n : ℕ) (a b : Fin 3) (r : ℕ) : ℕ :=
  if r = 0 then (if a = b then 0 else 2 ^ n - 1) else 2 ^ n + r - 1

/-- the form of `twVal (k + s)` -/
def twEnt (s : ℤ) (a b : Fin 3) (r : ℕ) : Form :=
  if r = 0 then (if a = b then (0, 0, 0) else ((pow2F s).1, 0, -5376))
  else ((pow2F s).1, 0, 5376 * ((r : ℤ) - 1))

def twForm (s : ℤ) : TwTab Form := mkTw (NF 0) 8 (twEnt s)

theorem pow2F_coef (k : ℕ) (s : ℤ) (h8 : -8 ≤ s) (hks : 0 ≤ (k : ℤ) + s) :
    ((pow2F s).1 : ℚ) * 2 ^ k = 5376 * 2 ^ ((k : ℤ) + s).toNat := by
  unfold pow2F
  dsimp only
  split_ifs with hs
  · obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    have e : ((k : ℤ) + (t : ℤ)).toNat = k + t := by omega
    rw [e, Int.toNat_natCast]
    push_cast
    rw [pow_add]; ring
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, s = -(t : ℤ) := ⟨(-s).toNat, by omega⟩
    subst ht
    have t8 : t ≤ 8 := by omega
    have tk : t ≤ k := by omega
    have e1 : (-(-(t : ℤ))).toNat = t := by omega
    have e2 : ((k : ℤ) + -(t : ℤ)).toNat = k - t := by omega
    rw [e1, e2]
    have hc : (((5376 : ℤ) / 2 ^ t : ℤ) : ℚ) = 5376 / 2 ^ t := by
      interval_cases t <;> norm_num
    rw [hc]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + t := ⟨k - t, by omega⟩
    rw [Nat.add_sub_cancel, pow_add]
    field_simp

/-- the value of `pow2F` -/
theorem evF_pow2F (k : ℕ) (s : ℤ) (h8 : -8 ≤ s) (hks : 0 ≤ (k : ℤ) + s) :
    evF k (pow2F s) = 2 ^ ((k : ℤ) + s).toNat := by
  have h := pow2F_coef k s h8 hks
  unfold evF
  rw [show (pow2F s).2.1 = 0 from rfl, show (pow2F s).2.2 = 0 from rfl, h]
  push_cast; ring

/-- `pow2F s - 1` as an upper-bound expression: its value is `2^(k+s) - 1` -/
theorem evF_pow2F_sub_one (k : ℕ) (s : ℤ) (h8 : -8 ≤ s) (hks : 0 ≤ (k : ℤ) + s) :
    evF k (pow2F s) - 1 = ((2 ^ ((k : ℤ) + s).toNat - 1 : ℕ) : ℚ) := by
  rw [evF_pow2F k s h8 hks, Nat.cast_sub Nat.one_le_two_pow]
  push_cast; ring

theorem evF_twEnt (k : ℕ) (s : ℤ) (h8 : -8 ≤ s) (h1 : 1 ≤ (k : ℤ) + s) (a b : Fin 3) (r : ℕ) :
    evF k (twEnt s a b r) = (twVal ((k : ℤ) + s).toNat a b r : ℚ) := by
  have hX := pow2F_coef k s h8 (by omega)
  set n := ((k : ℤ) + s).toNat
  have hn : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  unfold twEnt twVal evF
  split_ifs with hr hab
  · simp
  · rw [Nat.cast_sub hn, div_eq_iff (by norm_num)]
    dsimp only
    push_cast
    linear_combination hX
  · rw [Nat.cast_sub (by omega), div_eq_iff (by norm_num)]
    dsimp only
    push_cast
    linear_combination hX

/-! ## Tables -/

theorem twGet_mkTw_eq {V : Type} (N : Num V) (R : ℕ) (f : Fin 3 → Fin 3 → ℕ → V) (a b : Fin 3)
    (r : ℕ) : twGet N (mkTw N R f) a b r = if twKey a b r = true ∧ r ≤ R then f a b r else N.zero := by
  unfold twGet mkTw
  rw [getD_allD_map, getD_allD_map]
  by_cases hr : r < R + 1
  · rw [getD_range_map _ _ hr]
    by_cases hk : twKey a b r = true
    · simp [hk, show r ≤ R by omega]
    · simp [hk]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp [show ¬ r ≤ R by omega]

theorem twGet_NF (K0 : ℕ) (t : TwTab Form) (a b : Fin 3) (r : ℕ) :
    twGet (NF K0) t a b r = twGet (NF 0) t a b r := rfl

/-- the form table at height `k + s` is sound as soon as the tower bound holds at that height -/
theorem twForm_ok_of (K0 k : ℕ) (s : ℤ) (h1 : 1 ≤ (k : ℤ) + s) (h8 : -8 ≤ s)
    (hE : ∀ a b r L, twKey a b r = true → r ≤ 8 →
      EW (rep ((k : ℤ) + s).toNat a) (altList a r) (rep ((k : ℤ) + s).toNat b) L →
      (twVal ((k : ℤ) + s).toNat a b r : ℚ) ≤ L) :
    TwOK (evF k) (NF K0) (twForm s) ((k : ℤ) + s).toNat := by
  intro a b r L hw
  rw [twGet_NF, twForm, twGet_mkTw_eq]
  split_ifs with h
  · rw [evF_twEnt k s h8 h1]
    exact hE a b r L h.1 h.2 hw
  · simp [NF, evF]

/-! ## Lemma E2: kernel checks -/

/-- base case: the exact table of height 4 -/
theorem twTabRec4 : twTabRec NN 8 4 = mkTw NN 8 (twVal 4) := by decide +kernel

/-- the oracle of the induction step: towers one disc lower are evaluated by `twForm (-1)` -/
def stepOrc : Orc Form := fun d => if d = 1 then twLook (NF 5) (twForm (-1)) else fun _ _ _ => (NF 5).zero

def stepLb (a b : Fin 3) (r : ℕ) : Form := lbW (NF 5) stepOrc 1 0 ⟨[a], a⟩ (altList a r) ⟨[b], b⟩

def stepChk : Bool := allD.all (fun a => allD.all (fun b => (List.range 9).all (fun r =>
  !twKey a b r || (NF 5).le (twEnt 0 a b r) (stepLb a b r))))

/-- induction step: one kernel evaluation for all 25 keys -/
theorem stepChk_true : stepChk = true := by decide +kernel

theorem stepChk_spec (a b : Fin 3) (r : ℕ) (hk : twKey a b r = true) (hr : r ≤ 8) :
    (NF 5).le (twEnt 0 a b r) (stepLb a b r) = true := by
  have h := stepChk_true
  unfold stepChk at h
  simp only [List.all_eq_true] at h
  have := h a (mem_allD a) b (mem_allD b) r (List.mem_range.2 (by omega))
  simpa [hk] using this

/-! ## Lemma E2 -/

theorem E2 : ∀ n, 4 ≤ n → ∀ a b r L, twKey a b r = true → r ≤ 8 →
    EW (rep n a) (altList a r) (rep n b) L → (twVal n a b r : ℚ) ≤ L := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro a b r L hk hr hw
    have h := twTabRec_sound NN (fun v : ℕ => (v : ℚ)) NN_ok 8 4 a b r L hw
    rw [twTabRec4, twGet_mkTw_eq, if_pos ⟨hk, hr⟩] at h
    exact h
  | succ n hn ih =>
    intro a b r L hk hr hw
    have hok := NF_ok 5 (n + 1) (by omega)
    have htw : TwOK (evF (n + 1)) (NF 5) (twForm (-1)) n := by
      have e : (((n + 1 : ℕ) : ℤ) + -1).toNat = n := by omega
      have := twForm_ok_of 5 (n + 1) (-1) (by omega) (by norm_num) (by rw [e]; exact ih)
      rwa [e] at this
    have horc : OrcOK (evF (n + 1)) stepOrc (n + 1) := by
      intro d a' es b' L' _ hw'
      by_cases hd1 : d = 1
      · subst hd1
        simp only [stepOrc]
        exact twLook_sound (NF 5) (evF (n + 1)) hok _ n htw a' es b' L' (by simpa using hw')
      · simp only [stepOrc, if_neg hd1]
        exact ev_zero_le (NF 5) (evF (n + 1)) hok L'
    have hlb := lbW_sound (NF 5) (evF (n + 1)) hok stepOrc (n + 1) horc 1 0 ⟨[a], a⟩ (altList a r)
      ⟨[b], b⟩ L (Nat.zero_le _) (by simp) (by simp)
      (by simpa [Shape.cfg, List.replicate_succ] using hw)
    have hle := hok.le _ _ (stepChk_spec a b r hk hr)
    rw [evF_twEnt (n + 1) 0 (by norm_num) (by omega)] at hle
    have e : (((n + 1 : ℕ) : ℤ) + 0).toNat = n + 1 := by omega
    rw [e] at hle
    exact le_trans hle hlb

set_option linter.unusedVariables false in
/-- the form tables are sound tower tables at every height `k + s ≥ 4` (for symbolic heights);
`hk` is not needed (the table lookup only uses `zero`) but kept for the interface. -/
theorem twForm_ok (K0 k : ℕ) (s : ℤ) (hk : K0 ≤ k) (h4 : 4 ≤ (k : ℤ) + s) (h8 : -8 ≤ s) :
    TwOK (evF k) (NF K0) (twForm s) ((k : ℤ) + s).toNat :=
  twForm_ok_of K0 k s (by omega) h8 (E2 _ (by omega))

end Mehiri
