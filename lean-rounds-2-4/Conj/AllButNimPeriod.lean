-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# The least period of all-but nim with excluded moves `{a, b, a+b, 2a+b}`

Suetsugu and Abuku, *All-but Nim with FES sets of size 4* (GPW 2019), Conjecture 3, restated as Conjecture A.10 in
Larsson and Saha, *A brief conversation about subtraction games* (Games of No Chance 6, 2025; arXiv:2405.20054v2).
Main theorems: `conjecture_A10` (all `m ≥ 1`) and `printed_m_zero_false` (the printed case `m = 0` is false).
The tiling follows the one in LuminaBench/solved-conjectures, `four-exclusion-nim`, which proves Conjecture A.8.
-/

namespace AllButNimPeriod

/-- Nim-value of a heap of `n` when every positive removal except those in `S` is legal: the least value that no
option has. -/
noncomputable def nimValue (S : Set ℕ) (n : ℕ) : ℕ :=
  sInf {v | ∀ m : Fin n, n - (m : ℕ) ∉ S → nimValue S m ≠ v}
termination_by n
decreasing_by exact m.2

/-- `g` satisfies the mex rule for the excluded set `S`. -/
def MexRule (S : Set ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ n, (∀ m < n, n - m ∉ S → g m ≠ g n) ∧ ∀ v < g n, ∃ m < n, n - m ∉ S ∧ g m = v

lemma nimValue_mexRule (S : Set ℕ) : MexRule S (nimValue S) := by
  intro n
  have hne : {v | ∀ m : Fin n, n - (m : ℕ) ∉ S → nimValue S m ≠ v}.Nonempty := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun m : Fin n => nimValue S m).bddAbove
    exact ⟨M + 1, fun m _ h => by have := hM ⟨m, rfl⟩; simp only at this; omega⟩
  have hmem := Nat.sInf_mem hne
  constructor
  · intro m hm hS
    rw [nimValue.eq_1 S n]
    exact hmem ⟨m, hm⟩ hS
  · intro v hv
    rw [nimValue.eq_1 S n] at hv
    have := Nat.notMem_of_lt_sInf hv
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at this
    obtain ⟨m, h1, h2⟩ := this
    exact ⟨m, m.2, h1, h2⟩

lemma MexRule.eq {S : Set ℕ} {g g' : ℕ → ℕ} (h : MexRule S g) (h' : MexRule S g') : g = g' := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_trichotomy (g n) (g' n) with hlt | heq | hlt
    · obtain ⟨m, hm, hS, e⟩ := (h' n).2 _ hlt
      exact absurd ((ih m hm).trans e) ((h n).1 m hm hS)
    · exact heq
    · obtain ⟨m, hm, hS, e⟩ := (h n).2 _ hlt
      exact absurd ((ih m hm).symm.trans e) ((h' n).1 m hm hS)

section Tiling

variable {a r k : ℤ}

/-- `1` on residues below `r`, else `0`. -/
def ee (r x : ℤ) : ℤ := if x < r then 1 else 0

def al (a r j n : ℤ) : ℤ := (n - 2 * j * r) % a
def be (a r j n : ℤ) : ℤ := (n - j * r) % a
def QQ (a r k : ℤ) : ℤ := 4 * k * a + 3 * r
def cc (a r k : ℤ) : ℤ := 2 * k * a + r

/-- Start of block `j` in the lane of `n` modulo `a`. -/
def X (a r k j n : ℤ) : ℤ := j * QQ a r k + 2 * al a r j n - be a r j n
/-- Number of vacant cells of the block. -/
def zz (a r k j n : ℤ) : ℤ := 2 * k + 2 * ee r (al a r j n) - ee r (be a r j n)
/-- Number of incoming cells of the block. -/
def ww (a r k j n : ℤ) : ℤ := 2 * k + 2 * ee r ((n - (2 * j + 1) * r) % a)

lemma ee_cases (r x : ℤ) : (ee r x = 0 ∧ r ≤ x) ∨ (ee r x = 1 ∧ x < r) := by
  unfold ee; split_ifs with h
  · right; exact ⟨rfl, h⟩
  · left; exact ⟨rfl, by omega⟩

lemma emod_sub (hr : 0 < r) (hra : r < a) (x : ℤ) : (x - r) % a = x % a - r + a * ee r (x % a) := by
  have h0 := Int.emod_nonneg x (show a ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos x (show 0 < a by omega)
  have h2 := Int.emod_add_mul_ediv x a
  rcases ee_cases r (x % a) with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h, show x - r = (x % a - r + a * 0) + a * (x / a) by linarith, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [h, show x - r = (x % a - r + a * 1) + a * (x / a - 1) by linarith, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)

lemma emod_shift (x y t : ℤ) (h : x = y + a * t) : x % a = y % a := by
  rw [h, Int.add_mul_emod_self_left]

/-- `X`, `al`, `be`, `zz`, `ww` depend only on the lane. -/
lemma al_lane (j n t : ℤ) : al a r j (n + a * t) = al a r j n := emod_shift _ _ t (by ring)
lemma be_lane (j n t : ℤ) : be a r j (n + a * t) = be a r j n := emod_shift _ _ t (by ring)
lemma X_lane (j n t : ℤ) : X a r k j (n + a * t) = X a r k j n := by simp only [X, al_lane, be_lane]
lemma zz_lane (j n t : ℤ) : zz a r k j (n + a * t) = zz a r k j n := by simp only [zz, al_lane, be_lane]
lemma ww_lane (j n t : ℤ) : ww a r k j (n + a * t) = ww a r k j n := by
  simp only [ww]; rw [emod_shift _ (n - (2 * j + 1) * r) t (by ring)]

lemma al_step (hr : 0 < r) (hra : r < a) (j n : ℤ) :
    (n - (2 * j + 1) * r) % a = al a r j n - r + a * ee r (al a r j n) := by
  rw [al, ← emod_sub hr hra]; congr 1; ring

lemma be_step (hr : 0 < r) (hra : r < a) (j n : ℤ) :
    be a r (j + 1) n = be a r j n - r + a * ee r (be a r j n) := by
  rw [be, be, ← emod_sub hr hra]; congr 1; ring

lemma X_succ (hr : 0 < r) (hra : r < a) (j n : ℤ) :
    X a r k (j + 1) n = X a r k j n + a * (zz a r k j n + ww a r k j n) := by
  have h1 : al a r (j + 1) n =
      (n - (2 * j + 1) * r) % a - r + a * ee r ((n - (2 * j + 1) * r) % a) := by
    rw [al, ← emod_sub hr hra]; congr 1; ring
  have h2 := al_step hr hra j n
  simp only [X, zz, ww, QQ]
  rw [h1, be_step hr hra]
  generalize ee r ((n - (2 * j + 1) * r) % a) = e at *
  rw [h2]; ring

/-- The incoming run of block `j` is the translate by `c` of block `j` of the previous lane. -/
lemma X_incoming (hr : 0 < r) (hra : r < a) (j n : ℤ) :
    X a r k j (n - cc a r k) + cc a r k = X a r k j n + a * zz a r k j n := by
  have h1 : al a r j (n - cc a r k) = (n - (2 * j + 1) * r) % a :=
    emod_shift _ _ (-(2 * k)) (by simp only [cc]; ring)
  have h2 : be a r j (n - cc a r k) = be a r (j + 1) n :=
    emod_shift _ _ (-(2 * k)) (by simp only [cc]; ring)
  simp only [X, zz]
  rw [h1, h2, be_step hr hra, al_step hr hra]
  simp only [cc]; ring

lemma ww_eq (j n : ℤ) : ww a r k j n = 2 * (k + ee r (al a r j (n - cc a r k))) := by
  have h1 : al a r j (n - cc a r k) = (n - (2 * j + 1) * r) % a :=
    emod_shift _ _ (-(2 * k)) (by simp only [cc]; ring)
  rw [ww, h1]; ring

lemma zz_bounds (j n : ℤ) : 2 * k - 1 ≤ zz a r k j n ∧ zz a r k j n ≤ 2 * k + 2 := by
  unfold zz
  rcases ee_cases r (al a r j n) with ⟨h, _⟩ | ⟨h, _⟩ <;>
  rcases ee_cases r (be a r j n) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> omega

lemma ww_ge (j n : ℤ) : 2 * k ≤ ww a r k j n := by
  unfold ww
  rcases ee_cases r ((n - (2 * j + 1) * r) % a) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega

lemma X_mono (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) (n j : ℤ) (d : ℕ) :
    X a r k j n + d ≤ X a r k (j + d) n := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := X_succ (k := k) hr hra (j + d) n
    have h1 := (zz_bounds (a := a) (r := r) (k := k) (j + d) n).1
    have h2 := ww_ge (a := a) (r := r) (k := k) (j + d) n
    rw [show j + ((d + 1 : ℕ) : ℤ) = j + d + 1 by push_cast; ring, h]
    push_cast
    nlinarith

lemma X_le (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) (n : ℤ) {j j' : ℤ} (h : j ≤ j') :
    X a r k j n + (j' - j) ≤ X a r k j' n := by
  have := X_mono hr hra hk n j (j' - j).toNat
  rwa [Int.toNat_of_nonneg (by omega), show j + (j' - j) = j' by ring] at this

lemma X_zero (n : ℤ) : X a r k 0 n = n % a := by
  simp only [X, al, be]; norm_num; ring

lemma X_mod (ha : 0 < a) (j n : ℤ) : ∃ q, n = X a r k j n + a * q := by
  have h1 := Int.emod_add_mul_ediv (n - 2 * j * r) a
  have h2 := Int.emod_add_mul_ediv (n - j * r) a
  refine ⟨2 * ((n - 2 * j * r) / a) - (n - j * r) / a - 4 * k * j, ?_⟩
  simp only [X, al, be, QQ]; linear_combination (-2) * h1 + h2

/-- `n` is cell `t` of block `j` of its lane. -/
def Pos (a r k j t n : ℤ) : Prop :=
  0 ≤ j ∧ 0 ≤ t ∧ t < zz a r k j n + ww a r k j n ∧ n = X a r k j n + a * t

lemma exists_pos (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) {n : ℤ} (hn : 0 ≤ n) :
    ∃ j t, Pos a r k j t n := by
  classical
  have hex : ∃ j : ℕ, n < X a r k j n := by
    refine ⟨n.toNat + 1, ?_⟩
    have := X_le hr hra hk n (show (0 : ℤ) ≤ ((n.toNat + 1 : ℕ) : ℤ) by positivity)
    rw [X_zero] at this
    have h0 := Int.emod_nonneg n (show a ≠ 0 by omega)
    push_cast at *
    rw [Int.toNat_of_nonneg hn] at *
    omega
  have h1 := Nat.find_spec hex
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at h1
    have := X_zero (a := a) (r := r) (k := k) n
    have h2 := Int.emod_add_mul_ediv n a
    have h3 : 0 ≤ a * (n / a) := mul_nonneg (by omega) (Int.ediv_nonneg hn (by omega))
    push_cast at h1; omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h2 := Nat.find_min hex (show j < _ by omega)
  rw [hj] at h1
  push_cast at h1
  rw [X_succ hr hra] at h1
  obtain ⟨q, hq⟩ := X_mod (r := r) (k := k) (show 0 < a by omega) j n
  exact ⟨j, q, by positivity, by nlinarith, by nlinarith, hq⟩

lemma pos_unique (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) {n j t j' t' : ℤ}
    (h : Pos a r k j t n) (h' : Pos a r k j' t' n) : j = j' ∧ t = t' := by
  have key : ∀ {j t j' t'}, Pos a r k j t n → Pos a r k j' t' n → ¬ j < j' := by
    rintro j t j' t' ⟨_, _, h3, h4⟩ ⟨_, h6, _, h8⟩ hlt
    have h1 := X_le hr hra hk n (show j + 1 ≤ j' by omega)
    rw [X_succ hr hra] at h1
    have : a * t < a * (zz a r k j n + ww a r k j n) := mul_lt_mul_of_pos_left h3 (by omega)
    have : 0 ≤ a * t' := mul_nonneg (by omega) h6
    omega
  have hj : j = j' := le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))
  subst hj
  refine ⟨rfl, mul_left_cancel₀ (show a ≠ 0 by omega) ?_⟩
  linarith [h.2.2.2, h'.2.2.2]

/-- The least heap of the tile that contains cell `t` of block `j`. -/
def ow (a r k j t n : ℤ) : ℤ :=
  if t < zz a r k j n then n - a * (t % 2) else n - cc a r k - a * ((t - zz a r k j n) % 2)

/-- `h` is the least heap of some tile. -/
def Anc (a r k h : ℤ) : Prop := ∃ j t, Pos a r k j t h ∧ t < zz a r k j h ∧ t % 2 = 0

/-- `h` is the least heap of the tile of `n`. -/
def Own (a r k h n : ℤ) : Prop := ∃ j t, Pos a r k j t n ∧ h = ow a r k j t n

lemma own_unique (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) {h h' n : ℤ}
    (H : Own a r k h n) (H' : Own a r k h' n) : h = h' := by
  obtain ⟨j, t, p, rfl⟩ := H
  obtain ⟨j', t', p', rfl⟩ := H'
  obtain ⟨rfl, rfl⟩ := pos_unique hr hra hk p p'
  rfl

lemma exists_own (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) {n : ℤ} (hn : 0 ≤ n) : ∃ h, Own a r k h n := by
  obtain ⟨j, t, p⟩ := exists_pos hr hra hk hn
  exact ⟨_, j, t, p, rfl⟩

lemma pos_shift {j t n : ℤ} (u : ℤ) (p : Pos a r k j t n) (h0 : 0 ≤ t + u)
    (h1 : t + u < zz a r k j n + ww a r k j n) : Pos a r k j (t + u) (n + a * u) := by
  refine ⟨p.1, h0, by rwa [zz_lane, ww_lane], ?_⟩
  rw [X_lane]; linarith [p.2.2.2]

/-- Cell `z + u` of a block is the translate by `c` of cell `u` of block `j` in the previous lane. -/
lemma pos_incoming (hr : 0 < r) (hra : r < a) {j u n : ℤ} (hj : 0 ≤ j) (hu : 0 ≤ u) :
    Pos a r k j (zz a r k j n + u) n ∧ 0 ≤ zz a r k j n + u ↔
      (0 ≤ zz a r k j n + u ∧ u < ww a r k j n ∧ n - cc a r k = X a r k j (n - cc a r k) + a * u) := by
  have h := X_incoming (k := k) hr hra j n
  constructor
  · rintro ⟨⟨_, h2, h3, h4⟩, _⟩
    exact ⟨h2, by omega, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨hj, h1, by omega, by linarith⟩, h1⟩

lemma anc_pos_iff (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) {j t h : ℤ} (p : Pos a r k j t h) :
    Anc a r k h ↔ t < zz a r k j h ∧ t % 2 = 0 := by
  constructor
  · rintro ⟨j', t', p', h1, h2⟩
    obtain ⟨rfl, rfl⟩ := pos_unique hr hra hk p p'
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨j, t, p, h1, h2⟩

lemma anc_own {h : ℤ} (H : Anc a r k h) : Own a r k h h := by
  obtain ⟨j, t, p, h1, h2⟩ := H
  exact ⟨j, t, p, by rw [ow, ite_eq_left h1, h2]; ring⟩

/-- Every anchor owns `h + c` and `h + c + a`. -/
lemma anc_own_c (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) {h : ℤ} (H : Anc a r k h) :
    Own a r k h (h + cc a r k) ∧ Own a r k h (h + cc a r k + a) := by
  obtain ⟨j, t, p, h1, h2⟩ := H
  obtain ⟨p1, p2, p3, p4⟩ := p
  have hz := (zz_bounds (a := a) (r := r) (k := k) j (h + cc a r k)).1
  have hw := ww_eq (a := a) (r := r) (k := k) j (h + cc a r k)
  rw [show h + cc a r k - cc a r k = h by ring] at hw
  have hlt : t + 1 < ww a r k j (h + cc a r k) := by
    rw [hw]; simp only [zz] at h1
    rcases ee_cases r (al a r j h) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rcases ee_cases r (be a r j h) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] at h1 <;> rw [e] <;> omega
  have q : Pos a r k j (zz a r k j (h + cc a r k) + t) (h + cc a r k) :=
    ((pos_incoming hr hra p1 p2).2 ⟨by omega, by omega, by
      rw [show h + cc a r k - cc a r k = h by ring]; exact p4⟩).1
  have q' := pos_shift 1 q (by omega) (by omega)
  rw [mul_one] at q'
  refine ⟨⟨j, _, q, ?_⟩, ⟨j, _, q', ?_⟩⟩
  · rw [ow, ite_eq_right (by omega), show zz a r k j (h + cc a r k) + t - zz a r k j (h + cc a r k) = t by ring, h2]
    ring
  · have hl : zz a r k j (h + cc a r k + a) = zz a r k j (h + cc a r k) := by
      have := zz_lane (a := a) (r := r) (k := k) j (h + cc a r k) 1
      rwa [mul_one] at this
    rw [ow, ite_eq_right (by omega), hl,
      show zz a r k j (h + cc a r k) + t + 1 - zz a r k j (h + cc a r k) = t + 1 by ring,
      show (t + 1) % 2 = 1 by omega]
    ring

/-- What the owner of `n` looks like. -/
lemma own_cases (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) {h n : ℤ} (H : Own a r k h n) :
    Anc a r k h ∧ (n = h ∨ n = h + a ∨ n = h + cc a r k ∨ n = h + cc a r k + a) := by
  obtain ⟨j, t, p, rfl⟩ := H
  have hz := (zz_bounds (a := a) (r := r) (k := k) j n).1
  by_cases ht : t < zz a r k j n
  · rw [ow, ite_eq_left ht]
    rcases Int.emod_two_eq_zero_or_one t with e | e
    · rw [e]
      refine ⟨?_, by left; ring⟩
      rw [mul_zero, sub_zero]; exact ⟨j, t, p, ht, e⟩
    · rw [e]
      refine ⟨⟨j, t + -1, ?_, ?_, by omega⟩, by right; left; ring⟩
      · have := pos_shift (-1) p (by have := p.2.1; omega) (by have := p.2.2.1; omega)
        rwa [show n + a * -1 = n - a * 1 by ring] at this
      · have := zz_lane (a := a) (r := r) (k := k) j n (-1)
        rw [show n - a * 1 = n + a * -1 by ring, this]; omega
  · rw [ow, ite_eq_right ht]
    set u := t - zz a r k j n with hu
    have hu0 : 0 ≤ u := by omega
    obtain ⟨g1, g2, g3⟩ := (pos_incoming (k := k) hr hra (n := n) p.1 hu0).1
      ⟨by rw [hu, add_sub_cancel]; exact p, by have := p.2.1; omega⟩
    have hw := ww_eq (a := a) (r := r) (k := k) j n
    have hv : ∀ v, 0 ≤ v → v % 2 = 0 → v ≤ u → n - cc a r k = X a r k j (n - cc a r k) + a * u →
        Anc a r k (n - cc a r k + a * (v - u)) := by
      intro v hv0 hv2 hvu e
      have hzz : v < zz a r k j (n - cc a r k) := by
        simp only [zz]
        rcases ee_cases r (al a r j (n - cc a r k)) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
        rcases ee_cases r (be a r j (n - cc a r k)) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
        rw [e1] at hw <;> rw [e1, e2] <;> omega
      have hww := ww_ge (a := a) (r := r) (k := k) j (n - cc a r k)
      refine ⟨j, v, ⟨p.1, hv0, ?_, ?_⟩, ?_, hv2⟩
      · rw [zz_lane, ww_lane]; omega
      · rw [X_lane]; linear_combination e
      · rwa [zz_lane]
    rcases Int.emod_two_eq_zero_or_one u with e | e
    · rw [e]
      have := hv u hu0 e le_rfl g3
      rw [show n - cc a r k + a * (u - u) = n - cc a r k - a * 0 by ring] at this
      exact ⟨this, by right; right; left; ring⟩
    · rw [e]
      have := hv (u - 1) (by omega) (by omega) (by omega) g3
      rw [show n - cc a r k + a * (u - 1 - u) = n - cc a r k - a * 1 by ring] at this
      exact ⟨this, by right; right; right; ring⟩

lemma anc_nonneg (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) {h : ℤ} (H : Anc a r k h) : 0 ≤ h := by
  obtain ⟨j, t, ⟨h1, h2, _, h4⟩, _, _⟩ := H
  have := X_le hr hra hk h h1
  rw [X_zero] at this
  have h0 := Int.emod_nonneg h (show a ≠ 0 by omega)
  have : 0 ≤ a * t := mul_nonneg (by omega) h2
  omega

lemma cc_eq : cc a r k = ((2 * k - 1) * a + r) + a := by simp only [cc]; ring

/-- Two heaps of one tile differ by an excluded move. -/
lemma diff_excluded (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) {h n m : ℤ} (H : Own a r k h n)
    (H' : Own a r k h m) (hlt : m < n) :
    n - m = a ∨ n - m = cc a r k - a ∨ n - m = cc a r k ∨ n - m = cc a r k + a := by
  have hc : 4 * a < cc a r k := by simp only [cc]; nlinarith
  rcases (own_cases hr hra hk H).2 with e | e | e | e <;>
  rcases (own_cases hr hra hk H').2 with e' | e' | e' | e' <;> omega

/-- Every earlier tile contains a legal option. -/
lemma earlier_reachable (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) {h h' n : ℤ} (H : Own a r k h n)
    (H' : Anc a r k h') (hlt : h' < h) :
    ∃ m, Own a r k h' m ∧ m < n ∧
      ¬(n - m = a ∨ n - m = cc a r k - a ∨ n - m = cc a r k ∨ n - m = cc a r k + a) := by
  have hc : 4 * a < cc a r k := by simp only [cc]; nlinarith
  obtain ⟨hA, hcase⟩ := own_cases hr hra hk H
  have hle : h ≤ n := by rcases hcase with e | e | e | e <;> omega
  by_cases hS : n - h' = a ∨ n - h' = cc a r k - a ∨ n - h' = cc a r k ∨ n - h' = cc a r k + a
  swap
  · exact ⟨h', anc_own H', by omega, hS⟩
  obtain ⟨hc1, hc2⟩ := anc_own_c hr hra hk H'
  obtain ⟨j, t, p, h1, h2⟩ := H'
  have hww := ww_ge (a := a) (r := r) (k := k) j h'
  have p1 := pos_shift 1 p (by have := p.2.1; omega) (by omega)
  rw [mul_one] at p1
  have hl : zz a r k j (h' + a) = zz a r k j h' := by
    have := zz_lane (a := a) (r := r) (k := k) j h' 1
    rwa [mul_one] at this
  rcases hS with e | e | e | e
  · exfalso
    obtain rfl : h = n := by rcases hcase with e' | e' | e' | e' <;> omega
    obtain rfl : h = h' + a := by omega
    have := ((anc_pos_iff hr hra hk p1).1 hA).2
    omega
  · by_cases hs : t + 1 < zz a r k j h'
    · refine ⟨h' + a, ⟨j, _, p1, ?_⟩, by omega, by omega⟩
      rw [ow, ite_eq_left (by omega), show (t + 1) % 2 = 1 by omega]; ring
    · exfalso
      have hz := (zz_bounds (a := a) (r := r) (k := k) j h').1
      have p2 := pos_shift (-2) p (by omega) (by omega)
      have hA2 : Anc a r k (h' + a * -2) := ⟨j, _, p2, by rw [zz_lane]; omega, by omega⟩
      have := (anc_own_c hr hra hk hA2).2
      rw [show h' + a * -2 + cc a r k + a = n by linarith] at this
      have := own_unique hr hra hk H this
      omega
  · exfalso
    rw [show h' + cc a r k = n by omega] at hc1
    have := own_unique hr hra hk H hc1; omega
  · exfalso
    rw [show h' + cc a r k + a = n by omega] at hc2
    have := own_unique hr hra hk H hc2; omega

/-- Translation by `a * Q` maps block `j` to block `j + a`. -/
lemma pos_period (ha : 0 < a) {j t n : ℤ} (p : Pos a r k j t n) :
    Pos a r k (j + a) t (n + a * QQ a r k) ∧
      zz a r k (j + a) (n + a * QQ a r k) = zz a r k j n := by
  have h1 : al a r (j + a) n = al a r j n := emod_shift _ _ (-(2 * r)) (by ring)
  have h2 : be a r (j + a) n = be a r j n := emod_shift _ _ (-r) (by ring)
  have h3 : (n - (2 * (j + a) + 1) * r) % a = (n - (2 * j + 1) * r) % a :=
    emod_shift _ _ (-(2 * r)) (by ring)
  have hz : zz a r k (j + a) (n + a * QQ a r k) = zz a r k j n := by rw [zz_lane, zz, zz, h1, h2]
  refine ⟨⟨by have := p.1; omega, p.2.1, ?_, ?_⟩, hz⟩
  · rw [hz, ww_lane, ww, h3]; exact p.2.2.1
  · rw [X_lane]; have := p.2.2.2; simp only [X] at this ⊢; rw [h1, h2]; linear_combination this

lemma own_period (ha : 0 < a) {h n : ℤ} (H : Own a r k h n) :
    Own a r k (h + a * QQ a r k) (n + a * QQ a r k) := by
  obtain ⟨j, t, p, rfl⟩ := H
  obtain ⟨p', hz⟩ := pos_period ha p
  refine ⟨_, _, p', ?_⟩
  simp only [ow, hz]; split_ifs <;> ring

end Tiling

section Rank

lemma exists_count_eq (p : ℕ → Prop) [DecidablePred p] {N v : ℕ} (h : v < Nat.count p N) :
    ∃ m < N, p m ∧ Nat.count p m = v := by
  induction N with
  | zero => simp at h
  | succ N ih =>
    rw [Nat.count_succ] at h
    by_cases hv : v < Nat.count p N
    · obtain ⟨m, h1, h2⟩ := ih hv
      exact ⟨m, by omega, h2⟩
    · by_cases hp : p N
      · rw [ite_eq_left hp] at h
        exact ⟨N, by omega, hp, by omega⟩
      · rw [ite_eq_right hp] at h; omega

lemma count_mul (p : ℕ → Prop) [DecidablePred p] {P : ℕ} (hp : ∀ n, p (P + n) ↔ p n) (m : ℕ) :
    Nat.count p (m * P) = m * Nat.count p P := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : (fun n => p (P + n)) = p := funext fun n => propext (hp n)
    rw [show (m + 1) * P = P + m * P by ring, Nat.count_add]
    simp only [hp]
    rw [ih]; ring

variable {a r k : ℕ}

/-- `h` is the least heap of its tile. -/
def A (a r k h : ℕ) : Prop := Anc (a : ℤ) r k h

open Classical in
/-- The rank of the tile that contains `n`. -/
noncomputable def G (a r k n : ℕ) : ℕ :=
  if h : ∃ o : ℕ, Own (a : ℤ) r k o n then Nat.count (A a r k) h.choose else 0

open Classical in
lemma G_eq (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) {o n : ℕ} (H : Own (a : ℤ) r k o n) :
    G a r k n = Nat.count (A a r k) o := by
  have h : ∃ o : ℕ, Own (a : ℤ) r k o n := ⟨o, H⟩
  have := own_unique (by omega) (by omega) (by omega) h.choose_spec H
  rw [G, dite_eq_left h, show h.choose = o by exact_mod_cast this]

lemma exists_own_nat (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) (n : ℕ) :
    ∃ o : ℕ, Own (a : ℤ) r k o n ∧ A a r k o ∧
      (n = o ∨ n = o + a ∨ n = o + (2 * k * a + r) ∨ n = o + (2 * k * a + r) + a) := by
  obtain ⟨h, H⟩ := exists_own (a := a) (r := r) (k := k) (by omega) (by omega) (by omega)
    (show (0 : ℤ) ≤ n by positivity)
  obtain ⟨h1, h2⟩ := own_cases (by omega) (by omega) (by omega) H
  have h0 := anc_nonneg (by omega) (by omega) (by omega) h1
  lift h to ℕ using h0
  refine ⟨h, H, h1, ?_⟩
  simp only [cc] at h2
  exact_mod_cast h2

lemma own_of_G_eq (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) {o n m : ℕ} (H : Own (a : ℤ) r k o n)
    (h : G a r k m = G a r k n) : Own (a : ℤ) r k o m := by
  classical
  obtain ⟨o', H', h1, _⟩ := exists_own_nat hr hra hk m
  have h2 : A a r k o := (own_cases (by omega) (by omega) (by omega) H).1
  rw [G_eq hr hra hk H, G_eq hr hra hk H'] at h
  rwa [← Nat.count_injective h1 h2 h]

lemma mexRule_G (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) {b : ℕ} (hb : b + a = 2 * k * a + r) :
    MexRule {a, b, a + b, 2 * a + b} (G a r k) := by
  classical
  have hb' : cc (a : ℤ) r k = b + a := by simp only [cc]; exact_mod_cast hb.symm
  intro n
  obtain ⟨o, H, hA, _⟩ := exists_own_nat hr hra hk n
  constructor
  · intro m hm hS h
    apply hS
    have := diff_excluded (by omega) (by omega) (by omega) H (own_of_G_eq hr hra hk H h)
      (by exact_mod_cast hm)
    rw [hb'] at this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · intro v hv
    rw [G_eq hr hra hk H] at hv
    obtain ⟨h', h1, h2, h3⟩ := exists_count_eq _ hv
    obtain ⟨m, g1, g2, g3⟩ := earlier_reachable (by omega) (by omega) (by omega) H h2
      (by exact_mod_cast h1)
    have h0 : 0 ≤ m := by
      have := (own_cases (by omega) (by omega) (by omega) g1).2
      rw [hb'] at this; omega
    lift m to ℕ using h0
    refine ⟨m, by exact_mod_cast g2, ?_, by rw [G_eq hr hra hk g1, h3]⟩
    rw [hb'] at g3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

/-- The conjectured period when `gcd(a, b) = 1`. -/
def PP (a r k : ℕ) : ℕ := a * (4 * k * a + 3 * r)

lemma PP_cast : ((PP a r k : ℕ) : ℤ) = a * QQ (a : ℤ) r k := by
  simp only [PP, QQ]; push_cast; ring

lemma anc_period (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) (h : ℕ) :
    A a r k (PP a r k + h) ↔ A a r k h := by
  have ha : (0 : ℤ) < a := by omega
  constructor
  · intro H
    obtain ⟨o, h1, h2, _⟩ := exists_own_nat hr hra hk h
    have h3 := own_period ha h1
    have h4 := anc_own H
    rw [Nat.cast_add, PP_cast, add_comm] at h4
    have := own_unique (by omega) (by omega) (by omega) h3 h4
    obtain rfl : o = h := by omega
    exact h2
  · intro H
    have := (own_cases (by omega) (by omega) (by omega) (own_period ha (anc_own H))).1
    rw [← PP_cast, add_comm] at this
    exact_mod_cast this

open Classical in
lemma G_period (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) (n : ℕ) :
    G a r k (n + PP a r k) = G a r k n + Nat.count (A a r k) (PP a r k) := by
  obtain ⟨o, h1, _⟩ := exists_own_nat hr hra hk n
  have h3 := own_period (show (0 : ℤ) < a by omega) h1
  rw [← PP_cast] at h3
  rw [G_eq hr hra hk h1, G_eq hr hra hk (o := o + PP a r k) (by exact_mod_cast h3), add_comm o,
    Nat.count_add]
  simp only [anc_period hr hra hk]
  ring

open Classical in
lemma saltus_pos (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) : 0 < Nat.count (A a r k) (PP a r k) := by
  obtain ⟨o, _, h2, h3⟩ := exists_own_nat hr hra hk 0
  obtain rfl : o = 0 := by omega
  have h : 0 < PP a r k := Nat.mul_pos (by omega) (by omega)
  have := Nat.count_monotone (A a r k) (show 1 ≤ PP a r k by omega)
  rw [Nat.count_succ, ite_eq_left h2] at this
  omega

end Rank

section Markers

variable {a r k : ℕ}

/-- Heap `n` shares its value with the heap `c` or `c + a` below it (`c = a + b`). -/
def Inc (a r k : ℕ) (g : ℕ → ℕ) (n : ℕ) : Prop :=
  g n = g (n - (2 * k * a + r)) ∨ g n = g (n - (2 * k * a + r + a))

/-- Heap `n` starts a block. -/
def St (a r k : ℕ) (g : ℕ → ℕ) (n : ℕ) : Prop := ¬ Inc a r k g n ∧ Inc a r k g (n - a)

/-- Heap `n` starts a block with exactly `2k + 1` vacant cells. -/
def Sp (a r k : ℕ) (g : ℕ → ℕ) (n : ℕ) : Prop :=
  St a r k g n ∧ ¬ Inc a r k g (n + 2 * k * a) ∧ Inc a r k g (n + (2 * k + 1) * a)

lemma inc_iff (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) {n : ℕ} (hn : 2 * k * a + r + a ≤ n) {j t : ℤ}
    (p : Pos (a : ℤ) r k j t n) : Inc a r k (G a r k) n ↔ zz (a : ℤ) r k j n ≤ t := by
  obtain ⟨o, H, hA, ho⟩ := exists_own_nat hr hra hk n
  have e : (o : ℤ) = ow (a : ℤ) r k j t n := own_unique (by omega) (by omega) (by omega) H ⟨j, t, p, rfl⟩
  have hc : cc (a : ℤ) r k = ((2 * k * a + r : ℕ) : ℤ) := by simp only [cc]; push_cast; ring
  have hca : 4 * a ≤ 2 * k * a + r := by nlinarith
  generalize hC : 2 * k * a + r = C at *
  have key : ∀ m : ℕ, G a r k n = G a r k m → o ≤ m := by
    intro m h
    have := (own_cases (by omega) (by omega) (by omega) (own_of_G_eq hr hra hk H h.symm)).2
    rw [hc] at this; omega
  rw [ow] at e
  constructor
  · intro h
    by_contra ht
    rw [ite_eq_left (by omega)] at e
    have h2 : t % 2 = 0 ∨ t % 2 = 1 := by omega
    have h1 : o ≤ n - C := by
      rcases h with h | h <;> rw [hC] at h <;> have := key _ h <;> omega
    rcases h2 with h2 | h2 <;> rw [h2] at e <;> omega
  · intro ht
    rw [ite_eq_right (by omega), hc] at e
    have ha : G a r k n = G a r k o := by rw [G_eq hr hra hk H, G_eq hr hra hk (anc_own hA)]
    have h2 : (t - zz (a : ℤ) r k j n) % 2 = 0 ∨ (t - zz (a : ℤ) r k j n) % 2 = 1 := by omega
    rcases h2 with h2 | h2 <;> rw [h2] at e
    · left; rw [hC, ha]; congr 1; omega
    · right; rw [hC, ha]; congr 1; omega

lemma pos_pred (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) {j : ℤ} {n : ℕ} (hn : a ≤ n)
    (p : Pos (a : ℤ) r k j 0 n) :
    Pos (a : ℤ) r k (j - 1) (zz (a : ℤ) r k (j - 1) ((n - a : ℕ) : ℤ) +
      ww (a : ℤ) r k (j - 1) ((n - a : ℕ) : ℤ) - 1) ((n - a : ℕ) : ℤ) := by
  obtain ⟨p1, _, _, p4⟩ := p
  have hc : ((n - a : ℕ) : ℤ) = n + a * (-1) := by push_cast [hn]; ring
  have hj : j ≠ 0 := by
    rintro rfl
    rw [X_zero] at p4
    have := Int.emod_lt_of_pos (n : ℤ) (show (0 : ℤ) < a by omega)
    omega
  have h := X_succ (k := (k : ℤ)) (show (0 : ℤ) < r by omega) (show (r : ℤ) < a by omega) (j - 1) n
  rw [sub_add_cancel] at h
  have hz := (zz_bounds (a := a) (r := r) (k := k) (j - 1) n).1
  have hw := ww_ge (a := a) (r := r) (k := k) (j - 1) n
  rw [hc, zz_lane, ww_lane]
  refine ⟨by omega, ?_, by rw [zz_lane, ww_lane]; omega, ?_⟩
  · omega
  · rw [X_lane]; linear_combination p4 + h

lemma st_iff (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) {n : ℕ} (hn : 2 * k * a + r + 2 * a ≤ n) {j t : ℤ}
    (p : Pos (a : ℤ) r k j t n) : St a r k (G a r k) n ↔ t = 0 := by
  have hz := (zz_bounds (a := a) (r := r) (k := k) j n).1
  rw [St, inc_iff hr hra hk (by omega) p]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h0
    have p' := pos_shift (-1) p (by have := p.2.1; omega) (by have := p.2.2.1; omega)
    rw [show (n : ℤ) + a * -1 = ((n - a : ℕ) : ℤ) by push_cast [show a ≤ n by omega]; ring] at p'
    rw [inc_iff hr hra hk (by omega) p',
      show ((n - a : ℕ) : ℤ) = n + a * (-1) by push_cast [show a ≤ n by omega]; ring, zz_lane] at h2
    omega
  · rintro rfl
    refine ⟨by omega, ?_⟩
    rw [inc_iff hr hra hk (by omega) (pos_pred hr hra hk (by omega) p)]
    have := ww_ge (a := a) (r := r) (k := k) (j - 1) ((n - a : ℕ) : ℤ)
    omega

lemma sp_iff (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) {n : ℕ} (hn : 2 * k * a + r + 2 * a ≤ n) {j t : ℤ}
    (p : Pos (a : ℤ) r k j t n) :
    Sp a r k (G a r k) n ↔ t = 0 ∧ al (a : ℤ) r j n < r ∧ be (a : ℤ) r j n < r := by
  rw [Sp, st_iff hr hra hk hn p]
  refine and_congr_right ?_
  rintro rfl
  have hz := zz_bounds (a := a) (r := r) (k := k) j n
  have hw := ww_ge (a := a) (r := r) (k := k) j n
  have p1 := pos_shift (2 * k) p (by omega) (by omega)
  have p2 := pos_shift (2 * k + 1) p (by omega) (by omega)
  rw [zero_add] at p1 p2
  rw [show (n : ℤ) + a * (2 * k) = ((n + 2 * k * a : ℕ) : ℤ) by push_cast; ring] at p1
  rw [show (n : ℤ) + a * (2 * k + 1) = ((n + (2 * k + 1) * a : ℕ) : ℤ) by push_cast; ring] at p2
  rw [inc_iff hr hra hk (by omega) p1, inc_iff hr hra hk (by omega) p2,
    show ((n + 2 * k * a : ℕ) : ℤ) = (n : ℤ) + a * (2 * k) by push_cast; ring,
    show ((n + (2 * k + 1) * a : ℕ) : ℤ) = (n : ℤ) + a * (2 * k + 1) by push_cast; ring, zz_lane, zz_lane]
  simp only [zz]
  rcases ee_cases (r : ℤ) (al (a : ℤ) r j n) with ⟨e, _⟩ | ⟨e, _⟩ <;>
  rcases ee_cases (r : ℤ) (be (a : ℤ) r j n) with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> omega

lemma pos_period_mul (ha : 0 < a) {j t : ℤ} {n : ℕ} (p : Pos (a : ℤ) r k j t n) (M : ℕ) :
    Pos (a : ℤ) r k (j + M * a) t ((M * PP a r k + n : ℕ) : ℤ) := by
  induction M with
  | zero => simpa using p
  | succ M ih =>
    have := (pos_period (show (0 : ℤ) < a by omega) ih).1
    rw [← PP_cast] at this
    convert this using 1 <;> push_cast <;> ring

lemma al_mul (ha : 0 < a) (j n : ℤ) (M : ℕ) : al (a : ℤ) r (j + M * a) n = al (a : ℤ) r j n :=
  emod_shift _ _ (-(2 * M * r)) (by ring)
lemma be_mul (ha : 0 < a) (j n : ℤ) (M : ℕ) : be (a : ℤ) r (j + M * a) n = be (a : ℤ) r j n :=
  emod_shift _ _ (-(M * r)) (by ring)

open Classical in
/-- Block starts below `PP`, counted by lane and block number. -/
lemma count_starts (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) (R : ℤ → ℤ → Prop)
    (hR : ∀ j n t : ℤ, R (n + a * t) j ↔ R n j) :
    Nat.count (fun n : ℕ => ∃ j, Pos (a : ℤ) r k j 0 n ∧ R n j) (PP a r k) =
      ((Finset.Ico (0 : ℤ) a ×ˢ Finset.Ico (0 : ℤ) a).filter fun x => R x.1 x.2).card := by
  have hr' : (0 : ℤ) < r := by omega
  have hra' : (r : ℤ) < a := by omega
  have hk' : (2 : ℤ) ≤ k := by omega
  have ha : (0 : ℤ) < a := by omega
  have hXa : ∀ n : ℤ, X (a : ℤ) r k a n = PP a r k + n % a := by
    intro n
    have h1 : al (a : ℤ) r a n = n % a := emod_shift _ _ (-(2 * r)) (by ring)
    have h2 : be (a : ℤ) r a n = n % a := emod_shift _ _ (-r) (by ring)
    rw [X, h1, h2, PP_cast]; ring
  have hsym : ∀ i j : ℤ, ∃ t, X (a : ℤ) r k j i = i + a * t := by
    intro i j
    obtain ⟨q, hq⟩ := X_mod (r := (r : ℤ)) (k := (k : ℤ)) ha j i
    exact ⟨-q, by linarith⟩
  have hX0 : ∀ i j : ℤ, 0 ≤ j → 0 ≤ X (a : ℤ) r k j i := by
    intro i j hj
    have := X_le hr' hra' hk' i hj
    rw [X_zero] at this
    have := Int.emod_nonneg i (show (a : ℤ) ≠ 0 by omega)
    omega
  have hpos : ∀ i j : ℤ, 0 ≤ j → Pos (a : ℤ) r k j 0 (X (a : ℤ) r k j i) := by
    intro i j hj
    obtain ⟨t, ht⟩ := hsym i j
    refine ⟨hj, le_rfl, ?_, ?_⟩
    · have := (zz_bounds (a := a) (r := r) (k := k) j (X (a : ℤ) r k j i)).1
      have := ww_ge (a := a) (r := r) (k := k) j (X (a : ℤ) r k j i)
      omega
    · conv_rhs => rw [ht, X_lane]
      ring
  rw [Nat.count_eq_card_filter_range]
  symm
  refine Finset.card_bij (fun x _ => (X (a : ℤ) r k x.2 x.1).toNat) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hx ⊢
    obtain ⟨⟨⟨_, hi⟩, hj0, hj⟩, hRx⟩ := hx
    have h0 := hX0 i j hj0
    refine ⟨?_, j, ?_, ?_⟩
    · have h1 := X_le hr' hra' hk' i (show j + 1 ≤ a by omega)
      rw [X_succ hr' hra', hXa] at h1
      have h2 := (zz_bounds (a := a) (r := r) (k := k) j i).1
      have h3 := ww_ge (a := a) (r := r) (k := k) j i
      have h4 := Int.emod_lt_of_pos i ha
      have h5 : (a : ℤ) * 1 ≤ a * (zz (a : ℤ) r k j i + ww (a : ℤ) r k j i) :=
        mul_le_mul_of_nonneg_left (by omega) ha.le
      omega
    · rw [Int.toNat_of_nonneg h0]; exact hpos i j hj0
    · obtain ⟨t, ht⟩ := hsym i j
      rw [Int.toNat_of_nonneg h0, ht, hR]; exact hRx
  · rintro ⟨i, j⟩ hx ⟨i', j'⟩ hx' h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx hx' h
    have h1 : X (a : ℤ) r k j i = X (a : ℤ) r k j' i' := by
      have := hX0 i j hx.1.2.1; have := hX0 i' j' hx'.1.2.1; omega
    have p := hpos i j hx.1.2.1
    have p' := hpos i' j' hx'.1.2.1
    rw [← h1] at p'
    obtain rfl := (pos_unique hr' hra' hk' p p').1
    obtain ⟨t, ht⟩ := hsym i j
    obtain ⟨t', ht'⟩ := hsym i' j
    have h2 : i % a = i' % a := emod_shift _ _ (t' - t) (by linarith)
    rw [Int.emod_eq_of_lt hx.1.1.1 hx.1.1.2, Int.emod_eq_of_lt hx'.1.1.1 hx'.1.1.2] at h2
    rw [h2]
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hn, j, p, hRn⟩ := hn
    have e := Int.emod_add_mul_ediv (n : ℤ) a
    have h4 : X (a : ℤ) r k j n = n := by have := p.2.2.2; omega
    have h5 : X (a : ℤ) r k j ((n : ℤ) % a) = n := by
      rw [← h4]; conv_rhs => rw [← e, X_lane]
      rw [h4]
    refine ⟨((n : ℤ) % a, j), ?_, by simp only [h5]; omega⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    refine ⟨⟨⟨Int.emod_nonneg _ ha.ne', Int.emod_lt_of_pos _ ha⟩, p.1, ?_⟩, ?_⟩
    · by_contra hj
      have h1 := X_le hr' hra' hk' n (not_lt.1 hj)
      rw [hXa, h4] at h1
      have := Int.emod_nonneg (n : ℤ) ha.ne'
      omega
    · rw [← e, hR] at hRn; exact hRn

/-- The shear `(i, j) ↦ (i - 2jr, i - jr)` permutes the residue square. -/
lemma card_special (hr : 0 < r) (hra : r < a) (hc : Nat.Coprime a r) :
    ((Finset.Ico (0 : ℤ) a ×ˢ Finset.Ico (0 : ℤ) a).filter fun x =>
      al (a : ℤ) r x.2 x.1 < r ∧ be (a : ℤ) r x.2 x.1 < r).card = r ^ 2 := by
  classical
  have ha : (0 : ℤ) < a := by omega
  set B := Finset.Ico (0 : ℤ) a ×ˢ Finset.Ico (0 : ℤ) a with hB
  let f : ℤ × ℤ → ℤ × ℤ := fun x => (al (a : ℤ) r x.2 x.1, be (a : ℤ) r x.2 x.1)
  have hmaps : ∀ x ∈ B, f x ∈ B := by
    intro x _
    simp only [hB, f, al, be, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨Int.emod_nonneg _ ha.ne', Int.emod_lt_of_pos _ ha⟩,
      Int.emod_nonneg _ ha.ne', Int.emod_lt_of_pos _ ha⟩
  have hinj : Set.InjOn f B := by
    rintro ⟨i, j⟩ hx ⟨i', j'⟩ hx' h
    simp only [hB, Finset.mem_coe, Finset.mem_product, Finset.mem_Ico] at hx hx'
    simp only [f, al, be, Prod.mk.injEq] at h
    have h1 := Int.ModEq.dvd h.1
    have h2 := Int.ModEq.dvd h.2
    have h3 : (a : ℤ) ∣ (j' - j) * r := by
      have := dvd_sub h2 h1; ring_nf at this ⊢; exact this
    have h4 : (a : ℤ) ∣ j' - j := (Nat.isCoprime_iff_coprime.2 hc).dvd_of_dvd_mul_right h3
    have hj : j = j' := by
      have := (Int.emod_emod_of_dvd j (dvd_refl (a : ℤ)))
      have h5 : j % a = j' % a := (Int.modEq_iff_dvd.2 h4)
      rwa [Int.emod_eq_of_lt hx.2.1 hx.2.2, Int.emod_eq_of_lt hx'.2.1 hx'.2.2] at h5
    subst hj
    have h5 : i % a = i' % a := Int.modEq_iff_dvd.2 (by ring_nf at h2 ⊢; exact h2)
    rw [Int.emod_eq_of_lt hx.1.1 hx.1.2, Int.emod_eq_of_lt hx'.1.1 hx'.1.2] at h5
    rw [h5]
  have hsurj : B.image f = B :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hmaps) (Finset.card_image_of_injOn hinj).ge
  have himg : (B.filter fun x => al (a : ℤ) r x.2 x.1 < r ∧ be (a : ℤ) r x.2 x.1 < r).image f =
      Finset.Ico (0 : ℤ) r ×ˢ Finset.Ico (0 : ℤ) r := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    constructor
    · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩
      have := hmaps x hx
      simp only [hB, Finset.mem_product, Finset.mem_Ico] at this
      exact ⟨⟨this.1.1, h1⟩, this.2.1, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have hy : y ∈ B.image f := by
        rw [hsurj]; simp only [hB, Finset.mem_product, Finset.mem_Ico]; omega
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨x, ⟨hx, h2, h4⟩, rfl⟩
  rw [← Finset.card_image_of_injOn (hinj.mono (by
    intro x hx; exact Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1)), himg]
  simp [sq]

lemma inc_shift {g : ℕ → ℕ} {p N s n : ℕ} (h : ∀ n ≥ N, g (n + p) = g n + s)
    (hn : N + (2 * k * a + r + a) ≤ n) : Inc a r k g (p + n) ↔ Inc a r k g n := by
  rw [Inc, Inc, add_comm p n, h n (by omega)]
  generalize 2 * k * a + r = C at *
  rw [show n + p - C = n - C + p by omega, show n + p - (C + a) = n - (C + a) + p by omega,
    h _ (by omega), h _ (by omega)]
  omega

lemma st_shift {g : ℕ → ℕ} {p N s n : ℕ} (h : ∀ n ≥ N, g (n + p) = g n + s)
    (hn : N + (2 * k * a + r + 2 * a) ≤ n) : St a r k g (p + n) ↔ St a r k g n := by
  rw [St, St, inc_shift h (by omega), show p + n - a = p + (n - a) by omega, inc_shift h (by omega)]

lemma sp_shift {g : ℕ → ℕ} {p N s n : ℕ} (h : ∀ n ≥ N, g (n + p) = g n + s)
    (hn : N + (2 * k * a + r + 2 * a) ≤ n) : Sp a r k g (p + n) ↔ Sp a r k g n := by
  rw [Sp, Sp, st_shift h hn, show p + n + 2 * k * a = p + (n + 2 * k * a) by ring,
    show p + n + (2 * k + 1) * a = p + (n + (2 * k + 1) * a) by ring,
    inc_shift h (by omega), inc_shift h (by omega)]

/-- A predicate with periods `P` and `p` has `P ∣ p * (number of hits below P)`. -/
lemma dvd_of_periods (T : ℕ → Prop) [DecidablePred T] {p P : ℕ} (h1 : ∀ n, T (p + n) ↔ T n)
    (h2 : ∀ n, T (P + n) ↔ T n) : P ∣ p * Nat.count T P := by
  rw [← count_mul T h2, mul_comm, count_mul T h1]; exact dvd_mul_right _ _

/-- Every eventual arithmetic period is a multiple of `PP`. -/
theorem PP_dvd (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) (hc : Nat.Coprime a r) {p N s : ℕ}
    (h : ∀ n ≥ N, G a r k (n + p) = G a r k n + s) : PP a r k ∣ p := by
  classical
  have hP : 0 < PP a r k := Nat.mul_pos (by omega) (by omega)
  set K := N + (2 * k * a + r + 2 * a) with hK
  have hL : K ≤ K * PP a r k := Nat.le_mul_of_pos_right _ hP
  have hG : ∀ n ≥ 0, G a r k (n + PP a r k) = G a r k n + Nat.count (A a r k) (PP a r k) :=
    fun n _ => G_period hr hra hk n
  have e1 : (fun n => St a r k (G a r k) (K * PP a r k + n)) =
      fun n : ℕ => ∃ j, Pos (a : ℤ) r k j 0 n ∧ True := by
    funext n
    obtain ⟨j, t, q⟩ := exists_pos (a := a) (r := r) (k := k) (by omega) (by omega) (by omega)
      (show (0 : ℤ) ≤ n by positivity)
    rw [st_iff hr hra hk (by omega) (pos_period_mul (by omega) q K)]
    refine propext ⟨?_, ?_⟩
    · rintro rfl; exact ⟨j, q, trivial⟩
    · rintro ⟨j', q', _⟩; exact (pos_unique (by omega) (by omega) (by omega) q q').2
  have e2 : (fun n => Sp a r k (G a r k) (K * PP a r k + n)) =
      fun n : ℕ => ∃ j, Pos (a : ℤ) r k j 0 n ∧ (al (a : ℤ) r j n < r ∧ be (a : ℤ) r j n < r) := by
    funext n
    obtain ⟨j, t, q⟩ := exists_pos (a := a) (r := r) (k := k) (by omega) (by omega) (by omega)
      (show (0 : ℤ) ≤ n by positivity)
    have e : ((K * PP a r k + n : ℕ) : ℤ) = n + a * (K * QQ (a : ℤ) r k) := by
      push_cast [PP_cast]; ring
    rw [sp_iff hr hra hk (by omega) (pos_period_mul (by omega) q K), e, al_lane, be_lane,
      al_mul (by omega), be_mul (by omega)]
    refine propext ⟨?_, ?_⟩
    · rintro ⟨rfl, h'⟩; exact ⟨j, q, h'⟩
    · rintro ⟨j', q', h'⟩
      obtain ⟨rfl, rfl⟩ := pos_unique (by omega) (by omega) (by omega) q q'
      exact ⟨rfl, h'⟩
  have d1 := dvd_of_periods (fun n => St a r k (G a r k) (K * PP a r k + n)) (p := p) (P := PP a r k)
    (fun n => by
      rw [show K * PP a r k + (p + n) = p + (K * PP a r k + n) by ring]; exact st_shift h (by omega))
    (fun n => by
      rw [show K * PP a r k + (PP a r k + n) = PP a r k + (K * PP a r k + n) by ring]
      exact st_shift hG (by omega))
  have d2 := dvd_of_periods (fun n => Sp a r k (G a r k) (K * PP a r k + n)) (p := p) (P := PP a r k)
    (fun n => by
      rw [show K * PP a r k + (p + n) = p + (K * PP a r k + n) by ring]; exact sp_shift h (by omega))
    (fun n => by
      rw [show K * PP a r k + (PP a r k + n) = PP a r k + (K * PP a r k + n) by ring]
      exact sp_shift hG (by omega))
  simp only [e1] at d1
  simp only [e2] at d2
  rw [count_starts hr hra hk (fun _ _ => True) (by simp)] at d1
  rw [count_starts hr hra hk (fun n j => al (a : ℤ) r j n < r ∧ be (a : ℤ) r j n < r)
    (fun j n t => by rw [al_lane, be_lane])] at d2
  replace d2 : PP a r k ∣ p * r ^ 2 := by
    rw [← card_special hr hra hc]; convert d2
  have hB : ((Finset.Ico (0 : ℤ) a ×ˢ Finset.Ico (0 : ℤ) a).filter fun _ => True).card = a ^ 2 := by
    simp [sq]
  replace d1 : PP a r k ∣ p * a ^ 2 := by rw [← hB]; convert d1
  have := Nat.dvd_gcd d1 d2
  rwa [Nat.gcd_mul_left, (Nat.Coprime.pow 2 2 hc).gcd_eq_one, mul_one] at this

end Markers

/-- `p` is a period of the arithmetic periodic sequence `g`, with no preperiod: `g (n + p) = g n + s`, `s > 0`. -/
def IsPureArithPeriod (g : ℕ → ℕ) (p : ℕ) : Prop := 0 < p ∧ ∃ s, 0 < s ∧ ∀ n, g (n + p) = g n + s

/-- The same after a preperiod `N`, and with any saltus `s` allowed. -/
def IsEventualArithPeriod (g : ℕ → ℕ) (p : ℕ) : Prop := 0 < p ∧ ∃ N s, ∀ n ≥ N, g (n + p) = g n + s

/-- The excluded removals `{a, b, a+b, 2a+b}`. -/
def excluded (a b : ℕ) : Set ℕ := {a, b, a + b, 2 * a + b}

/-- `f' = ⌊(b+2a-1)/(2a)⌋ 4a² + 3a (b mod a)`. -/
def fPrime (a b : ℕ) : ℕ := (b + 2 * a - 1) / (2 * a) * (4 * a ^ 2) + 3 * a * (b % a)

/-- Multiplying every excluded removal by `d`. -/
lemma mexRule_scale {S : Set ℕ} {g : ℕ → ℕ} (h : MexRule S g) {d : ℕ} (hd : 0 < d) :
    MexRule ((d * ·) '' S) (fun n => d * g (n / d) + n % d) := by
  intro n
  have en := Nat.div_add_mod n d
  have ln := Nat.mod_lt n hd
  constructor
  · intro m hm hS e
    have em := Nat.div_add_mod m d
    have lm := Nat.mod_lt m hd
    simp only at e
    have h1 : g (m / d) = g (n / d) := by
      have := congrArg (· / d) e
      simpa [Nat.mul_add_div hd, Nat.div_eq_of_lt ln, Nat.div_eq_of_lt lm] using this
    have h2 : m % d = n % d := by rw [h1] at e; omega
    have h3 : m / d < n / d := by
      by_contra hc
      have := Nat.mul_le_mul_left d (not_lt.1 hc)
      omega
    refine (h (n / d)).1 (m / d) h3 (fun h4 => hS ⟨_, h4, ?_⟩) h1
    simp only
    rw [Nat.mul_sub]; omega
  · intro v hv
    simp only at hv ⊢
    have ev := Nat.div_add_mod v d
    have lv := Nat.mod_lt v hd
    rcases lt_or_ge (v / d) (g (n / d)) with hlt | hge
    · obtain ⟨q, h1, h2, h3⟩ := (h (n / d)).2 _ hlt
      have h4 := Nat.mul_le_mul_left d (show q + 1 ≤ n / d by omega)
      rw [mul_add, mul_one] at h4
      refine ⟨d * q + v % d, by omega, ?_, ?_⟩
      · rintro ⟨x, hx, e⟩
        simp only at e
        have h5 : d * (x + q) + v % d = d * (n / d) + n % d := by rw [mul_add]; omega
        have h6 : x + q = n / d := by
          have := congrArg (· / d) h5
          simpa [Nat.mul_add_div hd, Nat.div_eq_of_lt ln, Nat.div_eq_of_lt lv] using this
        exact h2 (by rwa [show n / d - q = x by omega])
      · rw [Nat.mul_add_div hd, Nat.div_eq_of_lt lv, add_zero, h3, Nat.mul_add_mod, Nat.mod_mod]
        exact ev
    · have h1 := Nat.mul_le_mul_left d hge
      have h2 : v / d = g (n / d) := by
        by_contra hne
        have := Nat.mul_le_mul_left d (show g (n / d) + 1 ≤ v / d by omega)
        rw [mul_add, mul_one] at this
        omega
      rw [h2] at ev
      refine ⟨d * (n / d) + v % d, by omega, ?_, ?_⟩
      · rintro ⟨x, hx, e⟩
        simp only at e
        have h3 : d * x < d := by omega
        have h4 : x = 0 := by
          by_contra h0
          have := Nat.mul_le_mul_left d (show 1 ≤ x by omega)
          omega
        subst h4; omega
      · rw [Nat.mul_add_div hd, Nat.div_eq_of_lt lv, add_zero, Nat.mul_add_mod, Nat.mod_mod]
        exact ev

/-- An eventual period of the scaled sequence is `d` times an eventual period of the original one. -/
lemma period_scale {g : ℕ → ℕ} {d p N s : ℕ} (hd : 0 < d)
    (h : ∀ n ≥ N, d * g ((n + p) / d) + (n + p) % d = d * g (n / d) + n % d + s)
    (hflat : ∀ M, ∃ m ≥ M, g (m + 1) ≠ g m + 1) :
    ∃ q s', p = d * q ∧ ∀ n ≥ N, g (n + q) = g n + s' := by
  have ep := Nat.div_add_mod p d
  have lp := Nat.mod_lt p hd
  set q := p / d
  set u := p % d
  have h0 : ∀ m ≥ N, d * g (m + q) + u = d * g m + s := by
    intro m hm
    have := h (d * m) (hm.trans (Nat.le_mul_of_pos_left _ hd))
    rw [show d * m + p = d * (m + q) + u by rw [mul_add]; omega, Nat.mul_add_div hd, Nat.mul_add_mod,
      Nat.div_eq_of_lt lp, Nat.mod_eq_of_lt lp, Nat.mul_div_cancel_left _ hd, Nat.mul_mod_right] at this
    simpa using this
  have hu : u = 0 := by
    by_contra hu
    obtain ⟨m, hm, hne⟩ := hflat (N + q)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (show q ≤ m by omega)
    have h1 := h0 m' (by omega)
    have h2 := h (d * m' + (d - u)) (le_trans (show N ≤ m' by omega)
      ((Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_right _ _)))
    rw [show d * m' + (d - u) + p = d * (m' + q + 1) by rw [mul_add, mul_add]; omega,
      Nat.mul_div_cancel_left _ hd, Nat.mul_mod_right, Nat.mul_add_div hd, Nat.mul_add_mod,
      Nat.div_eq_of_lt (show d - u < d by omega), Nat.mod_eq_of_lt (show d - u < d by omega),
      add_zero, add_zero] at h2
    apply hne
    have h3 : d * g (m' + q + 1) = d * (g (m' + q) + 1) := by rw [mul_add]; omega
    exact Nat.eq_of_mul_eq_mul_left hd h3
  refine ⟨q, g (N + q) - g N, by omega, ?_⟩
  intro n hn
  have h1 := h0 n hn
  have h2 := h0 N le_rfl
  rw [hu] at h1 h2
  have h3 : d * (g (n + q) + g N) = d * (g n + g (N + q)) := by rw [mul_add, mul_add]; omega
  have h4 := Nat.eq_of_mul_eq_mul_left hd h3
  have h5 : g N ≤ g (N + q) ∨ g (N + q) < g N := le_or_gt _ _
  rcases h5 with h5 | h5
  · omega
  · have := Nat.mul_lt_mul_of_pos_left h5 hd
    omega

lemma G_flat {a r k : ℕ} (hr : 0 < r) (hra : r < a) (hk : 2 ≤ k) (M : ℕ) :
    ∃ m ≥ M, G a r k (m + 1) ≠ G a r k m + 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have hstep : ∀ i, G a r k (M + i) = G a r k M + i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [← add_assoc, hcon _ (by omega), ih]; ring
  obtain ⟨o, _, hA, _⟩ := exists_own_nat hr hra hk 0
  have hP : 0 < PP a r k := Nat.mul_pos (by omega) (by omega)
  have hAM : ∀ i, A a r k (i * PP a r k + o) := by
    intro i
    induction i with
    | zero => simpa using hA
    | succ i ih =>
      rw [show (i + 1) * PP a r k + o = PP a r k + (i * PP a r k + o) by ring, anc_period hr hra hk]
      exact ih
  have h1 := hAM M
  set m := M * PP a r k + o with hm
  have hmM : M ≤ m := (Nat.le_mul_of_pos_right _ hP).trans (Nat.le_add_right _ _)
  have h2 := (anc_own_c (by omega) (by omega) (by omega) h1).1
  rw [show ((m : ℕ) : ℤ) + cc (a : ℤ) r k = ((m + (2 * k * a + r) : ℕ) : ℤ) by
    simp only [cc]; push_cast; ring] at h2
  have h3 : G a r k (m + (2 * k * a + r)) = G a r k m := by
    rw [G_eq hr hra hk h2, G_eq hr hra hk (anc_own h1)]
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hmM
  rw [hi, add_assoc, hstep, hstep] at h3
  omega

/-- The data behind a pair `(a, b)` of the conjecture. -/
lemma params {a b m : ℕ} (hm : 1 ≤ m) (h1 : (2 * m + 1) * a < b) (h2 : b < (2 * m + 2) * a) :
    ∃ d a' r k, 0 < d ∧ 0 < r ∧ r < a' ∧ 2 ≤ k ∧ Nat.Coprime a' r ∧
      excluded a b = (d * ·) '' {a', (2 * k - 1) * a' + r, a' + ((2 * k - 1) * a' + r),
        2 * a' + ((2 * k - 1) * a' + r)} ∧
      fPrime a b / Nat.gcd a b = d * PP a' r k := by
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at h2
    · exact h
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, b = (2 * m + 1) * a + r₀ := Nat.exists_eq_add_of_le h1.le
  have hr₀a : r₀ < a := by nlinarith
  have hd : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
  have hgr : Nat.gcd a b = Nat.gcd a r₀ := by rw [hr₀, Nat.gcd_mul_right_add_right]
  obtain ⟨a', ha'⟩ : Nat.gcd a b ∣ a := Nat.gcd_dvd_left _ _
  obtain ⟨r, hr⟩ : Nat.gcd a b ∣ r₀ := hgr ▸ Nat.gcd_dvd_right _ _
  have hcop : Nat.Coprime a' r := by
    have h := Nat.gcd_mul_left (Nat.gcd a b) a' r
    rw [← ha', ← hr, ← hgr] at h
    exact Nat.eq_of_mul_eq_mul_left hd (by rw [mul_one]; exact h.symm)
  generalize Nat.gcd a b = d at *
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hr; omega)
  have hra : r < a' := by
    by_contra hc
    have := Nat.mul_le_mul_left d (not_lt.1 hc)
    omega
  have hb : b = d * ((2 * (m + 1) - 1) * a' + r) := by
    rw [hr₀, ha', hr, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; ring
  refine ⟨d, a', r, m + 1, hd, hr0, hra, by omega, hcop, ?_, ?_⟩
  · simp only [excluded, Set.image_insert_eq, Set.image_singleton]
    have e1 : d * (a' + ((2 * (m + 1) - 1) * a' + r)) = a + b := by rw [mul_add, ← hb, ← ha']
    have e2 : d * (2 * a' + ((2 * (m + 1) - 1) * a' + r)) = 2 * a + b := by
      rw [mul_add, ← hb, ha']; ring
    rw [e1, e2, ← hb, ← ha']
  · have hq : (b + 2 * a - 1) / (2 * a) = m + 1 := by
      rw [Nat.div_eq_iff (by omega)]
      have e1 : (m + 1) * (2 * a) = 2 * m * a + 2 * a := by ring
      have e2 : (2 * m + 1) * a = 2 * m * a + a := by ring
      have e3 : (2 * m + 2) * a = 2 * m * a + 2 * a := by ring
      omega
    have hmod : b % a = r₀ := by
      rw [hr₀, Nat.mul_add_mod', Nat.mod_eq_of_lt hr₀a]
    rw [fPrime, hq, hmod]
    apply Nat.div_eq_of_eq_mul_right hd
    rw [PP]
    nth_rewrite 1 [ha']
    nth_rewrite 1 [ha']
    rw [hr]; ring

/-- **Conjecture A.10** (Suetsugu and Abuku 2019, Conjecture 3), for `m ≥ 1`: if `(2m+1)a < b < (2m+2)a`, the
nim-values of all-but nim with excluded removals `{a, b, a+b, 2a+b}` are purely arithmetic periodic with period
`f'/gcd(a,b)`, and no smaller number is a period, even after a preperiod. -/
theorem conjecture_A10 (a b m : ℕ) (hm : 1 ≤ m) (h1 : (2 * m + 1) * a < b) (h2 : b < (2 * m + 2) * a) :
    IsPureArithPeriod (nimValue (excluded a b)) (fPrime a b / Nat.gcd a b) ∧
      IsLeast {p | IsEventualArithPeriod (nimValue (excluded a b)) p} (fPrime a b / Nat.gcd a b) := by
  classical
  obtain ⟨d, a', r, k, hd, hr, hra, hk, hc, hS, hP⟩ := params hm h1 h2
  have hb : (2 * k - 1) * a' + r + a' = 2 * k * a' + r := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 2 * (2 + k') - 1 = 2 * k' + 3 by omega]; ring
  have hG := mexRule_scale (mexRule_G hr hra hk hb) hd
  rw [hP, hS, (nimValue_mexRule _).eq hG]
  have hPP : 0 < PP a' r k := Nat.mul_pos (by omega) (by omega)
  have hs := saltus_pos hr hra hk
  set s := Nat.count (A a' r k) (PP a' r k)
  have hper : ∀ n, d * G a' r k ((n + d * PP a' r k) / d) + (n + d * PP a' r k) % d =
      d * G a' r k (n / d) + n % d + d * s := by
    intro n
    rw [Nat.add_mul_div_left _ _ hd, Nat.add_mul_mod_self_left, G_period hr hra hk]; ring
  refine ⟨⟨Nat.mul_pos hd hPP, d * s, Nat.mul_pos hd hs, hper⟩,
    ⟨Nat.mul_pos hd hPP, 0, d * s, fun n _ => hper n⟩, ?_⟩
  rintro p ⟨hp, N, s', h⟩
  obtain ⟨q, s'', rfl, hq⟩ := period_scale hd h (G_flat hr hra hk)
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  exact Nat.mul_le_mul_left d (Nat.le_of_dvd hq0 (PP_dvd hr hra hk hc hq))

/-- Two sequences that satisfy the mex rule below `B` agree below `B`. -/
lemma nimValue_eq_of_list {S : Set ℕ} [DecidablePred (· ∈ S)] (L : List ℕ)
    (h : ∀ n < L.length, (∀ m < n, n - m ∉ S → L.getD m 0 ≠ L.getD n 0) ∧
      ∀ v < L.getD n 0, ∃ m < n, n - m ∉ S ∧ L.getD m 0 = v) :
    ∀ n < L.length, nimValue S n = L.getD n 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hM := nimValue_mexRule S n
    rcases lt_trichotomy (nimValue S n) (L.getD n 0) with hlt | heq | hlt
    · obtain ⟨m, hm, hS, e⟩ := (h n hn).2 _ hlt
      exact absurd ((ih m hm (by omega)).trans e) (hM.1 m hm hS)
    · exact heq
    · obtain ⟨m, hm, hS, e⟩ := hM.2 _ hlt
      exact absurd ((ih m hm (by omega)).symm.trans e) ((h n hn).1 m hm hS)

instance (a b : ℕ) : DecidablePred (· ∈ excluded a b) := fun n =>
  decidable_of_iff (n = a ∨ n = b ∨ n = a + b ∨ n = 2 * a + b) (by simp [excluded])

/-- The survey also allows `m = 0`. That case is false: for `(a, b) = (2, 3)` the formula gives `22`, which is not a
pure arithmetic period of the nim-values for the excluded set `{2, 3, 5, 7}`. -/
theorem printed_m_zero_false :
    ¬ ∀ a b m : ℕ, (2 * m + 1) * a < b → b < (2 * m + 2) * a →
      IsPureArithPeriod (nimValue (excluded a b)) (fPrime a b / Nat.gcd a b) := by
  intro h
  obtain ⟨_, s, _, hs⟩ := h 2 3 0 (by norm_num) (by norm_num)
  have hL := nimValue_eq_of_list (S := excluded 2 3)
    [0, 1, 0, 1, 2, 0, 1, 0, 1, 2, 3, 2, 3, 4, 5, 3, 4, 3, 4, 5, 6, 5, 6, 7, 8] (by decide)
  have h22 : fPrime 2 3 / Nat.gcd 2 3 = 22 := by decide
  rw [h22] at hs
  have h0 := hs 0
  have h2 := hs 2
  rw [hL _ (by decide), hL _ (by decide)] at h0 h2
  simp at h0 h2
  omega

end AllButNimPeriod

#print axioms AllButNimPeriod.conjecture_A10
#print axioms AllButNimPeriod.printed_m_zero_false
