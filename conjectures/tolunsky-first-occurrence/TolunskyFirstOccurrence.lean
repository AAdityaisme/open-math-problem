-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
OEIS A361172 (Neal Gersh Tolunsky, 2023): "a(n) is the smallest positive number not among the terms
between a(n-1) and the previous most recent occurrence of a(n-1) inclusive; if a(n-1) is a first
occurrence, set a(n)=1; a(1)=1."
Comment proved here: "The index of first occurrences appears to be A060432 (partial sums of A002024)."
Indices start at 1; `a 0 = 0` is a placeholder outside the sequence.
-/
import Mathlib

namespace TolunskyFirstOccurrence

open Classical in
/-- A361172, by its definition: `p` is the most recent earlier index with the same value as `n + 1`. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if ∃ p, ∃ _ : 1 ≤ p ∧ p < n + 1, a p = a (n + 1) then
      sInf {v | 1 ≤ v ∧ ∃ p, ∃ _ : 1 ≤ p ∧ p < n + 1, a p = a (n + 1) ∧
        (∀ m, ∀ _ : p < m ∧ m < n + 1, a m ≠ a (n + 1)) ∧
        ∀ i, ∀ _ : p ≤ i ∧ i ≤ n + 1, a i ≠ v}
    else 1
decreasing_by all_goals omega

/-- `n` is the index of a first occurrence in A361172. -/
def IsFirstOccurrence (n : ℕ) : Prop := 1 ≤ n ∧ ∀ m, 1 ≤ m → m < n → a m ≠ a n

/-- A002024: `floor(sqrt(2n) + 1/2)` ("k appears k times"). -/
noncomputable def A002024 (n : ℕ) : ℕ := ⌊√(2 * n : ℝ) + 1 / 2⌋₊

/-- A060432: partial sums of A002024. -/
noncomputable def A060432 (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, A002024 k

theorem a_one : a 1 = 1 := by simp [a]

theorem a_first {n : ℕ} (h : IsFirstOccurrence n) : a (n + 1) = 1 := by
  obtain ⟨h1, h⟩ := h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rw [a, ite_eq_right]
  rintro ⟨p, hp, e⟩
  exact h p hp.1 hp.2 e

theorem a_repeat {n p w : ℕ} (hp : 1 ≤ p) (hpn : p < n) (e : a p = a n)
    (hb : ∀ m, p < m → m < n → a m ≠ a n)
    (hw : IsLeast {v | 1 ≤ v ∧ ∀ i, p ≤ i → i ≤ n → a i ≠ v} w) : a (n + 1) = w := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  rw [a, ite_eq_left ⟨p, ⟨hp, hpn⟩, e⟩, ← hw.csInf_eq]
  congr 1
  ext v
  constructor
  · rintro ⟨h1, q, hq, eq, hqb, h⟩
    have : q = p := by
      rcases lt_trichotomy q p with h' | h' | h'
      · exact absurd e (hqb p ⟨h', hpn⟩)
      · exact h'
      · exact absurd eq (hb q h' hq.2)
    subst this
    exact ⟨h1, fun i h2 h3 => h i ⟨h2, h3⟩⟩
  · rintro ⟨h1, h⟩
    exact ⟨h1, p, ⟨hp, hpn⟩, e, fun m hm => hb m hm.1 hm.2, fun i hi => h i hi.1 hi.2⟩

/-- Triangular offsets: group `j` is `{T j + 1, …, T j + j}`. -/
def T : ℕ → ℕ
  | 0 => 0
  | j + 1 => T j + j

theorem two_T (j : ℕ) : 2 * T j + j = j * j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [T]; nlinarith

theorem T_mono {i j : ℕ} (h : i ≤ j) : T i ≤ T j :=
  monotone_nat_of_le_succ (fun j => Nat.le_add_right (T j) j) h

theorem le_A002024 {j r : ℕ} (hj : 1 ≤ j) : j ≤ A002024 r ↔ T j < r := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have ht : 2 * (T j : ℝ) + j = j * j := by exact_mod_cast two_T j
  rw [A002024, Nat.le_floor_iff (by positivity), ← sub_le_iff_le_add,
    Real.le_sqrt' (by linarith)]
  constructor
  · intro h
    have : (T j : ℝ) < r := by nlinarith
    exact_mod_cast this
  · intro h
    have : (T j : ℝ) + 1 ≤ r := by exact_mod_cast h
    nlinarith

theorem A060432_succ (r : ℕ) : A060432 (r + 1) = A060432 r + A002024 (r + 1) :=
  Finset.sum_Icc_succ_top (by omega) _

theorem A060432_mono {i j : ℕ} (h : i ≤ j) : A060432 i ≤ A060432 j :=
  monotone_nat_of_le_succ (fun r => by rw [A060432_succ]; omega) h

/-- Index of the `j`-th entry of row `r + 1`. -/
noncomputable def pos (r j : ℕ) : ℕ := A060432 r + j

theorem pos_lt_of_row {r r' j j' : ℕ} (h : r' < r) (hj : 1 ≤ j) (hj' : 1 ≤ j')
    (hT : T j' < r' + 1) : pos r' j' < pos r j := by
  have h1 := (le_A002024 hj').2 hT
  have h2 := A060432_succ r'
  have h3 := A060432_mono (show r' + 1 ≤ r by omega)
  simp only [pos]
  omega

theorem exists_pos {n : ℕ} (hn : 1 ≤ n) : ∃ r j, 1 ≤ j ∧ T j < r + 1 ∧ n = pos r j := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, 1, le_rfl, by simp [T], by simp [pos, A060432]⟩
  | succ n hn ih =>
    obtain ⟨r, j, hj, hT, rfl⟩ := ih
    by_cases h : T (j + 1) < r + 1
    · exact ⟨r, j + 1, by omega, h, by simp [pos]; omega⟩
    · refine ⟨r + 1, 1, le_rfl, by simp [T], ?_⟩
      have h1 := (le_A002024 hj).2 hT
      have h2 := mt (le_A002024 (show 1 ≤ j + 1 by omega)).1 h
      have h3 := A060432_succ r
      simp only [pos]
      omega

/-- `v` is the member of group `j` congruent to the row number `r + 1` modulo `j`. -/
def Entry (r j v : ℕ) : Prop := T j < v ∧ v ≤ T j + j ∧ v ≤ r + 1 ∧ j ∣ r + 1 - v

theorem exists_entry {r j : ℕ} (hj : 1 ≤ j) (hT : T j < r + 1) : ∃ v, Entry r j v := by
  have h1 := Nat.mod_lt (r - T j) hj
  have h2 := Nat.div_add_mod (r - T j) j
  have h3 := Nat.mod_le (r - T j) j
  exact ⟨T j + 1 + (r - T j) % j, by omega, by omega, by omega, (r - T j) / j, by omega⟩

theorem group_unique {i j v : ℕ} (h1 : T i < v) (h2 : v ≤ T i + i) (h3 : T j < v)
    (h4 : v ≤ T j + j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have := T_mono (show i + 1 ≤ j from h); simp only [T] at this; omega
  · exact h
  · have := T_mono (show j + 1 ≤ i from h); simp only [T] at this; omega

/-- Within one column, rows holding the same entry differ by a multiple of `j`. -/
theorem row_eq {r r' j v : ℕ} (h : Entry r j v) (h' : Entry r' j v) (hr : r' ≤ r)
    (hlt : r < r' + j) : r' = r := by
  obtain ⟨-, -, h3, h4⟩ := h
  obtain ⟨-, -, h3', h4'⟩ := h'
  have := Nat.dvd_sub h4 h4'
  have := Nat.eq_zero_of_dvd_of_lt this (by omega)
  omega

theorem exists_group {v : ℕ} (hv : 1 ≤ v) : ∃ j, 1 ≤ j ∧ T j < v ∧ v ≤ T j + j := by
  induction v, hv using Nat.le_induction with
  | base => exact ⟨1, by simp [T]⟩
  | succ v hv ih =>
    obtain ⟨j, h1, h2, h3⟩ := ih
    by_cases h : v + 1 ≤ T j + j
    · exact ⟨j, h1, by omega, h⟩
    · exact ⟨j + 1, by omega, by simp only [T]; omega, by simp only [T]; omega⟩

/-- The value in column `j` of row `r + 1` is the entry of group `j`. -/
theorem a_pos : ∀ n r j v, n = pos r j → 1 ≤ j → T j < r + 1 → Entry r j v → a n = v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro r j v hn hj hT hv
  have known : ∀ m, 1 ≤ m → m < n →
      ∃ r' j' w, m = pos r' j' ∧ 1 ≤ j' ∧ T j' < r' + 1 ∧ Entry r' j' w ∧ a m = w := by
    intro m h1 h2
    obtain ⟨r', j', h3, h4, h5⟩ := exists_pos h1
    obtain ⟨w, hw⟩ := exists_entry h3 h4
    exact ⟨r', j', w, h5, h3, h4, hw, ih m h2 r' j' w h5 h3 h4 hw⟩
  obtain rfl | ⟨i, hi, rfl⟩ : j = 1 ∨ ∃ i, 1 ≤ i ∧ j = i + 1 := by
    rcases Nat.lt_or_ge 1 j with h | h
    · exact .inr ⟨j - 1, by omega, by omega⟩
    · exact .inl (by omega)
  · have hv1 : v = 1 := by have := hv.1; have := hv.2.1; simp [T] at *; omega
    subst hv1
    rcases r with _ | r
    · rw [hn]; simpa [pos, A060432] using a_one
    obtain ⟨l, hl, hl1, hl2⟩ := exists_group (show 1 ≤ r + 1 by omega)
    have hL : A002024 (r + 1) = l := by
      have h1 := (le_A002024 hl).2 hl1
      have h2 := mt (le_A002024 (r := r + 1) (show 1 ≤ l + 1 by omega)).1
        (by simp only [T]; omega)
      omega
    have hn' : n = pos r l + 1 := by rw [hn, pos, A060432_succ, hL, pos]
    have hval : a (pos r l) = r + 1 :=
      ih _ (by omega) r l _ rfl hl hl1 ⟨hl1, hl2, le_rfl, by simp⟩
    rw [hn']
    refine a_first ⟨by simp only [pos]; omega, fun m h1 h2 => ?_⟩
    obtain ⟨r', j', w, rfl, h3, h4, h5, h6⟩ := known m h1 (by omega)
    rw [hval, h6]
    rintro rfl
    have hj' : j' = l := group_unique h5.1 h5.2.1 hl1 hl2
    subst hj'
    have : r' = r ∨ r < r' := by have := h5.2.2.1; omega
    rcases this with rfl | h
    · exact lt_irrefl _ h2
    · exact lt_asymm h2 (pos_lt_of_row h hl hl hl1)
  · have hTi : T i + i < r + 1 := hT
    have hn' : n = pos r i + 1 := by rw [hn]; simp only [pos]; omega
    obtain ⟨x, hx⟩ := exists_entry hi (show T i < r + 1 by omega)
    have hax : a (pos r i) = x := ih _ (by omega) r i x rfl hi (by omega) hx
    have hx' : Entry (r - i) i x := by
      obtain ⟨h1, h2, h3, c, hc⟩ := hx
      have hc0 : c ≠ 0 := by rintro rfl; omega
      obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
      rw [Nat.mul_succ] at hc
      exact ⟨h1, h2, by omega, c, by omega⟩
    have hplt : pos (r - i) i < pos r i := pos_lt_of_row (by omega) hi hi (by omega)
    have hap : a (pos (r - i) i) = x := ih _ (by omega) (r - i) i x rfl hi (by omega) hx'
    have window : ∀ r' j', 1 ≤ j' → T j' < r' + 1 → pos (r - i) i ≤ pos r' j' →
        pos r' j' ≤ pos r i → r - i ≤ r' ∧ r' ≤ r := by
      intro r' j' h1 h2 h3 h4
      constructor
      · by_contra h
        exact absurd (pos_lt_of_row (show r' < r - i by omega) hi h1 h2) (by omega)
      · by_contra h
        exact absurd (pos_lt_of_row (show r < r' by omega) h1 hi (by omega)) (by omega)
    rw [hn']
    refine a_repeat (p := pos (r - i) i) (by simp only [pos]; omega) hplt (by rw [hap, hax]) ?_ ?_
    · intro m h1 h2
      obtain ⟨r', j', w, rfl, h3, h4, h5, h6⟩ := known m (by omega) (by omega)
      rw [hax, h6]
      rintro rfl
      obtain rfl : j' = i := group_unique h5.1 h5.2.1 hx.1 hx.2.1
      obtain ⟨h7, h8⟩ := window r' j' h3 h4 h1.le h2.le
      rcases Nat.lt_or_ge r (r' + j') with h | h
      · obtain rfl := row_eq hx h5 h8 h
        exact lt_irrefl _ h2
      · obtain rfl : r' = r - j' := by omega
        exact lt_irrefl _ h1
    · refine ⟨⟨by have := hv.1; omega, ?_⟩, ?_⟩
      · intro m h1 h2
        obtain ⟨r', j', w, rfl, h3, h4, h5, h6⟩ := known m (by simp only [pos] at h1; omega) (by omega)
        rw [h6]
        rintro rfl
        obtain rfl : j' = i + 1 := group_unique h5.1 h5.2.1 hv.1 hv.2.1
        obtain ⟨h7, h8⟩ := window r' _ h3 h4 h1 h2
        obtain rfl := row_eq hv h5 h8 (by omega)
        simp only [pos] at h2
        omega
      · rintro u ⟨hu1, hu⟩
        by_contra hlt
        rw [not_le] at hlt
        obtain ⟨j', h1, h2, h3⟩ := exists_group hu1
        have hv2 := hv.2.1
        have hv3 := hv.2.2.1
        have hj' : j' ≤ i + 1 := by
          by_contra h
          have := T_mono (show i + 1 + 1 ≤ j' by omega)
          simp only [T] at this hv2
          omega
        rcases Nat.lt_or_ge i j' with h | h
        · obtain rfl : j' = i + 1 := by omega
          have hv1 := hv.1
          have hp : pos (r - (v - u)) (i + 1) < pos r i :=
            pos_lt_of_row (by omega) hi h1 (by omega)
          refine hu (pos (r - (v - u)) (i + 1)) ?_ hp.le
            (ih _ (by omega) _ _ u rfl h1 (by omega) ⟨h2, h3, by omega, ?_⟩)
          · have := A060432_mono (show r - i ≤ r - (v - u) by omega)
            simp only [pos]
            omega
          · have : r - (v - u) + 1 - u = r + 1 - v := by omega
            rw [this]
            exact hv.2.2.2
        · have h4 : T j' + j' ≤ T i + i := T_mono (show j' + 1 ≤ i + 1 by omega)
          have h5 := Nat.mod_lt (r + 1 - u) h1
          have h6 := Nat.div_add_mod (r + 1 - u) j'
          have h7 := Nat.mod_le (r + 1 - u) j'
          set d := (r + 1 - u) % j'
          have hle : pos (r - d) j' ≤ pos r i := by
            have := A060432_mono (show r - d ≤ r by omega)
            simp only [pos]
            omega
          refine hu (pos (r - d) j') ?_ hle
            (ih _ (by omega) _ _ u rfl h1 (by omega) ⟨h2, h3, by omega, (r + 1 - u) / j', ?_⟩)
          · exact (pos_lt_of_row (by omega) h1 hi (by omega)).le
          · exact (show r - d + 1 - u = j' * ((r + 1 - u) / j') by omega)

/-- Row `r + 1` ends at index `A060432 (r + 1)` with the value `r + 1`. -/
theorem a_A060432 (r : ℕ) : a (A060432 (r + 1)) = r + 1 := by
  obtain ⟨l, hl, hl1, hl2⟩ := exists_group (show 1 ≤ r + 1 by omega)
  have h1 := (le_A002024 hl).2 hl1
  have h2 := mt (le_A002024 (r := r + 1) (show 1 ≤ l + 1 by omega)).1 (by simp only [T]; omega)
  exact a_pos _ r l _ (by rw [A060432_succ, pos]; omega) hl hl1 ⟨hl1, hl2, le_rfl, by simp⟩

theorem A060432_strictMono : StrictMono fun k => A060432 (k + 1) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have := (le_A002024 (r := k + 1 + 1) le_rfl).2 (by simp [T])
  have := A060432_succ (k + 1)
  omega

theorem isFirstOccurrence_iff (n : ℕ) : IsFirstOccurrence n ↔ ∃ k, A060432 (k + 1) = n := by
  constructor
  · rintro ⟨h1, h⟩
    obtain ⟨r, j, hj, hT, hn⟩ := exists_pos h1
    obtain ⟨v, hv⟩ := exists_entry hj hT
    have hav := a_pos n r j v hn hj hT hv
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ v by have := hv.1; omega)
    have hk : A060432 (k + 1) ≤ n := by
      by_contra hlt
      have hkr : k ≤ r := by have := hv.2.2.1; omega
      rcases hkr.lt_or_eq with h' | rfl
      · have := A060432_mono (show k + 1 ≤ r by omega)
        simp only [pos] at hn
        omega
      · have h2 := mt (le_A002024 (r := k + 1) (show 1 ≤ j + 1 by omega)).1
          (by have := hv.2.1; simp only [T]; omega)
        have := A060432_succ k
        simp only [pos] at hn
        omega
    rcases hk.lt_or_eq with h' | h'
    · refine absurd ((a_A060432 k).trans hav.symm) (h _ ?_ h')
      have := A060432_succ k
      have := (le_A002024 (r := k + 1) le_rfl).2 (by simp [T])
      omega
    · exact ⟨k, h'⟩
  · rintro ⟨k, rfl⟩
    have hpos : 1 ≤ A060432 (k + 1) := by
      have := A060432_succ k
      have := (le_A002024 (r := k + 1) le_rfl).2 (by simp [T])
      omega
    refine ⟨hpos, fun m h1 h2 e => ?_⟩
    obtain ⟨r, j, hj, hT, hm⟩ := exists_pos h1
    obtain ⟨v, hv⟩ := exists_entry hj hT
    rw [a_A060432, a_pos m r j v hm hj hT hv] at e
    subst e
    have hkr : k ≤ r := by have := hv.2.2.1; omega
    rcases hkr.lt_or_eq with h' | rfl
    · have := A060432_mono (show k + 1 ≤ r by omega)
      simp only [pos] at hm
      omega
    · have h2' := mt (le_A002024 (r := k + 1) (show 1 ≤ j + 1 by omega)).1
        (by have := hv.2.1; simp only [T]; omega)
      have := A060432_succ k
      simp only [pos] at hm
      omega

/-- **Tolunsky's conjecture.** The `n`-th index of a first occurrence in A361172 is `A060432 n`
(`Nat.nth` counts from 0). -/
theorem tolunsky_A361172 (n : ℕ) (hn : 1 ≤ n) :
    Nat.nth IsFirstOccurrence (n - 1) = A060432 n := by
  have hr : Set.range (fun k => A060432 (k + 1)) = {m | IsFirstOccurrence m} :=
    Set.ext fun m => (isFirstOccurrence_iff m).symm
  have hinf : {m | IsFirstOccurrence m}.Infinite :=
    hr ▸ Set.infinite_range_of_injective A060432_strictMono.injective
  have := (StrictMono.range_inj_of_wellFoundedLT (Nat.nth_strictMono hinf) A060432_strictMono).1
    ((Nat.range_nth_of_infinite hinf).trans hr.symm)
  have := congrFun this (n - 1)
  simpa [Nat.sub_add_cancel hn] using this

/-- The first occurrences come in order: the value `n` first appears at index `A060432 n`. -/
theorem first_occurrence_value (n : ℕ) (hn : 1 ≤ n) :
    a (A060432 n) = n ∧ IsFirstOccurrence (A060432 n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨a_A060432 k, (isFirstOccurrence_iff _).2 ⟨k, rfl⟩⟩

end TolunskyFirstOccurrence

#print axioms TolunskyFirstOccurrence.tolunsky_A361172
#print axioms TolunskyFirstOccurrence.first_occurrence_value
