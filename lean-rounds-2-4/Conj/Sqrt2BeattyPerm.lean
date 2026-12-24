-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
OEIS A355506 (Ali Sada, 2022), conjecture of M. F. Hasler (comment of Jul 04 2022):
"It seems that all the odd numbers occur in order at indices A184119 and the even numbers
occur in order at indices A136119, except for the initial 1 and 2."

All sequences are 1-indexed as in the OEIS; values at index 0 carry no meaning.
-/
import Mathlib

namespace Sqrt2BeattyPerm

/-- `k` may be placed at index `n` after `a 1, ..., a (n-1)`: it is positive, unused, and every pair
consisting of index `n` and an earlier index obeys "if `a(q) = a(p) + 1` then `|q - p| ≥ a(p)`". -/
def Legal (a : ℕ → ℕ) (n k : ℕ) : Prop :=
  0 < k ∧ ∀ m, 1 ≤ m → m < n →
    a m ≠ k ∧ (a m = k + 1 → k ≤ n - m) ∧ (k = a m + 1 → a m ≤ n - m)

/-- A355506: `a(n)` is the least positive integer not occurring earlier such that,
if `a(m) = a(n) + 1`, then `|m - n| ≥ a(n)`. -/
def IsA355506 (a : ℕ → ℕ) : Prop := ∀ n, 1 ≤ n → IsLeast {k | Legal a n k} (a n)

/-- A355506 itself, by recursion on the index (`isA355506_A355506` proves that the infimum is a
minimum). -/
noncomputable def A355506 (n : ℕ) : ℕ :=
  sInf {k | 0 < k ∧ ∀ m, 1 ≤ m → ∀ _ : m < n,
    A355506 m ≠ k ∧ (A355506 m = k + 1 → k ≤ n - m) ∧ (k = A355506 m + 1 → A355506 m ≤ n - m)}
termination_by n

/-- The list left after `n` steps of the A136119 sieve, as a function of the position: start with
the positive integers and, in step `n ≥ 1`, delete the term at position `n + a(n)`. -/
def sieve : ℕ → ℕ → ℕ
  | 0, k => k
  | n + 1, k => if k < (n + 1) + sieve n (n + 1) then sieve n k else sieve n (k + 1)

/-- A136119: the limit of the sieve (`sieve_stable` shows that term `k` is final after step `k`). -/
def A136119 (k : ℕ) : ℕ := sieve k k

/-- A184119: the complement of A136119 in the positive integers, in increasing order. -/
noncomputable def A184119 (n : ℕ) : ℕ :=
  Nat.nth (fun k => 0 < k ∧ ∀ m, 1 ≤ m → A136119 m ≠ k) (n - 1)

/-- Lower and upper `s(n)`-Wythoff sequences (A184117) for `s(n) = 2n - 1`: `w(n)` is the least
positive integer not among the earlier `w` and `u`, and `u(n) = w(n) + s(n)`. -/
def IsWythoff (w u : ℕ → ℕ) : Prop := ∀ n, 1 ≤ n →
  IsLeast {k | 0 < k ∧ ∀ m, 1 ≤ m → m < n → w m ≠ k ∧ u m ≠ k} (w n) ∧ u n = w n + (2 * n - 1)

section Wythoff
variable {w u : ℕ → ℕ} (h : IsWythoff w u)
include h

lemma w_lt_succ {n : ℕ} (hn : 1 ≤ n) : w n < w (n + 1) := by
  have h1 := (h n hn).1
  have h2 := (h (n + 1) (by omega)).1
  have h3 : w n ≤ w (n + 1) :=
    h1.2 ⟨h2.1.1, fun m hm hmn => h2.1.2 m hm (by omega)⟩
  have h4 := (h2.1.2 n hn (by omega)).1
  omega

lemma w_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : w i < w j := by
  induction j, hij using Nat.le_induction with
  | base => exact w_lt_succ h hi
  | succ j hj ih => exact ih.trans (w_lt_succ h (by omega))

lemma le_w {n : ℕ} (hn : 1 ≤ n) : n ≤ w n := by
  induction n, hn using Nat.le_induction with
  | base => exact (h 1 le_rfl).1.1.1
  | succ n hn ih => have := w_lt_succ h hn; omega

lemma u_eq {n : ℕ} (hn : 1 ≤ n) : u n = w n + (2 * n - 1) := (h n hn).2

lemma u_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : u i + 3 ≤ u j := by
  have h1 := w_lt h hi hij
  rw [u_eq h hi, u_eq h (by omega : 1 ≤ j)]
  omega

lemma w_ne_u {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : w i ≠ u j := by
  rcases lt_or_ge j i with hji | hij
  · exact fun e => ((h i hi).1.1.2 j hj hji).2 e.symm
  · rw [u_eq h hj]
    rcases hij.eq_or_lt with rfl | hlt
    · omega
    · have := w_lt h hi hlt
      omega

lemma cover {n : ℕ} (hn : 1 ≤ n) : ∃ i, 1 ≤ i ∧ (w i = n ∨ u i = n) := by
  by_contra hc
  push Not at hc
  have h1 := (h (n + 1) (by omega)).1.2 ⟨hn, fun m hm _ => hc m hm⟩
  have h2 := le_w h (by omega : 1 ≤ n + 1)
  omega

lemma w_gap {i : ℕ} (hi : 1 ≤ i) : w (i + 1) ≤ w i + 2 := by
  by_contra hc
  push Not at hc
  have key : ∀ d, 1 ≤ d → d ≤ 2 → ∃ m, 1 ≤ m ∧ u m = w i + d := by
    intro d hd hd2
    obtain ⟨m, hm, hw | hu⟩ := cover h (by omega : 1 ≤ w i + d)
    · rcases lt_trichotomy m i with hlt | rfl | hgt
      · have := w_lt h hm hlt; omega
      · omega
      · rcases (Nat.succ_le_of_lt hgt).eq_or_lt with he | hlt
        · subst he; simp only [Nat.succ_eq_add_one] at hw; omega
        · have := w_lt h (by omega : 1 ≤ i + 1) hlt; omega
    · exact ⟨m, hm, hu⟩
  obtain ⟨p, hp, hp'⟩ := key 1 le_rfl (by omega)
  obtain ⟨q, hq, hq'⟩ := key 2 (by omega) le_rfl
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · have := u_lt h hp hlt; omega
  · omega
  · have := u_lt h hq hgt; omega

lemma w_one : w 1 = 1 := by
  have h1 := (h 1 le_rfl).1
  have h2 : w 1 ≤ 1 := h1.2 ⟨one_pos, fun m hm hm' => by omega⟩
  have := h1.1.1
  omega

lemma u_one : u 1 = 2 := by rw [u_eq h le_rfl, w_one h]

lemma w_two : w 2 = 3 := by
  have h1 := w_gap h (le_refl 1)
  have h2 := w_lt h le_rfl one_lt_two
  have h3 := w_ne_u h (by omega : 1 ≤ 2) le_rfl
  rw [u_one h] at h3
  rw [w_one h] at h1 h2
  norm_num at h1
  omega

end Wythoff

/-- The value the conjecture predicts at every index. -/
def Predicted (w u a : ℕ → ℕ) (n : ℕ) : Prop :=
  (n = 1 → a n = 1) ∧ (n = 2 → a n = 2) ∧
    ∀ i, 2 ≤ i → (w i = n → a n = 2 * i) ∧ (u i = n → a n = 2 * i - 1)

/-- Main step: if the greedy sequence is as predicted before `n`, it is as predicted at `n`. -/
lemma step {w u a : ℕ → ℕ} (h : IsWythoff w u) (ha : IsA355506 a) {n : ℕ} (hn : 1 ≤ n)
    (ih : ∀ m, 1 ≤ m → m < n → Predicted w u a m) : Predicted w u a n := by
  have hw1 := w_one h
  have hw2 := w_two h
  have hu1 := u_one h
  have hW : ∀ i, 2 ≤ i → w i < n → a (w i) = 2 * i := fun i hi hin =>
    ((ih _ (le_trans (by omega) (le_w h (by omega : 1 ≤ i))) hin).2.2 i hi).1 rfl
  have hU : ∀ i, 2 ≤ i → u i < n → a (u i) = 2 * i - 1 := fun i hi hin =>
    ((ih _ (by have := u_eq h (by omega : 1 ≤ i); omega) hin).2.2 i hi).2 rfl
  have hA1 : 1 < n → a 1 = 1 := fun hin => (ih 1 le_rfl hin).1 rfl
  have hA2 : 2 < n → a 2 = 2 := fun hin => (ih 2 (by omega) hin).2.1 rfl
  have hcase : ∀ m, 1 ≤ m → m < n → (m = 1 ∧ a m = 1) ∨ (m = 2 ∧ a m = 2) ∨
      ∃ j, 2 ≤ j ∧ ((w j = m ∧ a m = 2 * j) ∨ (u j = m ∧ a m = 2 * j - 1)) := by
    intro m hm hmn
    obtain ⟨j, hj, hj'⟩ := cover h hm
    rcases hj.eq_or_lt with rfl | hj2
    · rcases hj' with e | e
      · left; have : m = 1 := by omega
        subst this; exact ⟨rfl, hA1 hmn⟩
      · right; left; have : m = 2 := by omega
        subst this; exact ⟨rfl, hA2 hmn⟩
    · right; right
      refine ⟨j, hj2, ?_⟩
      rcases hj' with e | e
      · left; subst e; exact ⟨rfl, hW j hj2 hmn⟩
      · right; subst e; exact ⟨rfl, hU j hj2 hmn⟩
  have hleast := ha n hn
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have h1 : a 1 ≤ 1 := hleast.2 ⟨one_pos, fun m hm hm' => by omega⟩
    have := hleast.1.1
    omega
  · rintro rfl
    have h0 := hA1 (by omega)
    have h1 : a 2 ≤ 2 := hleast.2 ⟨two_pos, fun m hm hm' => by
      have : m = 1 := by omega
      subst this; rw [h0]; omega⟩
    have h2 := hleast.1.1
    have h3 := (hleast.1.2 1 le_rfl (by omega)).1
    omega
  · intro i hi
    refine ⟨fun e => ?_, fun e => ?_⟩
    · -- index `w i`: `2i` is legal, everything smaller is used or illegal
      have hin : ∀ j, 1 ≤ j → j < i → w j < n := fun j hj hji => e ▸ w_lt h hj hji
      have hn3 : 3 ≤ n := by
        rcases hi.eq_or_lt with rfl | hlt
        · omega
        · have := w_lt h (by omega : 1 ≤ 2) hlt; omega
      apply le_antisymm
      · refine hleast.2 ⟨by omega, fun m hm hmn => ?_⟩
        rcases hcase m hm hmn with ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨j, hj, ⟨e0, e1⟩ | ⟨e0, e1⟩⟩
        · rw [e1]; omega
        · rw [e1]; omega
        · have : j < i := by
            by_contra hc
            rcases (not_lt.mp hc).eq_or_lt with rfl | hlt
            · omega
            · have := w_lt h (by omega : 1 ≤ i) hlt; omega
          rw [e1]; omega
        · have : j < i := by
            by_contra hc
            have h5 := u_eq h (by omega : 1 ≤ j)
            rcases (not_lt.mp hc).eq_or_lt with rfl | hlt
            · omega
            · have := w_lt h (by omega : 1 ≤ i) hlt; omega
          rw [e1]; omega
      · by_contra hc
        push Not at hc
        obtain ⟨hpos, hleg⟩ := hleast.1
        generalize a n = k at hc hpos hleg
        rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
        · rcases (by omega : 1 ≤ j).eq_or_lt with rfl | hj
          · exact (hleg 2 (by omega) (by omega)).1 (hA2 (by omega))
          · exact (hleg (w j) (le_trans (by omega) (le_w h (by omega : 1 ≤ j)))
              (hin j (by omega) (by omega))).1 (hW j hj (hin j (by omega) (by omega)))
        · rcases Nat.eq_zero_or_pos j with rfl | hj
          · exact (hleg 1 le_rfl (by omega)).1 (hA1 (by omega))
          · rcases (by omega : j + 1 ≤ i).eq_or_lt with hji | hji
            · rcases (by omega : 1 ≤ j).eq_or_lt with rfl | hj2
              · have := (hleg 2 (by omega) (by omega)).2.2 (by rw [hA2 (by omega)])
                rw [hA2 (by omega)] at this
                subst hji
                norm_num at e
                omega
              · have hlt := hin j (by omega) (by omega)
                have h6 := (hleg (w j) (le_trans (by omega) (le_w h (by omega : 1 ≤ j))) hlt).2.2
                  (by rw [hW j hj2 hlt])
                rw [hW j hj2 hlt] at h6
                have h7 := w_gap h (by omega : 1 ≤ j)
                rw [hji, e] at h7
                omega
            · have hlt := hin (j + 1) (by omega) hji
              have h5 := u_eq h (by omega : 1 ≤ j + 1)
              rcases lt_trichotomy (u (j + 1)) n with hu | hu | hu
              · exact (hleg _ (by omega) hu).1 (by rw [hU (j + 1) (by omega) hu]; omega)
              · exact w_ne_u h (by omega : 1 ≤ i) (by omega : 1 ≤ j + 1) (e.trans hu.symm)
              · have h6 := (hleg (w (j + 1)) (le_trans (by omega) (le_w h (by omega : 1 ≤ j + 1)))
                  hlt).2.1 (by rw [hW (j + 1) (by omega) hlt]; ring)
                omega
    · -- index `u i`: `2i - 1` has just become legal, everything smaller is used or illegal
      have h5 := u_eq h (by omega : 1 ≤ i)
      have hwi : w i < n := by omega
      have hi1 := le_w h (by omega : 1 ≤ i)
      have hin : ∀ j, 1 ≤ j → j < i → u j < n ∧ w j < n := fun j hj hji =>
        ⟨by have := u_lt h hj hji; omega, by have := w_lt h hj hji; omega⟩
      apply le_antisymm
      · refine hleast.2 ⟨by omega, fun m hm hmn => ?_⟩
        rcases hcase m hm hmn with ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨j, hj, ⟨e0, e1⟩ | ⟨e0, e1⟩⟩
        · rw [e1]; omega
        · rw [e1]; omega
        · rw [e1]
          refine ⟨by omega, fun h7 => ?_, fun h7 => ?_⟩
          · have : j = i := by omega
            subst this; omega
          · have := w_lt h (by omega : 1 ≤ j) (by omega : j < i)
            omega
        · have : j ≠ i := by rintro rfl; omega
          rw [e1]; omega
      · by_contra hc
        push Not at hc
        obtain ⟨hpos, hleg⟩ := hleast.1
        generalize a n = k at hc hpos hleg
        rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
        · rcases (by omega : 1 ≤ j).eq_or_lt with rfl | hj
          · exact (hleg 2 (by omega) (by omega)).1 (hA2 (by omega))
          · have hlt := (hin j (by omega) (by omega)).2
            exact (hleg (w j) (le_trans (by omega) (le_w h (by omega : 1 ≤ j))) hlt).1
              (hW j hj hlt)
        · rcases Nat.eq_zero_or_pos j with rfl | hj
          · exact (hleg 1 le_rfl (by omega)).1 (hA1 (by omega))
          · have hlt := (hin (j + 1) (by omega) (by omega)).1
            have h8 := u_eq h (by omega : 1 ≤ j + 1)
            exact (hleg _ (by omega) hlt).1 (by rw [hU (j + 1) (by omega) hlt]; omega)

/-- The conjecture for any pair of `(2n-1)`-Wythoff sequences. -/
theorem predicted {w u a : ℕ → ℕ} (h : IsWythoff w u) (ha : IsA355506 a) {n : ℕ} (hn : 1 ≤ n) :
    Predicted w u a n := by
  induction n using Nat.strong_induction_on with
  | _ n ih => exact step h ha hn fun m hm hmn => ih m hmn hm

section Sieve

lemma sieve_succ (n k : ℕ) : sieve (n + 1) k =
    if k < (n + 1) + sieve n (n + 1) then sieve n k else sieve n (k + 1) := rfl

lemma sieve_strictMono (n : ℕ) : StrictMono (sieve n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    intro x y hxy
    simp only [sieve_succ]
    split_ifs
    · exact ih hxy
    · exact ih (by omega)
    · omega
    · exact ih (by omega)

/-- Term `k` of the sieve is final after step `k`. -/
lemma sieve_stable {n k : ℕ} (h : k ≤ n) : sieve n k = A136119 k := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [sieve_succ, ite_eq_left (by omega), ih]

lemma sieve_pred (n : ℕ) : sieve n (n + 1) = A136119 (n + 1) := by
  have h := (sieve_strictMono n).le_apply (x := n + 1)
  rw [A136119, sieve_succ, ite_eq_left (by omega)]

lemma A136119_lt_succ (n : ℕ) : A136119 n < A136119 (n + 1) := by
  rw [← sieve_pred]; exact sieve_strictMono n (Nat.lt_succ_self n)

lemma A136119_strictMono : StrictMono A136119 := strictMono_nat_of_lt_succ A136119_lt_succ

lemma sieve_tail (n : ℕ) : ∀ k, n + A136119 n ≤ k → sieve n k = k + n := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro k hk
    have := A136119_lt_succ n
    rw [sieve_succ, sieve_pred, ite_eq_right (by omega), ih _ (by omega)]
    omega

/-- The term deleted in step `n + 1`. -/
lemma sieve_deleted (n : ℕ) :
    sieve n ((n + 1) + A136119 (n + 1)) = A136119 (n + 1) + (2 * (n + 1) - 1) := by
  have := A136119_lt_succ n
  rw [sieve_tail n _ (by omega)]
  omega

lemma sieve_ne (n : ℕ) : ∀ k m, 1 ≤ m → m ≤ n → sieve n k ≠ A136119 m + (2 * m - 1) := by
  induction n with
  | zero => intro k m h1 h2; omega
  | succ n ih =>
    intro k m h1 h2
    rcases h2.eq_or_lt with rfl | hlt
    · rw [← sieve_deleted, sieve_succ, sieve_pred]
      split_ifs with hk
      · exact ((sieve_strictMono n) hk).ne
      · exact ((sieve_strictMono n) (by omega : n + 1 + A136119 (n + 1) < k + 1)).ne'
    · rw [sieve_succ]
      split_ifs
      · exact ih _ m h1 (by omega)
      · exact ih _ m h1 (by omega)

lemma sieve_surj (n : ℕ) : ∀ v, 0 < v → (∀ m, 1 ≤ m → m ≤ n → A136119 m + (2 * m - 1) ≠ v) →
    ∃ k, 0 < k ∧ sieve n k = v := by
  induction n with
  | zero => exact fun v hv _ => ⟨v, hv, rfl⟩
  | succ n ih =>
    intro v hv hne
    obtain ⟨k, hk, rfl⟩ := ih v hv fun m h1 h2 => hne m h1 (by omega)
    have h3 := hne (n + 1) (by omega) le_rfl
    rw [← sieve_deleted] at h3
    have h4 : n + 1 + A136119 (n + 1) ≠ k := fun e => h3 (by rw [e])
    rcases lt_or_gt_of_ne h4 with hlt | hgt
    · refine ⟨k - 1, by omega, ?_⟩
      rw [sieve_succ, sieve_pred, ite_eq_right (by omega), Nat.sub_add_cancel hk]
    · exact ⟨k, hk, by rw [sieve_succ, sieve_pred, ite_eq_left hgt]⟩

/-- The sieve limit A136119 is the lower `(2n-1)`-Wythoff sequence. -/
theorem isWythoff_sieve : IsWythoff A136119 (fun n => A136119 n + (2 * n - 1)) := by
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨⟨⟨?_, fun m h1 h2 => ⟨(A136119_strictMono h2).ne, ?_⟩⟩, ?_⟩, rfl⟩
  · exact lt_of_le_of_lt (Nat.zero_le _) (A136119_lt_succ n)
  · rw [← sieve_pred]
    exact (sieve_ne n _ m h1 (by omega)).symm
  · rintro v ⟨hv, hne⟩
    obtain ⟨k, hk, rfl⟩ := sieve_surj n v hv fun m h1 h2 => (hne m h1 (by omega)).2
    rw [← sieve_pred]
    refine (sieve_strictMono n).monotone ?_
    by_contra hc
    exact (hne k hk (by omega)).1 (sieve_stable (by omega : k ≤ n)).symm

/-- The complement A184119 is the upper `(2n-1)`-Wythoff sequence. -/
theorem A184119_eq {n : ℕ} (hn : 1 ≤ n) : A184119 n = A136119 n + (2 * n - 1) := by
  have h := isWythoff_sieve
  set P : ℕ → Prop := fun k => 0 < k ∧ ∀ m, 1 ≤ m → A136119 m ≠ k with hP
  let f : ℕ → ℕ := fun i => A136119 (i + 1) + (2 * (i + 1) - 1)
  have hf : StrictMono f := strictMono_nat_of_lt_succ fun i => by
    have := u_lt h (by omega : 1 ≤ i + 1) (Nat.lt_succ_self (i + 1))
    simp only [f]; simp only [Nat.succ_eq_add_one] at this; omega
  have hPf : ∀ i, P (f i) := fun i =>
    ⟨by simp only [f]; omega, fun m hm => w_ne_u h hm (by omega : 1 ≤ i + 1)⟩
  have hr : ∀ k, P k → k ∈ Set.range f := by
    rintro k ⟨hk, hne⟩
    obtain ⟨i, hi, e | e⟩ := cover h hk
    · exact absurd e (hne i hi)
    · exact ⟨i - 1, by simp only [f, Nat.sub_add_cancel hi]; exact e⟩
  have hinf : {k | P k}.Infinite :=
    (Set.infinite_range_of_injective hf.injective).mono (by rintro _ ⟨i, rfl⟩; exact hPf i)
  have h1 := Nat.nth_comp_of_strictMono (p := P) (n := n - 1) hf hr
    (fun hfin => absurd hfin hinf)
  have h2 : (fun i => P (f i)) = fun _ => True := funext fun i => eq_true (hPf i)
  rw [h2, Nat.nth_true] at h1
  change Nat.nth P (n - 1) = _
  rw [← h1]
  simp only [f, Nat.sub_add_cancel hn]

theorem isWythoff_A136119_A184119 : IsWythoff A136119 A184119 := by
  intro n hn
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := isWythoff_sieve n hn
  have e : {k | 0 < k ∧ ∀ m, 1 ≤ m → m < n → A136119 m ≠ k ∧ A184119 m ≠ k} =
      {k | 0 < k ∧ ∀ m, 1 ≤ m → m < n → A136119 m ≠ k ∧ A136119 m + (2 * m - 1) ≠ k} := by
    ext k
    refine and_congr_right fun _ => forall₃_congr fun m hm _ => ?_
    rw [A184119_eq hm]
  exact ⟨e ▸ (isWythoff_sieve n hn).1, A184119_eq hn⟩

end Sieve

/-- The greedy choice always exists, so A355506 satisfies its defining rule. -/
theorem isA355506_A355506 : IsA355506 A355506 := by
  intro n _
  have hset : A355506 n = sInf {k | Legal A355506 n k} := by rw [A355506]; rfl
  have hne : {k | Legal A355506 n k}.Nonempty := by
    refine ⟨(∑ m ∈ Finset.range n, A355506 m) + 2, by omega, fun m _ hm => ?_⟩
    have := Finset.single_le_sum (f := A355506) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hm)
    omega
  rw [hset]
  exact ⟨Nat.sInf_mem hne, fun k hk => Nat.sInf_le hk⟩

/-- The distance rule in the name of A355506 holds for all pairs of indices. -/
theorem distance_rule {a : ℕ → ℕ} (ha : IsA355506 a) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : a m = a n + 1) : (a n : ℤ) ≤ |(m : ℤ) - n| := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have := ((ha n hn).1.2 m hm hlt).2.1 h
    rw [abs_sub_comm, abs_of_nonneg (by omega)]; omega
  · omega
  · have := ((ha m hm).1.2 n hn hgt).2.2 h
    rw [abs_of_nonneg (by omega)]; omega

/-- **Hasler's conjecture on A355506.** Apart from the initial `1, 2`, the even numbers occur in
order at the indices A136119 and the odd numbers occur in order at the indices A184119. -/
theorem hasler_conjecture :
    (A355506 1 = 1 ∧ A355506 2 = 2 ∧ A136119 1 = 1 ∧ A184119 1 = 2) ∧
    (∀ i, 2 ≤ i → A355506 (A136119 i) = 2 * i ∧ A355506 (A184119 i) = 2 * i - 1) ∧
    (∀ i j, 1 ≤ i → i < j → A136119 i < A136119 j ∧ A184119 i < A184119 j) := by
  have h := isWythoff_A136119_A184119
  have ha := isA355506_A355506
  have hu : ∀ i, 1 ≤ i → 1 ≤ A184119 i := fun i hi => by
    have := A184119_eq hi; omega
  refine ⟨⟨(predicted h ha le_rfl).1 rfl, (predicted h ha (by omega)).2.1 rfl, w_one h, u_one h⟩,
    fun i hi => ⟨?_, ?_⟩, fun i j hi hij => ⟨w_lt h hi hij, ?_⟩⟩
  · exact ((predicted h ha (le_trans (by omega) (le_w h (by omega : 1 ≤ i)))).2.2 i hi).1 rfl
  · exact ((predicted h ha (hu i (by omega))).2.2 i hi).2 rfl
  · have := u_lt h hi hij; omega

/-- The same statement read by index: after index 2, `A355506 n` is even exactly when `n` is a term
of A136119 and odd exactly when `n` is a term of A184119. -/
theorem parity_by_index {n : ℕ} (hn : 3 ≤ n) :
    (Even (A355506 n) ↔ ∃ i, 1 ≤ i ∧ A136119 i = n) ∧
    (Odd (A355506 n) ↔ ∃ i, 1 ≤ i ∧ A184119 i = n) := by
  have h := isWythoff_A136119_A184119
  obtain ⟨⟨-, -, h1, h2⟩, h3, -⟩ := hasler_conjecture
  obtain ⟨i, hi, e | e⟩ := cover h (by omega : 1 ≤ n)
  · have hi2 : 2 ≤ i := by rcases hi.eq_or_lt with rfl | hlt <;> omega
    have hev : Even (A355506 n) := ⟨i, by rw [← e, (h3 i hi2).1]; ring⟩
    refine ⟨iff_of_true hev ⟨i, hi, e⟩, iff_of_false (Nat.not_odd_iff_even.2 hev) ?_⟩
    rintro ⟨j, hj, e'⟩
    exact w_ne_u h hi hj (e.trans e'.symm)
  · have hi2 : 2 ≤ i := by rcases hi.eq_or_lt with rfl | hlt <;> omega
    have hod : Odd (A355506 n) := ⟨i - 1, by rw [← e, (h3 i hi2).2]; omega⟩
    refine ⟨iff_of_false (Nat.not_even_iff_odd.2 hod) ?_, iff_of_true hod ⟨i, hi, e⟩⟩
    rintro ⟨j, hj, e'⟩
    exact w_ne_u h hj hi (e'.trans e.symm)

/-- The sieve reproduces the first printed terms of A136119. -/
example : (List.range' 1 12).map A136119 = [1, 3, 4, 5, 7, 8, 10, 11, 13, 14, 15, 17] := by
  decide +kernel

end Sqrt2BeattyPerm

#print axioms Sqrt2BeattyPerm.hasler_conjecture
#print axioms Sqrt2BeattyPerm.parity_by_index
#print axioms Sqrt2BeattyPerm.isA355506_A355506
#print axioms Sqrt2BeattyPerm.distance_rule
