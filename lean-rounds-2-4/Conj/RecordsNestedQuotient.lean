-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
Records of the nested-quotient sequences OEIS A130147 and A132424 (J. W. Layman's 2007 conjectures).

A130147: a(0)=1, a(n+1) = a(floor(n/a(n))) + 1; records occur exactly at the terms of A002627.
A132424: a(0)=1, a(n) = a(floor((n-1)/a(n-1))) + 2 (n>0); records occur exactly at the terms of A286286,
and the k-th record value is 2k+1.

Both are the cases c = 1, 2 of one statement about a(n+1) = a(floor(n/a(n))) + c.
On ℕ, `/` is floor division; `A130147_floor` and `A132424_floor` restate the recurrences with the real floor.
-/
import Mathlib

namespace RecordsNestedQuotient

/-- `n` is the index of a record of `a`: `a n` exceeds every earlier term. -/
def IsRecord (a : ℕ → ℕ) (n : ℕ) : Prop := ∀ m < n, a m < a n

/-- A130147: a(0)=1. a(n+1) = a(floor(n/a(n))) + 1. -/
def A130147 : ℕ → ℕ
  | 0 => 1
  | n + 1 => A130147 (n / A130147 n) + 1
termination_by n => n
decreasing_by
  · omega
  · exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

/-- A132424: a(0)=1 and, for n>0, a(n) = a(floor((n-1)/a(n-1))) + 2. -/
def A132424 : ℕ → ℕ
  | 0 => 1
  | n + 1 => A132424 (n / A132424 n) + 2
termination_by n => n
decreasing_by
  · omega
  · exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

/-- A002627: a(n) = n*a(n-1) + 1, a(0) = 0. -/
def A002627 : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) * A002627 n + 1

/-- A286286: a(0) = 0; thereafter, a(n) = (2*n-1)*a(n-1) + 1. -/
def A286286 : ℕ → ℕ
  | 0 => 0
  | n + 1 => (2 * (n + 1) - 1) * A286286 n + 1

theorem A130147_succ (n : ℕ) : A130147 (n + 1) = A130147 (n / A130147 n) + 1 := by
  rw [A130147]

theorem A132424_succ (n : ℕ) : A132424 (n + 1) = A132424 (n / A132424 n) + 2 := by
  rw [A132424]

theorem A130147_floor (n : ℕ) :
    A130147 (n + 1) = A130147 ⌊(n : ℝ) / (A130147 n : ℝ)⌋₊ + 1 := by
  rw [Nat.floor_div_eq_div, A130147_succ]

theorem A132424_floor (n : ℕ) (hn : 0 < n) :
    A132424 n = A132424 ⌊((n : ℝ) - 1) / (A132424 (n - 1) : ℝ)⌋₊ + 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : ((m.succ : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  rw [h, Nat.succ_sub_one, Nat.floor_div_eq_div]
  exact A132424_succ m

section General

/-- The conjectured `k`-th record index for step `c`. -/
def R (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (1 + c * k) * R c k + 1

theorem R_lt_succ (c k : ℕ) : R c k < R c (k + 1) := by
  show R c k < (1 + c * k) * R c k + 1
  nlinarith [Nat.zero_le (c * k * R c k)]

theorem R_strictMono (c : ℕ) : StrictMono (R c) := strictMono_nat_of_lt_succ (R_lt_succ c)

variable {a : ℕ → ℕ} {c : ℕ}

theorem exists_level (h0 : a 0 = 1) (hs : ∀ n, a (n + 1) = a (n / a n) + c) (n : ℕ) :
    ∃ k, a n = 1 + c * k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact ⟨0, by simp [h0]⟩
    | succ m =>
      obtain ⟨k, hk⟩ := ih (m / a m) (Nat.lt_succ_of_le (Nat.div_le_self _ _))
      exact ⟨k + 1, by rw [hs, hk]; ring⟩

/-- Low values stop early, and high values do not start early. -/
theorem bounds (hc : 0 < c) (h0 : a 0 = 1) (hs : ∀ n, a (n + 1) = a (n / a n) + c) (n : ℕ) :
    (∀ k, (1 + c * k) * R c (k + 1) ≤ n → 1 + c * (k + 1) ≤ a n) ∧
    (∀ k, n < R c (k + 1) → a n ≤ 1 + c * k) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      refine ⟨fun k hk => ?_, fun k _ => by rw [h0]; omega⟩
      have h1 : 0 < R c (k + 1) := Nat.succ_pos _
      have h2 : 0 < (1 + c * k) * R c (k + 1) := Nat.mul_pos (by omega) h1
      omega
    | succ m =>
      obtain ⟨M, hM⟩ := exists_level h0 hs m
      have ham : 0 < a m := by omega
      obtain ⟨lowm, upm⟩ := ih m (Nat.lt_succ_self m)
      obtain ⟨lowq, upq⟩ := ih (m / a m) (Nat.lt_succ_of_le (Nat.div_le_self _ _))
      have hRM : R c M ≤ m := by
        cases M with
        | zero => exact Nat.zero_le _
        | succ N =>
          by_contra hlt
          have h1 := upm N (not_le.mp hlt)
          rw [hM] at h1
          nlinarith
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · rw [hs]
        cases k with
        | zero =>
          obtain ⟨K, hK⟩ := exists_level h0 hs (m / a m)
          rw [hK]; omega
        | succ j =>
          have key : (1 + c * j) * R c (j + 1) * a m ≤ m := by
            rw [hM]
            have hR : R c (j + 1 + 1) = (1 + c * (j + 1)) * R c (j + 1) + 1 := rfl
            rcases le_or_gt M (j + 2) with hle | hgt
            · have h1 : 1 + c * M ≤ 1 + c * (j + 2) :=
                Nat.add_le_add_left (Nat.mul_le_mul_left c hle) 1
              have h2 : (1 + c * j) * (1 + c * (j + 2)) ≤ (1 + c * (j + 1)) * (1 + c * (j + 1)) := by
                nlinarith [Nat.zero_le (c * c)]
              rw [hR] at hk
              calc (1 + c * j) * R c (j + 1) * (1 + c * M)
                  ≤ (1 + c * j) * R c (j + 1) * (1 + c * (j + 2)) := Nat.mul_le_mul_left _ h1
                _ = (1 + c * j) * (1 + c * (j + 2)) * R c (j + 1) := by ring
                _ ≤ (1 + c * (j + 1)) * (1 + c * (j + 1)) * R c (j + 1) := Nat.mul_le_mul_right _ h2
                _ ≤ m := by
                  have e : (1 + c * (j + 1)) * ((1 + c * (j + 1)) * R c (j + 1) + 1)
                      = (1 + c * (j + 1)) * (1 + c * (j + 1)) * R c (j + 1) + (1 + c * (j + 1)) := by
                    ring
                  omega
            · obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
              have hN : j + 2 ≤ N := by omega
              have h1 : R c (j + 2) ≤ R c N := (R_strictMono c).monotone hN
              have h2 : (1 + c * j) * (1 + c * (N + 1)) ≤ (1 + c * N) * (1 + c * (j + 1)) := by
                have h3 : c * c * j ≤ c * c * N := Nat.mul_le_mul_left _ (by omega)
                nlinarith
              calc (1 + c * j) * R c (j + 1) * (1 + c * (N + 1))
                  = (1 + c * j) * (1 + c * (N + 1)) * R c (j + 1) := by ring
                _ ≤ (1 + c * N) * (1 + c * (j + 1)) * R c (j + 1) := Nat.mul_le_mul_right _ h2
                _ = (1 + c * N) * ((1 + c * (j + 1)) * R c (j + 1)) := by ring
                _ ≤ (1 + c * N) * R c N := Nat.mul_le_mul_left _ (le_trans (Nat.le_succ _) h1)
                _ ≤ R c (N + 1) := Nat.le_succ _
                _ ≤ m := hRM
          have hq := lowq j ((Nat.le_div_iff_mul_le ham).2 key)
          calc 1 + c * (j + 1 + 1) = 1 + c * (j + 1) + c := by ring
            _ ≤ a (m / a m) + c := Nat.add_le_add_right hq c
      · have hR : R c (k + 1) = (1 + c * k) * R c k + 1 := rfl
        cases k with
        | zero => simp [R] at hk
        | succ j =>
          have hMk : M ≤ j + 1 := by
            have h1 := upm (j + 1) (by omega)
            rw [hM] at h1
            exact Nat.le_of_mul_le_mul_left (by omega : c * M ≤ c * (j + 1)) hc
          have hlt : m < R c (j + 1) * a m := by
            rcases Nat.lt_or_ge M (j + 1) with hlt | hge
            · have h1 : m < (1 + c * M) * R c (M + 1) := by
                by_contra hge
                have h2 := lowm M (not_lt.mp hge)
                rw [hM] at h2
                nlinarith
              have h2 : R c (M + 1) ≤ R c (j + 1) := (R_strictMono c).monotone hlt
              rw [hM, Nat.mul_comm]
              exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ h2)
            · obtain rfl : M = j + 1 := le_antisymm hMk hge
              rw [hM, Nat.mul_comm]
              omega
          have hq := upq j ((Nat.div_lt_iff_lt_mul ham).2 hlt)
          rw [hs]
          calc a (m / a m) + c ≤ 1 + c * j + c := Nat.add_le_add_right hq c
            _ = 1 + c * (j + 1) := by ring

/-- The sequence takes the value `1 + c*k` at `R c k`. -/
theorem value_at_R (hc : 0 < c) (h0 : a 0 = 1) (hs : ∀ n, a (n + 1) = a (n / a n) + c) (k : ℕ) :
    a (R c k) = 1 + c * k := by
  induction k with
  | zero => simpa [R] using h0
  | succ k ih =>
    have hm : a ((1 + c * k) * R c k) = 1 + c * k := by
      refine le_antisymm ((bounds hc h0 hs _).2 k (Nat.lt_succ_self _)) ?_
      cases k with
      | zero => simp [R, h0]
      | succ j =>
        exact (bounds hc h0 hs _).1 j
          (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left c (Nat.le_succ j)) 1))
    show a ((1 + c * k) * R c k + 1) = _
    rw [hs, hm, Nat.mul_div_cancel_left _ (by omega), ih]
    ring

/-- For `a(n+1) = a(floor(n/a(n))) + c`, the record indices are exactly the terms of `R c`. -/
theorem records_eq_range (hc : 0 < c) (h0 : a 0 = 1) (hs : ∀ n, a (n + 1) = a (n / a n) + c) :
    {n | IsRecord a n} = Set.range (R c) := by
  ext n
  constructor
  · intro hn
    obtain ⟨M, hM⟩ := exists_level h0 hs n
    refine ⟨M, ?_⟩
    have hv := value_at_R hc h0 hs M
    rcases lt_trichotomy (R c M) n with hlt | heq | hgt
    · have h1 : a (R c M) < a n := hn _ hlt
      omega
    · exact heq
    · cases M with
      | zero => exact absurd hgt (Nat.not_lt_zero _)
      | succ N =>
        have h1 := (bounds hc h0 hs n).2 N hgt
        rw [hM] at h1
        nlinarith
  · rintro ⟨k, rfl⟩ m hm
    cases k with
    | zero => exact absurd hm (Nat.not_lt_zero _)
    | succ j =>
      have h1 := (bounds hc h0 hs m).2 j hm
      rw [value_at_R hc h0 hs]
      nlinarith

end General

theorem R_one (n : ℕ) : R 1 n = A002627 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [R, A002627, ih]; ring

theorem R_two (n : ℕ) : R 2 n = A286286 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [R, A286286, ih, show 2 * (n + 1) - 1 = 1 + 2 * n by omega]

/-- **A130147, Layman's conjecture.** The records of A130147 occur exactly at the terms of A002627,
which are listed in increasing order; the `k`-th record value is `k + 1`. -/
theorem A130147_records :
    {n | IsRecord A130147 n} = Set.range A002627 ∧ StrictMono A002627 ∧
      ∀ k, A130147 (A002627 k) = k + 1 := by
  have h0 : A130147 0 = 1 := by rw [A130147]
  have e : R 1 = A002627 := funext R_one
  refine ⟨e ▸ records_eq_range one_pos h0 A130147_succ, e ▸ R_strictMono 1, fun k => ?_⟩
  rw [← R_one, value_at_R one_pos h0 A130147_succ]
  ring

/-- **A132424, Layman's conjecture.** The records of A132424 occur exactly at the terms of A286286,
which are listed in increasing order; the `k`-th record value is `2k + 1`. -/
theorem A132424_records :
    {n | IsRecord A132424 n} = Set.range A286286 ∧ StrictMono A286286 ∧
      ∀ k, A132424 (A286286 k) = 2 * k + 1 := by
  have h0 : A132424 0 = 1 := by rw [A132424]
  have e : R 2 = A286286 := funext R_two
  refine ⟨e ▸ records_eq_range two_pos h0 A132424_succ, e ▸ R_strictMono 2, fun k => ?_⟩
  rw [← R_two, value_at_R two_pos h0 A132424_succ]
  ring

example : (List.range 12).map A130147 = [1, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 3] := by
  simp [List.range_succ, A130147]
example : (List.range 12).map A132424 = [1, 3, 3, 3, 5, 3, 5, 5, 5, 5, 5, 5] := by
  simp [List.range_succ, A132424]
example : (List.range 8).map A002627 = [0, 1, 3, 10, 41, 206, 1237, 8660] := by decide
example : (List.range 8).map A286286 = [0, 1, 4, 21, 148, 1333, 14664, 190633] := by decide

end RecordsNestedQuotient

#print axioms RecordsNestedQuotient.A130147_records
#print axioms RecordsNestedQuotient.A132424_records
#print axioms RecordsNestedQuotient.A130147_floor
#print axioms RecordsNestedQuotient.A132424_floor
