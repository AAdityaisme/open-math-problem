-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
OEIS A229830 / A104858 (Michael De Vlieger, Nov 13 2018).

A229830 is the trajectory of 1 under the morphism 1 -> 12, 2 -> 1232, 3 -> 123432, ...
Claim: its records occur at the positions A104858(0), A104858(1), ..., the partial sums of the
little Schroeder numbers A001003.

Key fact: the n-th image of the letter k has length [x^n] S(x)^k, where S is the generating
function of the large Schroeder numbers.
-/
import Mathlib

open PowerSeries

namespace SchroederMorphismRecords

/-- The image of the letter `k`: `1 2 … k+1` followed by `k … 2`. -/
def sigma (k : ℕ) : List ℕ := List.range' 1 (k + 1) ++ (List.range' 2 (k - 1)).reverse

/-- The morphism extended to words. -/
def morph (w : List ℕ) : List ℕ := w.flatMap sigma

/-- `A229830 n` (offset 1): the `n`-th letter of the trajectory of `1`, read off the `n`-th iterate. -/
def A229830 (n : ℕ) : ℕ := (morph^[n] [1]).getD (n - 1) 0

/-- Little Schröder numbers `1, 1, 3, 11, 45, …` with offset 0, as in OEIS A001003.
Mathlib's `Nat.smallSchroder` is `1, 1, 1, 3, 11, …`. -/
def A001003 (n : ℕ) : ℕ := Nat.smallSchroder (n + 1)

/-- Partial sums of the little Schröder numbers (offset 0). -/
def A104858 (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), A001003 i

/-- Position `p ≥ 1` is a record of `a` when `a p` exceeds every earlier term. -/
def IsRecord (a : ℕ → ℕ) (p : ℕ) : Prop := 1 ≤ p ∧ ∀ j, 1 ≤ j → j < p → a j < a p

example : sigma 1 = [1, 2] := by decide
example : sigma 2 = [1, 2, 3, 2] := by decide
example : sigma 3 = [1, 2, 3, 4, 3, 2] := by decide
example : sigma 4 = [1, 2, 3, 4, 5, 4, 3, 2] := by decide

local notation "S" => (largeSchroderSeries : PowerSeries ℕ)

lemma S_eq : S = 1 + X * S + X * S ^ 2 :=
  largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq

/-! ### Lengths of iterated images -/

lemma iter_append (n : ℕ) (u v : List ℕ) :
    morph^[n] (u ++ v) = morph^[n] u ++ morph^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply]; rw [← ih]; simp [morph]

lemma iter_nil (n : ℕ) : morph^[n] [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma length_iter (n : ℕ) (w : List ℕ) :
    (morph^[n] w).length = (w.map fun k => (morph^[n] [k]).length).sum := by
  induction w with
  | nil => simp [iter_nil]
  | cons a w ih =>
    rw [← List.singleton_append, iter_append, List.length_append, ih]; simp

lemma pow_eq (k : ℕ) :
    S ^ (k + 1) = 1 + X * ((sigma (k + 1)).map (S ^ ·)).sum := by
  induction k with
  | zero => simpa [sigma, List.range', mul_add, add_assoc] using S_eq
  | succ k ih =>
    have h : ((sigma (k + 2)).map (S ^ ·)).sum
        = ((sigma (k + 1)).map (S ^ ·)).sum + S ^ (k + 3) + S ^ (k + 2) := by
      have h1 : List.range' 1 (k + 3) = List.range' 1 (k + 2) ++ [k + 3] := by
        rw [List.range'_1_concat]; simp; omega
      have h2 : List.range' 2 (k + 1) = List.range' 2 k ++ [k + 2] := by
        rw [List.range'_1_concat]; simp; omega
      simp only [sigma, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega,
        show k + 2 + 1 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega, h1, h2]
      simp only [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
    calc S ^ (k + 2) = S ^ (k + 1) * S := pow_succ _ _
      _ = S ^ (k + 1) * (1 + X * S + X * S ^ 2) := by rw [← S_eq]
      _ = S ^ (k + 1) + X * (S ^ (k + 3) + S ^ (k + 2)) := by ring
      _ = _ := by rw [h]; nth_rewrite 1 [ih]; ring

lemma coeff_list_sum (n : ℕ) (w : List ℕ) :
    coeff n ((w.map (S ^ ·)).sum) = (w.map fun k => coeff n (S ^ k)).sum := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]

lemma pos_of_mem_sigma {k x : ℕ} (h : x ∈ sigma k) : 1 ≤ x := by
  simp [sigma, List.mem_range'_1] at h; omega

lemma le_of_mem_sigma {k x : ℕ} (h : x ∈ sigma k) : x ≤ k + 1 := by
  simp [sigma, List.mem_range'_1] at h; omega

/-- The `n`-th image of the letter `k ≥ 1` has length `[xⁿ] S(x)^k`. -/
theorem length_iter_letter (n k : ℕ) (hk : 1 ≤ k) :
    (morph^[n] [k]).length = coeff n (S ^ k) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply, show morph [k + 1] = sigma (k + 1) by simp [morph],
      length_iter, pow_eq, map_add, coeff_succ_X_mul, coeff_list_sum]
    simp only [coeff_one, Nat.succ_ne_zero, ite_false, zero_add]
    congr 1
    exact List.map_congr_left fun x hx => ih x (pos_of_mem_sigma hx)

/-! ### The prefix before the first occurrence of a letter -/

/-- The part of the trajectory before the first `m + 1`. -/
def pre : ℕ → List ℕ
  | 0 => []
  | m + 1 => morph (pre m) ++ List.range' 1 (m + 1)

lemma mem_morph {w : List ℕ} {x : ℕ} (h : x ∈ morph w) : ∃ k ∈ w, x ∈ sigma k := by
  simpa [morph] using h

lemma le_of_mem_pre (m : ℕ) : ∀ x ∈ pre m, x ≤ m := by
  induction m with
  | zero => simp [pre]
  | succ m ih =>
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨k, hk, hxk⟩ := mem_morph h
      have := ih k hk; have := le_of_mem_sigma hxk; omega
    · simp [List.mem_range'_1] at h; omega

lemma pre_prefix (m : ℕ) : pre m ++ [m + 1] <+: morph^[m] [1] := by
  induction m with
  | zero => simp [pre]
  | succ m ih =>
    obtain ⟨t, ht⟩ := ih
    rw [Function.iterate_succ_apply', ← ht]
    refine ⟨(List.range' 2 m).reverse ++ morph t, ?_⟩
    have h1 : List.range' 1 (m + 2) = List.range' 1 (m + 1) ++ [m + 2] := by
      rw [List.range'_1_concat]; simp; omega
    simp [morph, pre, sigma, h1]

/-- `Q i = S + S² + … + S^i`. -/
noncomputable def Q (i : ℕ) : PowerSeries ℕ := ∑ k ∈ Finset.range i, S ^ (k + 1)

/-- `U m = ∑_{i=1}^m xⁱ Q i`. -/
noncomputable def U (m : ℕ) : PowerSeries ℕ := ∑ i ∈ Finset.range m, X ^ (i + 1) * Q (i + 1)

/-- `E m = 1 + x + … + x^m`. -/
noncomputable def E (m : ℕ) : PowerSeries ℕ := ∑ i ∈ Finset.range (m + 1), X ^ i

lemma length_iter_range (n i : ℕ) :
    (morph^[n] (List.range' 1 i)).length = coeff n (Q i) := by
  induction i with
  | zero => simp [Q, iter_nil]
  | succ i ih =>
    have h : Q (i + 1) = Q i + S ^ (i + 1) := Finset.sum_range_succ _ _
    rw [List.range'_1_concat, iter_append, List.length_append, ih, h, map_add,
      length_iter_letter _ _ (by omega), Nat.add_comm 1 i]

lemma length_iter_pre (n m : ℕ) : (morph^[n] (pre m)).length = coeff (n + m) (U m) := by
  induction m generalizing n with
  | zero => simp [pre, U, iter_nil]
  | succ m ih =>
    rw [pre, iter_append, List.length_append, ← Function.iterate_succ_apply, ih,
      length_iter_range, U, U, Finset.sum_range_succ, map_add,
      show n + (m + 1) = n + (m + 1) from rfl, coeff_X_pow_mul,
      show n + 1 + m = n + (m + 1) by omega]

lemma Q_succ (i : ℕ) : Q (i + 1) = S + S * Q i := by
  rw [Q, Finset.sum_range_succ', Q, Finset.mul_sum, add_comm]
  simp [pow_succ']

lemma U_succ (m : ℕ) : U (m + 1) = X * (S * (E m + U m)) := by
  induction m with
  | zero => simp [U, E, Q]
  | succ m ih =>
    have h1 : U (m + 2) = U (m + 1) + X ^ (m + 2) * Q (m + 2) := by
      rw [U, Finset.sum_range_succ]; rfl
    have h2 : U (m + 1) = U m + X ^ (m + 1) * Q (m + 1) := by
      rw [U, Finset.sum_range_succ]; rfl
    have h3 : E (m + 1) = E m + X ^ (m + 1) := by
      rw [E, Finset.sum_range_succ]; rfl
    calc U (m + 2) = X * (S * (E m + U m)) + X ^ (m + 2) * (S + S * Q (m + 1)) := by
          rw [h1, Q_succ (m + 1), ih]
      _ = X * (S * (E (m + 1) + U (m + 1))) := by rw [h3, h2]; ring

/-! ### Generating functions of the little Schröder numbers and their partial sums -/

/-- Generating function of A001003. -/
noncomputable def littleS : PowerSeries ℕ := mk A001003

/-- Generating function of A104858. -/
noncomputable def T : PowerSeries ℕ := mk A104858

lemma two_littleS : 2 * littleS = 1 + S := by
  ext n
  rw [show (2 : PowerSeries ℕ) = C 2 by simp, coeff_C_mul]
  rcases n with _ | n
  · simp [littleS, A001003]
  · simp [littleS, A001003, coeff_one, Nat.two_mul_smallSchroder_succ (Nat.succ_ne_zero n)]

lemma littleS_eq : littleS = 1 + X * S * littleS := by
  have h : 2 * littleS = 2 * (1 + X * S * littleS) := by
    calc 2 * littleS = 1 + S := two_littleS
      _ = 1 + (1 + X * S + X * S ^ 2) := by rw [← S_eq]
      _ = 2 + X * S * (1 + S) := by ring
      _ = 2 + X * S * (2 * littleS) := by rw [two_littleS]
      _ = _ := by ring
  ext n
  have := congrArg (coeff n) h
  rw [show (2 : PowerSeries ℕ) = C 2 by simp, coeff_C_mul, coeff_C_mul] at this
  omega

lemma T_eq_mul : T = littleS * mk 1 := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [T, littleS, A104858]

lemma T_eq : T = mk 1 + X * (S * T) := by
  calc T = littleS * mk 1 := T_eq_mul
    _ = (1 + X * S * littleS) * mk 1 := by rw [← littleS_eq]
    _ = mk 1 + X * (S * (littleS * mk 1)) := by ring
    _ = _ := by rw [← T_eq_mul]

lemma coeff_E {j m : ℕ} (h : j ≤ m) : coeff j (E m) = 1 := by
  simp [E, coeff_X_pow, Nat.lt_succ_of_le h]

lemma coeff_EU (m : ℕ) : ∀ j ≤ m, coeff j (E m + U m) = coeff j T := by
  induction m with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    rw [map_add, coeff_E le_rfl]
    simp [U, T, A104858, A001003]
  | succ m ih =>
    intro j hj
    have h1 : coeff j (mk 1 : PowerSeries ℕ) = 1 := by rw [coeff_mk]; rfl
    have h2 : coeff j (X * (S * (E m + U m))) = coeff j (X * (S * T)) := by
      rcases j with _ | j
      · simp
      · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        rw [ih p.2 (by omega)]
    rw [T_eq, U_succ, map_add, map_add, coeff_E hj, h1, h2]

/-- The first `m + 1` is preceded by exactly `A104858 m - 1` letters. -/
theorem length_pre (m : ℕ) : (pre m).length + 1 = A104858 m := by
  have h := coeff_EU m m le_rfl
  rw [map_add, coeff_E le_rfl] at h
  have h2 := length_iter_pre 0 m
  simp only [Function.iterate_zero, id_eq, Nat.zero_add] at h2
  rw [h2, add_comm, h]; simp [T]

/-! ### The trajectory as a sequence -/

lemma iter_ne_nil (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : morph^[n] [k] ≠ [] := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, show morph [k] = 1 :: (sigma k).tail by
      simp [morph, sigma, List.range'_succ], ← List.singleton_append, iter_append]
    simp [ih le_rfl]

lemma iter_succ (n : ℕ) : morph^[n + 1] [1] = morph^[n] [1] ++ morph^[n] [2] := by
  rw [Function.iterate_succ_apply, show morph [1] = [1] ++ [2] by decide, iter_append]

lemma iter_prefix {m n : ℕ} (h : m ≤ n) : morph^[m] [1] <+: morph^[n] [1] := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => exact ih.trans ⟨_, (iter_succ n).symm⟩

lemma lt_length_iter (n : ℕ) : n < (morph^[n] [1]).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := List.length_pos_iff.2 (iter_ne_nil n (k := 2) (by omega))
    rw [iter_succ, List.length_append]; omega

/-- Every iterate of the morphism on `1` is an initial segment of `A229830`. -/
theorem A229830_eq (m i : ℕ) (h : i < (morph^[m] [1]).length) :
    A229830 (i + 1) = (morph^[m] [1])[i] := by
  have h1 : i < (morph^[i + 1] [1]).length := by have := lt_length_iter (i + 1); omega
  rw [A229830, Nat.add_sub_cancel, List.getD_eq_getElem _ _ h1]
  rcases le_total m (i + 1) with hm | hm
  · exact ((iter_prefix hm).getElem h).symm
  · exact (iter_prefix hm).getElem h1

lemma one_le_A229830 {p : ℕ} (hp : 1 ≤ p) : 1 ≤ A229830 p := by
  obtain ⟨i, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
  have h1 : i < (morph^[i + 1] [1]).length := by have := lt_length_iter (i + 1); omega
  rw [A229830_eq _ _ h1]
  have hall : ∀ x ∈ morph^[i + 1] [1], 1 ≤ x := by
    intro x hx
    rw [Function.iterate_succ_apply'] at hx
    obtain ⟨k, _, hk⟩ := mem_morph hx
    exact pos_of_mem_sigma hk
  exact hall _ (List.getElem_mem h1)

theorem A229830_at (m : ℕ) : A229830 (A104858 m) = m + 1 := by
  have hp := pre_prefix m
  have hl : (pre m).length < (pre m ++ [m + 1]).length := by simp
  rw [← length_pre, A229830_eq m _ (hl.trans_le hp.length_le), ← hp.getElem hl]
  simp

theorem A229830_before (m j : ℕ) (h1 : 1 ≤ j) (hj : j < A104858 m) : A229830 j ≤ m := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [← length_pre] at hj
  have hi : i < (pre m).length := by omega
  have hp : pre m <+: morph^[m] [1] := (List.prefix_append _ _).trans (pre_prefix m)
  rw [A229830_eq m _ (hi.trans_le hp.length_le), ← hp.getElem hi]
  exact le_of_mem_pre m _ (List.getElem_mem hi)

lemma one_le_A104858 (m : ℕ) : 1 ≤ A104858 m := by rw [← length_pre]; omega

/-- De Vlieger's claim: the records of A229830 occur exactly at the terms of A104858. -/
theorem isRecord_iff (p : ℕ) : IsRecord A229830 p ↔ ∃ m, p = A104858 m := by
  constructor
  · rintro ⟨hp, hrec⟩
    have hv := one_le_A229830 hp
    refine ⟨A229830 p - 1, ?_⟩
    rcases lt_trichotomy p (A104858 (A229830 p - 1)) with h | h | h
    · have := A229830_before _ _ hp h; omega
    · exact h
    · have := hrec _ (one_le_A104858 _) h
      rw [A229830_at] at this; omega
  · rintro ⟨m, rfl⟩
    refine ⟨one_le_A104858 m, fun j h1 hj => ?_⟩
    rw [A229830_at]; exact Nat.lt_succ_of_le (A229830_before m j h1 hj)

theorem A104858_strictMono : StrictMono A104858 := by
  intro m n hmn
  by_contra h
  rcases (not_lt.1 h).lt_or_eq with h | h
  · have := A229830_before m _ (one_le_A104858 n) h
    rw [A229830_at] at this; omega
  · have := congrArg A229830 h
    rw [A229830_at, A229830_at] at this; omega

/-- The list of record positions of A229830, in increasing order, is A104858 (offset 0), and the
`m`-th record value is `m + 1`. -/
theorem records_eq_A104858 (m : ℕ) :
    Nat.nth (IsRecord A229830) m = A104858 m ∧ A229830 (A104858 m) = m + 1 := by
  refine ⟨?_, A229830_at m⟩
  have hr : Set.range A104858 = {p | IsRecord A229830 p} := by
    ext p; exact ⟨fun ⟨m, h⟩ => (isRecord_iff p).2 ⟨m, h.symm⟩,
      fun h => (isRecord_iff p).1 h |>.imp fun _ => Eq.symm⟩
  have hinf : {p | IsRecord A229830 p}.Infinite :=
    hr ▸ Set.infinite_range_of_injective A104858_strictMono.injective
  exact congrFun ((Nat.nth_strictMono hinf).range_inj_of_wellFoundedLT A104858_strictMono |>.1
    ((Nat.range_nth_of_infinite hinf).trans hr.symm)) m

/-! ### Checks against the OEIS entries -/

/-- `morph` fixes the infinite word: applying it to an initial segment gives an initial segment. -/
theorem fixed_point (m : ℕ) : morph (morph^[m] [1]) = morph^[m + 1] [1] :=
  (Function.iterate_succ_apply' morph m [1]).symm

/-- The generating function on the OEIS page of A104858,
`(1 + z - sqrt(1 - 6z + z²)) / (4z(1 - z))`, with the root pinned down by its constant term. -/
theorem A104858_gf : ∃ R : PowerSeries ℤ, R ^ 2 = 1 - 6 * X + X ^ 2 ∧ constantCoeff R = 1 ∧
    4 * X * (1 - X) * (mk fun n => (A104858 n : ℤ)) = 1 + X - R := by
  let f : PowerSeries ℕ →+* PowerSeries ℤ := map (Nat.castRingHom ℤ)
  have hS : f S = 1 + X * f S + X * f S ^ 2 := by
    have := congrArg f S_eq
    simpa [f] using this
  have hs : 2 * f littleS = 1 + f S := by
    have := congrArg f two_littleS
    rwa [two_mul, map_add, map_add, map_one, ← two_mul] at this
  have hE : f (mk 1) * (1 - X) = 1 := by
    have : f (mk 1) = mk 1 := by ext n; simp [f]
    rw [this]; exact mk_one_mul_one_sub_eq_one ℤ
  have hT : (mk fun n => (A104858 n : ℤ)) = f littleS * f (mk 1) := by
    rw [← map_mul, ← T_eq_mul]; ext n; simp [f, T]
  refine ⟨1 - X - 2 * X * f S, ?_, by simp, ?_⟩
  · linear_combination (-4 * X) * hS
  · rw [hT]
    linear_combination (4 * X * f littleS) * hE + 2 * X * hs

example : (morph^[5] [1]).take 87 =
    [1,2,1,2,3,2,1,2,1,2,3,2,1,2,3,4,3,2,1,2,3,2,1,2,1,2,3,2,1,2,1,2,3,2,1,2,3,4,3,2,1,2,3,2,1,2,
     1,2,3,2,1,2,3,4,3,2,1,2,3,4,5,4,3,2,1,2,3,4,3,2,1,2,3,2,1,2,1,2,3,2,1,2,3,4,3,2,1] := by
  decide +kernel

example : (List.range 7).map A104858 = [1, 2, 5, 16, 61, 258, 1161] := by
  decide +kernel

end SchroederMorphismRecords

#print axioms SchroederMorphismRecords.isRecord_iff
#print axioms SchroederMorphismRecords.records_eq_A104858
#print axioms SchroederMorphismRecords.A104858_strictMono
#print axioms SchroederMorphismRecords.A104858_gf
