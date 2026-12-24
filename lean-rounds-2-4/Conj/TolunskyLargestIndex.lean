-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
OEIS A367039 (Neal Gersh Tolunsky, 2023): "a(1) = 0, a(2) = 1; thereafter a(n) is the largest index < n
not equal to i +- a(i) for any i = 1..n-1."
Comment proved here: "It appears that A085262 gives the distinct values of this sequence (except for the
initial zero)."

A085262 (Paul D. Hanna, 2003): "Indices of nonzero terms of A085246, where a(n+2)=a(n+1)+A085246(n)+1 and
a(2^(n-1)+1)=2^n." A085246: "a(1)=1, a(A(n+1)) = a(n)+1, with a(m)=0 for all m not found in A", A = A085262
(the entry prints "A026835" for A; its own example says the indices form A085262).
-/
import Mathlib

namespace TolunskyLargestIndex

/-- The indices `j < n` that are not equal to `i ± a i` for any `i = 1..n-1` (compared in `ℤ`). -/
def Free (a : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {j | 1 ≤ j ∧ j < n ∧ ∀ i, 1 ≤ i → i < n → (j : ℤ) ≠ i + a i ∧ (j : ℤ) ≠ i - a i}

/-- The definition of A367039 (offset 1; the value at `0` is unconstrained). -/
structure IsA367039 (a : ℕ → ℕ) : Prop where
  one : a 1 = 0
  two : a 2 = 1
  greatest : ∀ n, 3 ≤ n → IsGreatest (Free a n) (a n)

/-- The joint definition of `c` = A085246 and `B` = A085262 (offset 1; values at `0` are unconstrained). -/
structure IsHannaPair (c B : ℕ → ℕ) : Prop where
  c_one : c 1 = 1
  B_one : B 1 = 1
  c_B : ∀ n, 1 ≤ n → c (B (n + 1)) = c n + 1
  c_zero : ∀ m, 1 ≤ m → (∀ n, 1 ≤ n → B n ≠ m) → c m = 0
  B_step : ∀ n, 1 ≤ n → B (n + 2) = B (n + 1) + c n + 1
  B_pow : ∀ n, 1 ≤ n → B (2 ^ (n - 1) + 1) = 2 ^ n
  B_nonzero : ∀ n, 1 ≤ n → B n = Nat.nth (fun m => 1 ≤ m ∧ c m ≠ 0) (n - 1)

section Shape

variable {a : ℕ → ℕ}

/-- Everything needed about the first `n` terms. -/
structure Shape (a : ℕ → ℕ) (n : ℕ) : Prop where
  lt : ∀ m, 1 ≤ m → m ≤ n → a m < m
  pos : ∀ m, 2 ≤ m → m ≤ n → 1 ≤ a m
  mono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → a i ≤ a j
  self : ∀ m, 2 ≤ m → m ≤ n → a (a m + 1) = a m

/-- Twice the current value is not of the form `i + a i`. -/
theorem Shape.double {n : ℕ} (h : Shape a n) (hn : 2 ≤ n) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    i + a i ≠ 2 * a n := by
  have h1 := h.lt i hi hin
  rcases Nat.lt_or_ge (a n) i with hv | hv
  · have h2 := h.mono (a n + 1) i (by omega) hv hin
    rw [h.self n hn le_rfl] at h2
    omega
  · omega

theorem free_succ_self {n : ℕ} (h : Shape a n) (hn : 2 ≤ n) (h1 : a 1 = 0)
    (hf : ∀ i, 1 ≤ i → i ≤ n → i + a i ≠ n) : n ∈ Free a (n + 1) := by
  refine ⟨by omega, by omega, fun i hi hin => ⟨?_, ?_⟩⟩
  · have := hf i hi (by omega)
    omega
  · rcases Nat.lt_or_ge 1 i with h2 | h2
    · have := h.pos i h2 (by omega)
      omega
    · obtain rfl : i = 1 := by omega
      omega

theorem greatest_of_free {n : ℕ} (h : Shape a n) (hn : 2 ≤ n) (h1 : a 1 = 0)
    (hf : ∀ i, 1 ≤ i → i ≤ n → i + a i ≠ n) : IsGreatest (Free a (n + 1)) n :=
  ⟨free_succ_self h hn h1 hf, fun j hj => by have := hj.2.1; omega⟩

theorem greatest_of_hit {n : ℕ} (h : Shape a n) (hn : 2 ≤ n) (h1 : a 1 = 0) (h2 : a 2 = 1)
    (hp : 3 ≤ n → IsGreatest (Free a n) (a n)) (hf : ∃ i, 1 ≤ i ∧ i ≤ n ∧ i + a i = n) :
    IsGreatest (Free a (n + 1)) (a n) := by
  obtain ⟨i, hi, hin, e⟩ := hf
  have hn3 : 3 ≤ n := by
    by_contra hlt
    obtain rfl : n = 2 := by omega
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    all_goals omega
  have hd := h.double hn hi hin
  have hpos := h.pos n hn le_rfl
  constructor
  · obtain ⟨h3, h4, h5⟩ := (hp hn3).1
    refine ⟨h3, by omega, fun j hj hjn => ?_⟩
    rcases Nat.lt_or_ge j n with h6 | h6
    · exact h5 j hj h6
    · obtain rfl : j = n := by omega
      constructor <;> omega
  · rintro j ⟨h3, h4, h5⟩
    refine (hp hn3).2 ⟨h3, ?_, fun k hk hkn => h5 k hk (by omega)⟩
    have := (h5 i hi (by omega)).1
    omega

theorem shape_two (h1 : a 1 = 0) (h2 : a 2 = 1) : Shape a 2 := by
  refine ⟨fun m hm hm' => ?_, fun m hm hm' => ?_, fun i j hi hij hj => ?_, fun m hm hm' => ?_⟩
  · obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
    all_goals omega
  · obtain rfl : m = 2 := by omega
    omega
  · obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · omega
    · obtain rfl : j = 2 := by omega
      exact le_rfl
  · obtain rfl : m = 2 := by omega
    rw [h2, h2]

theorem Shape.succ {n : ℕ} (h : Shape a n) (hn : 2 ≤ n)
    (e : a (n + 1) = n ∨ a (n + 1) = a n) : Shape a (n + 1) := by
  have hln := h.lt n (by omega) le_rfl
  have hpn := h.pos n hn le_rfl
  have key : a n ≤ a (n + 1) ∧ a (n + 1) ≤ n ∧ a (a (n + 1) + 1) = a (n + 1) := by
    rcases e with e | e
    · rw [e]
      exact ⟨hln.le, le_rfl, e⟩
    · rw [e]
      exact ⟨le_rfl, hln.le, h.self n hn le_rfl⟩
  refine ⟨fun m hm hm' => ?_, fun m hm hm' => ?_, fun i j hi hij hj => ?_, fun m hm hm' => ?_⟩
  · rcases hm'.lt_or_eq with h1 | rfl
    · exact h.lt m hm (by omega)
    · omega
  · rcases hm'.lt_or_eq with h1 | rfl
    · exact h.pos m hm (by omega)
    · omega
  · rcases hj.lt_or_eq with h1 | rfl
    · exact h.mono i j hi hij (by omega)
    · rcases hij.lt_or_eq with h2 | rfl
      · exact (h.mono i n hi (by omega) le_rfl).trans key.1
      · exact le_rfl
  · rcases hm'.lt_or_eq with h1 | rfl
    · exact h.self m hm (by omega)
    · exact key.2.2

theorem exists_greatest {n : ℕ} (h : Shape a n) (hn : 2 ≤ n) (h1 : a 1 = 0) (h2 : a 2 = 1)
    (hp : 3 ≤ n → IsGreatest (Free a n) (a n)) :
    ∃ x, IsGreatest (Free a (n + 1)) x ∧ (x = n ∨ x = a n) := by
  by_cases hf : ∃ i, 1 ≤ i ∧ i ≤ n ∧ i + a i = n
  · exact ⟨_, greatest_of_hit h hn h1 h2 hp hf, Or.inr rfl⟩
  · exact ⟨_, greatest_of_free h hn h1 fun i hi hin he => hf ⟨i, hi, hin, he⟩, Or.inl rfl⟩

theorem shape (H : IsA367039 a) (n : ℕ) (hn : 2 ≤ n) : Shape a n := by
  induction n, hn using Nat.le_induction with
  | base => exact shape_two H.one H.two
  | succ n hn h =>
    obtain ⟨x, hx, e⟩ := exists_greatest h hn H.one H.two (H.greatest n)
    rw [hx.unique (H.greatest (n + 1) (by omega))] at e
    exact h.succ hn e

theorem next_of_free (H : IsA367039 a) {n : ℕ} (hn : 2 ≤ n)
    (hf : ∀ i, 1 ≤ i → i ≤ n → i + a i ≠ n) : a (n + 1) = n :=
  (H.greatest (n + 1) (by omega)).unique (greatest_of_free (shape H n hn) hn H.one hf)

theorem next_of_hit (H : IsA367039 a) {n : ℕ} (hn : 2 ≤ n)
    (hf : ∃ i, 1 ≤ i ∧ i ≤ n ∧ i + a i = n) : a (n + 1) = a n :=
  (H.greatest (n + 1) (by omega)).unique
    (greatest_of_hit (shape H n hn) hn H.one H.two (H.greatest n) hf)

theorem a_lt (H : IsA367039 a) {m : ℕ} (hm : 1 ≤ m) : a m < m :=
  (shape H (m + 1) (by omega)).lt m hm (by omega)

theorem a_mono (H : IsA367039 a) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : a i ≤ a j :=
  (shape H (j + 1) (by omega)).mono i j hi hij (by omega)

/-- A positive integer that occurs in the sequence. -/
def IsValue (a : ℕ → ℕ) (v : ℕ) : Prop := v ≠ 0 ∧ ∃ m, 1 ≤ m ∧ a m = v

theorem isValue_iff (H : IsA367039 a) {v : ℕ} (hv : 1 ≤ v) : IsValue a v ↔ a (v + 1) = v := by
  constructor
  · rintro ⟨h0, m, hm, rfl⟩
    have hm2 : 2 ≤ m := by
      by_contra h
      obtain rfl : m = 1 := by omega
      exact h0 H.one
    exact (shape H m hm2).self m hm2 le_rfl
  · exact fun h => ⟨by omega, v + 1, by omega, h⟩

theorem isValue_iff_free (H : IsA367039 a) {v : ℕ} (hv : 2 ≤ v) :
    IsValue a v ↔ ∀ i, 1 ≤ i → i + a i ≠ v := by
  rw [isValue_iff H (by omega)]
  constructor
  · intro h i hi e
    have h1 := next_of_hit H hv ⟨i, hi, by omega, e⟩
    have h2 := a_lt H (show 1 ≤ v by omega)
    omega
  · exact fun h => next_of_free H hv fun i hi _ => h i hi

theorem isValue_one (H : IsA367039 a) : IsValue a 1 := (isValue_iff H le_rfl).2 H.two

theorem isValue_double (H : IsA367039 a) {v : ℕ} (hv : 1 ≤ v) (h : IsValue a v) :
    IsValue a (2 * v) := by
  rw [isValue_iff_free H (by omega)]
  rw [isValue_iff H hv] at h
  intro i hi e
  have h1 := a_lt H hi
  rcases Nat.lt_or_ge v i with h2 | h2
  · have := a_mono H (show 1 ≤ v + 1 by omega) h2
    omega
  · omega

theorem isValue_pow (H : IsA367039 a) (k : ℕ) : IsValue a (2 ^ k) := by
  induction k with
  | zero => exact isValue_one H
  | succ k ih => rw [pow_succ']; exact isValue_double H Nat.one_le_two_pow ih

theorem exists_ge (H : IsA367039 a) (k : ℕ) : ∃ v, k ≤ v ∧ IsValue a v :=
  ⟨2 ^ k, Nat.lt_two_pow_self.le, isValue_pow H k⟩

/-- The least value of the sequence that is at least `k`. -/
noncomputable def ceil (a : ℕ → ℕ) (k : ℕ) : ℕ := sInf {v | k ≤ v ∧ IsValue a v}

theorem ceil_spec (H : IsA367039 a) (k : ℕ) : k ≤ ceil a k ∧ IsValue a (ceil a k) :=
  Nat.sInf_mem (exists_ge H k)

theorem ceil_le {k v : ℕ} (h : k ≤ v) (hv : IsValue a v) : ceil a k ≤ v := Nat.sInf_le ⟨h, hv⟩

theorem ceil_mono (H : IsA367039 a) {j k : ℕ} (h : j ≤ k) : ceil a j ≤ ceil a k :=
  ceil_le (h.trans (ceil_spec H k).1) (ceil_spec H k).2

theorem ceil_self (H : IsA367039 a) {v : ℕ} (hv : IsValue a v) : ceil a v = v :=
  le_antisymm (ceil_le le_rfl hv) (ceil_spec H v).1

theorem ceil_succ_of_not (H : IsA367039 a) {k : ℕ} (hk : ¬IsValue a k) :
    ceil a (k + 1) = ceil a k := by
  refine le_antisymm (ceil_le ?_ (ceil_spec H k).2) (ceil_mono H (by omega))
  have h := ceil_spec H k
  rcases h.1.lt_or_eq with h1 | h1
  · exact h1
  · exact absurd (h1 ▸ h.2) hk

/-- Value number `n`: `1`, then `k + ceil k` for `k = 1, 2, …`. -/
noncomputable def val (a : ℕ → ℕ) (n : ℕ) : ℕ := if n ≤ 1 then n else n - 1 + ceil a (n - 1)

theorem val_succ {k : ℕ} (hk : 1 ≤ k) : val a (k + 1) = k + ceil a k := by
  rw [val, ite_eq_right (by omega), Nat.add_sub_cancel]

theorem val_one : val a 1 = 1 := by simp [val]

theorem isValue_add_ceil (H : IsA367039 a) {k : ℕ} (hk : 1 ≤ k) : IsValue a (k + ceil a k) := by
  obtain ⟨h1, h2⟩ := ceil_spec H k
  rw [isValue_iff_free H (by omega)]
  intro i hi e
  rcases Nat.lt_or_ge (ceil a k) i with h | h
  · have h3 := a_mono H (show 1 ≤ ceil a k + 1 by omega) h
    rw [(isValue_iff H (by omega)).1 h2] at h3
    omega
  · have h3 := a_lt H hi
    have h4 : ceil a k ≤ a i := ceil_le (by omega) ⟨by omega, i, hi, rfl⟩
    omega

theorem exists_ceil (H : IsA367039 a) {m : ℕ} (hm : 2 ≤ m) (h : IsValue a m) :
    ∃ k, 1 ≤ k ∧ m = k + ceil a k := by
  have hf := (isValue_iff_free H hm).1 h
  have hex : ∃ i, m < i + 1 + a (i + 1) := ⟨m, by omega⟩
  classical
  obtain ⟨i, hi, hmin⟩ : ∃ i, m < i + 1 + a (i + 1) ∧ ∀ j < i, ¬m < j + 1 + a (j + 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have h1 := H.one
  have hi1 : 1 ≤ i := by
    by_contra h0
    obtain rfl : i = 0 := by omega
    simp only [Nat.zero_add] at hi
    omega
  have h2 := hmin (i - 1) (by omega)
  rw [Nat.sub_add_cancel hi1] at h2
  have h3 := hf i hi1
  have hne : a (i + 1) ≠ a i := by omega
  have hnext : a (i + 1) = i := by
    rcases hi1.eq_or_lt with rfl | hi2
    · exact H.two
    by_cases hc : ∃ j, 1 ≤ j ∧ j ≤ i ∧ j + a j = i
    · exact absurd (next_of_hit H hi2 hc) hne
    · exact next_of_free H hi2 fun j hj hji he => hc ⟨j, hj, hji, he⟩
  have hiv : IsValue a i := (isValue_iff H hi1).2 hnext
  have hc : ceil a (m - i) = i := by
    refine le_antisymm (ceil_le (by omega) hiv) ?_
    by_contra hlt
    obtain ⟨h5, h6⟩ := ceil_spec H (m - i)
    have h7 := a_mono H (show 1 ≤ ceil a (m - i) + 1 by omega) (show ceil a (m - i) + 1 ≤ i by omega)
    rw [(isValue_iff H (by omega)).1 h6] at h7
    omega
  exact ⟨m - i, by omega, by omega⟩

theorem val_strictMono (H : IsA367039 a) : StrictMono fun n => val a (n + 1) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := (ceil_spec H 1).1
    simp only [Nat.zero_add]
    rw [val_one, val_succ le_rfl]
    omega
  · have := ceil_mono H (show n ≤ n + 1 by omega)
    change val a (n + 1) < val a (n + 1 + 1)
    rw [val_succ hn, val_succ (by omega)]
    omega

theorem range_val (H : IsA367039 a) (m : ℕ) : IsValue a m ↔ ∃ n, val a (n + 1) = m := by
  constructor
  · intro h
    have h0 := h.1
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · obtain ⟨k, hk, e⟩ := exists_ceil H h1 h
      exact ⟨k, by rw [val_succ hk, e]⟩
    · exact ⟨0, by rw [Nat.zero_add, val_one]; omega⟩
  · rintro ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.zero_add, val_one]
      exact isValue_one H
    · rw [val_succ hn]
      exact isValue_add_ceil H hn

/-- A strictly increasing list with range `p` is `Nat.nth p`. -/
theorem eq_nth {f : ℕ → ℕ} {p : ℕ → Prop} (hf : StrictMono f) (hp : ∀ m, p m ↔ ∃ n, f n = m)
    (n : ℕ) : f n = Nat.nth p n := by
  have hr : Set.range f = {m | p m} := Set.ext fun m => (hp m).symm
  have hinf : {m | p m}.Infinite := hr ▸ Set.infinite_range_of_injective hf.injective
  exact congrFun ((StrictMono.range_inj_of_wellFoundedLT hf (Nat.nth_strictMono hinf)).1
    (hr.trans (Nat.range_nth_of_infinite hinf).symm)) n

theorem val_eq_nth (H : IsA367039 a) {n : ℕ} (hn : 1 ≤ n) :
    val a n = Nat.nth (IsValue a) (n - 1) := by
  rw [← eq_nth (val_strictMono H) (range_val H), Nat.sub_add_cancel hn]

/-- The gap after `n` if `n` is a value, else `0`. -/
noncomputable def gap (a : ℕ → ℕ) (n : ℕ) : ℕ := ceil a (n + 1) - ceil a n

theorem gap_add (H : IsA367039 a) (n : ℕ) : gap a n + ceil a n = ceil a (n + 1) :=
  Nat.sub_add_cancel (ceil_mono H (by omega))

theorem ceil_val_succ (H : IsA367039 a) {k : ℕ} (hk : 1 ≤ k) :
    ceil a (k + ceil a k + 1) = k + 1 + ceil a (k + 1) := by
  refine le_antisymm (ceil_le ?_ (isValue_add_ceil H (by omega))) ?_
  · have := ceil_mono H (show k ≤ k + 1 by omega)
    omega
  · obtain ⟨h1, h2⟩ := ceil_spec H (k + ceil a k + 1)
    obtain ⟨j, hj, e⟩ := exists_ceil H (by omega) h2
    have hkj : k < j := by
      by_contra hle
      have := ceil_mono H (show j ≤ k by omega)
      omega
    have := ceil_mono H (show k + 1 ≤ j by omega)
    omega

theorem gap_val (H : IsA367039 a) {k : ℕ} (hk : 1 ≤ k) : gap a (k + ceil a k) = gap a k + 1 := by
  have h1 := gap_add H (k + ceil a k)
  have h2 := gap_add H k
  rw [ceil_val_succ H hk, ceil_self H (isValue_add_ceil H hk)] at h1
  omega

theorem ceil_one (H : IsA367039 a) : ceil a 1 = 1 := ceil_self H (isValue_one H)

theorem ceil_two (H : IsA367039 a) : ceil a 2 = 2 := ceil_self H (isValue_pow H 1)

theorem gap_ne_zero (H : IsA367039 a) (n : ℕ) : gap a n ≠ 0 ↔ IsValue a n := by
  constructor
  · intro h
    by_contra hv
    exact h (by rw [gap, ceil_succ_of_not H hv, Nat.sub_self])
  · intro h
    have h1 := gap_add H n
    have h2 := (ceil_spec H (n + 1)).1
    rw [ceil_self H h] at h1
    omega

/-- The recursion of A085246 and A085262 determines both sequences. -/
theorem pair_eq (H : IsA367039 a) {c B : ℕ → ℕ} (h : IsHannaPair c B) (n : ℕ) (hn : 1 ≤ n) :
    B (n + 1) = n + ceil a n ∧ c n = gap a n := by
  have hB2 : B 2 = 2 := h.B_pow 1 le_rfl
  have hB1 := h.B_one
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · have hB : B (n + 1) = n + ceil a n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1
      obtain ⟨h2, h3⟩ := ih (m + 1) (by omega) (by omega)
      have h4 : B (m + 3) = B (m + 2) + c (m + 1) + 1 := h.B_step (m + 1) (by omega)
      have h5 : gap a (m + 1) + ceil a (m + 1) = ceil a (m + 2) := gap_add H (m + 1)
      change B (m + 2) = _ at h2
      change B (m + 3) = m + 2 + ceil a (m + 2)
      omega
    refine ⟨hB, ?_⟩
    by_cases hv : IsValue a n
    · obtain ⟨k, hk, e⟩ := exists_ceil H h1 hv
      have hkn : k < n := by have := (ceil_spec H k).1; omega
      obtain ⟨h2, h3⟩ := ih k hkn hk
      rw [e, gap_val H hk, ← h2, h.c_B k hk, h3]
    · have hz : gap a n = 0 := by
        by_contra h0
        exact hv ((gap_ne_zero H n).1 h0)
      rw [hz]
      refine h.c_zero n hn fun j hj e => ?_
      have hmono : StrictMono fun i => B (i + 1) := by
        refine strictMono_nat_of_lt_succ fun i => ?_
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp only [Nat.zero_add, Nat.reduceAdd]; omega
        · have := h.B_step i hi
          change B (i + 1) < B (i + 2)
          omega
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp only [Nat.zero_add] at e
        omega
      · have hin : i < n := by
          have h6 : ∀ i, i < B (i + 1) := fun i => by
            induction i with
            | zero => simp only [Nat.zero_add]; omega
            | succ i ih => exact lt_of_le_of_lt ih (hmono (Nat.lt_succ_self i))
          exact e ▸ h6 i
        rw [(ih i hin hi).1] at e
        exact hv (e ▸ isValue_add_ceil H hi)
  · obtain rfl : n = 1 := by omega
    have h2 := gap_add H 1
    simp only [Nat.reduceAdd] at *
    rw [ceil_one H, ceil_two H] at h2
    rw [ceil_one H]
    exact ⟨hB2, by have := h.c_one; omega⟩

/-- A pair satisfying Hanna's definition exists: the values of `a` and the gaps between them. -/
theorem isHannaPair (H : IsA367039 a) : IsHannaPair (gap a) (val a) where
  c_one := by
    have h := gap_add H 1
    simp only [Nat.reduceAdd] at h
    rw [ceil_one H, ceil_two H] at h
    omega
  B_one := val_one
  c_B n hn := by rw [val_succ hn, gap_val H hn]
  c_zero m hm h := by
    by_contra h0
    obtain ⟨n, e⟩ := (range_val H m).1 ((gap_ne_zero H m).1 h0)
    exact h (n + 1) (by omega) e
  B_step n hn := by
    have := gap_add H n
    rw [val_succ hn, val_succ (show 1 ≤ n + 1 by omega)]
    omega
  B_pow n hn := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, val_succ Nat.one_le_two_pow, ceil_self H (isValue_pow H k)]
    ring
  B_nonzero n hn := by
    have hp : (fun m => 1 ≤ m ∧ gap a m ≠ 0) = IsValue a := by
      funext m
      refine propext ⟨fun h => (gap_ne_zero H m).1 h.2, fun h => ?_⟩
      have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 h.1
      exact ⟨hm, (gap_ne_zero H m).2 h⟩
    rw [hp, val_eq_nth H hn]

theorem val_eq (H : IsA367039 a) {c B : ℕ → ℕ} (h : IsHannaPair c B) {n : ℕ} (hn : 1 ≤ n) :
    val a n = B n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.zero_add, val_one, h.B_one]
  · rw [val_succ hk, (pair_eq H h k hk).1]

end Shape

/-- A367039 as a function: the largest free index at every step. -/
noncomputable def A367039 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => sSup {j | 1 ≤ j ∧ j < n + 3 ∧
      ∀ i, 1 ≤ i → ∀ _ : i < n + 3, (j : ℤ) ≠ i + A367039 i ∧ (j : ℤ) ≠ i - A367039 i}

theorem A367039_eq (n : ℕ) : A367039 (n + 3) = sSup (Free A367039 (n + 3)) := by
  rw [A367039]
  rfl

/-- The function `A367039` satisfies the definition: the largest free index always exists. -/
theorem isA367039 : IsA367039 A367039 := by
  have h1 : A367039 1 = 0 := by rw [A367039]
  have h2 : A367039 2 = 1 := by rw [A367039]
  have key : ∀ n, 2 ≤ n →
      Shape A367039 n ∧ (3 ≤ n → IsGreatest (Free A367039 n) (A367039 n)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨shape_two h1 h2, fun h => absurd h (by omega)⟩
    | succ n hn ih =>
      obtain ⟨x, hx, e⟩ := exists_greatest ih.1 hn h1 h2 ih.2
      have hx' : A367039 (n + 1) = x := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [show m + 2 + 1 = m + 3 from rfl, A367039_eq]
        exact hx.csSup_eq
      rw [← hx'] at hx e
      exact ⟨ih.1.succ hn e, fun _ => hx⟩
  exact ⟨h1, h2, fun n hn => (key n (by omega)).2 hn⟩

/-- Hanna's joint definition of A085246 and A085262 has a solution. -/
theorem exists_hannaPair : ∃ c B, IsHannaPair c B := ⟨_, _, isHannaPair isA367039⟩

/-- Hanna's joint definition determines both sequences from index `1` on. -/
theorem hannaPair_unique {c B c' B' : ℕ → ℕ} (h : IsHannaPair c B) (h' : IsHannaPair c' B')
    {n : ℕ} (hn : 1 ≤ n) : c n = c' n ∧ B n = B' n :=
  ⟨(pair_eq isA367039 h n hn).2.trans (pair_eq isA367039 h' n hn).2.symm,
    (val_eq isA367039 h hn).symm.trans (val_eq isA367039 h' hn)⟩

/-- "The sequence is nondecreasing." -/
theorem A367039_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : A367039 i ≤ A367039 j :=
  a_mono isA367039 hi hij

/-- **Tolunsky's conjecture.** The `n`-th distinct nonzero value of A367039, in increasing order, is
A085262(n) (`Nat.nth` counts from 0). -/
theorem tolunsky_A367039 {c B : ℕ → ℕ} (h : IsHannaPair c B) (n : ℕ) (hn : 1 ≤ n) :
    Nat.nth (fun v => v ≠ 0 ∧ ∃ m, 1 ≤ m ∧ A367039 m = v) (n - 1) = B n :=
  (val_eq_nth isA367039 hn).symm.trans (val_eq isA367039 h hn)

/-- The same statement as an equality of sets. -/
theorem values_eq {c B : ℕ → ℕ} (h : IsHannaPair c B) :
    {v | v ≠ 0 ∧ ∃ m, 1 ≤ m ∧ A367039 m = v} = {v | ∃ n, 1 ≤ n ∧ B n = v} := by
  ext v
  refine (range_val isA367039 v).trans ⟨fun ⟨n, e⟩ => ?_, fun ⟨n, hn, e⟩ => ?_⟩
  · exact ⟨n + 1, by omega, by rw [← val_eq isA367039 h (by omega), e]⟩
  · exact ⟨n - 1, by rw [Nat.sub_add_cancel hn, val_eq isA367039 h hn, e]⟩

end TolunskyLargestIndex

#print axioms TolunskyLargestIndex.tolunsky_A367039
#print axioms TolunskyLargestIndex.values_eq
#print axioms TolunskyLargestIndex.isA367039
#print axioms TolunskyLargestIndex.exists_hannaPair
#print axioms TolunskyLargestIndex.hannaPair_unique
#print axioms TolunskyLargestIndex.A367039_mono
