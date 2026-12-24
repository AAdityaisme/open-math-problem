-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

set_option linter.dupNamespace false

/-! # OEIS A325497: Kimberling's conjecture on the differences of A325422

* A325497 (Clark Kimberling, 2019): "Difference sequence of A325422."
  Conjecture line: "See A325417 for a guide to related sequences. Conjecture: every term is in {1,2,3,4,6}."
* A325422: "Complement of A077477."
* A077477: "Least positive integers not excluded by the rule that if n is present then 2n+1 and 3n+1 are not allowed."

Main theorem: `A325497.main`.
This conjecture has no proof by unfolding the recursion and splitting into residue classes
(see `GhostA077477.lean` for the obstruction in one case).  The proof below adds one lemma per
fixed point of the maps (`chain2`, `chain3`): on one residue class, membership is the parity of
a p-adic valuation.  With it a residue case split settles the statement. -/

/-! ### Shared framework: greedy avoidance sequences (Kimberling, guide A325417)

`seq f g` is the sequence whose `n`-th term (0-indexed here, so `seq f g (n-1)` is the
OEIS `a(n)`) is the least positive integer that is not an earlier term and not `f (a m)`
or `g (a m)` for an earlier term `a m`. "Not an earlier term" is implicit in the OEIS
wording: without it `a(2)` would repeat `a(1) = 1`, and with it the sequence is
increasing, which is how the OEIS data is generated. -/

namespace Avoid

variable (f g : ℕ → ℕ)

/-- `x` is excluded by the list `L` of earlier terms: `x = 0`, or `x` is an earlier term,
or `x = f y` or `x = g y` for an earlier term `y`. -/
def excluded (L : List ℕ) (x : ℕ) : Bool :=
  x == 0 || L.any (fun y => x == y || x == f y || x == g y)

/-- A number past every value `L` can exclude. -/
def bound (L : List ℕ) : ℕ := (L.map (fun y => y + f y + g y)).sum + 2

/-- The least number not excluded by `L` (it is below `bound f g L`). -/
def next (L : List ℕ) : ℕ :=
  ((List.range (bound f g L)).find? (fun x => !excluded f g L x)).getD 0

/-- The first `n` terms. -/
def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 => terms n ++ [next f g (terms n)]

/-- The term with 0-based index `n`. -/
def seq (n : ℕ) : ℕ := next f g (terms f g n)

lemma excluded_bound (L : List ℕ) : excluded f g L (bound f g L - 1) = false := by
  unfold excluded bound
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.any_eq_false, Bool.or_eq_true,
    beq_iff_eq, not_or]
  refine ⟨by omega, fun y hy => ?_⟩
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun y => y + f y + g y) hy)
  omega

lemma next_spec (L : List ℕ) :
    excluded f g L (next f g L) = false ∧ ∀ z < next f g L, excluded f g L z = true := by
  unfold next
  cases h : (List.range (bound f g L)).find? (fun x => !excluded f g L x) with
  | none =>
    rw [List.find?_range_eq_none] at h
    have h1 := h (bound f g L - 1) (by unfold bound; omega)
    rw [excluded_bound] at h1
    simp at h1
  | some i =>
    rw [List.find?_range_eq_some] at h
    obtain ⟨h1, -, h3⟩ := h
    refine ⟨by simpa using h1, fun z hz => by simpa using h3 z hz⟩

lemma terms_succ (n : ℕ) : terms f g (n + 1) = terms f g n ++ [seq f g n] := rfl

lemma mem_terms {n y : ℕ} : y ∈ terms f g n ↔ ∃ m < n, seq f g m = y := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms_succ, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨m, hm, rfl⟩ | rfl)
      · exact ⟨m, by omega, rfl⟩
      · exact ⟨n, by omega, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · exact Or.inl ⟨m, hm, rfl⟩
      · exact Or.inr rfl

lemma excluded_of_sublist {L L' : List ℕ} (h : ∀ y ∈ L, y ∈ L') {x : ℕ}
    (hx : excluded f g L x = true) : excluded f g L' x = true := by
  unfold excluded at *
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at *
  rcases hx with hx | ⟨y, hy, hxy⟩
  · exact Or.inl hx
  · exact Or.inr ⟨y, h y hy, hxy⟩

lemma seq_pos (n : ℕ) : 0 < seq f g n := by
  have h := (next_spec f g (terms f g n)).1
  unfold excluded at h
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  unfold seq; omega

lemma seq_lt_succ (n : ℕ) : seq f g n < seq f g (n + 1) := by
  by_contra hc
  push Not at hc
  have hfree := (next_spec f g (terms f g (n + 1))).1
  change excluded f g (terms f g (n + 1)) (seq f g (n + 1)) = false at hfree
  have hsub : ∀ y ∈ terms f g n, y ∈ terms f g (n + 1) := by
    intro y hy; rw [terms_succ]; exact List.mem_append_left _ hy
  rcases Nat.lt_or_eq_of_le hc with hlt | heq
  · have := excluded_of_sublist f g hsub ((next_spec f g (terms f g n)).2 _ hlt)
    rw [this] at hfree; exact absurd hfree (by simp)
  · have hmem : seq f g (n + 1) ∈ terms f g (n + 1) := by
      rw [heq, terms_succ]; simp
    have : excluded f g (terms f g (n + 1)) (seq f g (n + 1)) = true := by
      unfold excluded
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
      exact Or.inr ⟨_, hmem, by simp⟩
    rw [this] at hfree; exact absurd hfree (by simp)

lemma seq_strictMono : StrictMono (seq f g) := strictMono_nat_of_lt_succ (seq_lt_succ f g)

lemma le_seq (n : ℕ) : n + 1 ≤ seq f g n := by
  induction n with
  | zero => exact seq_pos f g 0
  | succ n ih => have := seq_lt_succ f g n; omega

/-- Membership in the sequence, the way the guide entry describes it: `x ≥ 1` and no
smaller term `y` has `f y = x` or `g y = x`. -/
theorem mem_range_iff (x : ℕ) :
    x ∈ Set.range (seq f g) ↔
      1 ≤ x ∧ ∀ y, y < x → y ∈ Set.range (seq f g) → f y ≠ x ∧ g y ≠ x := by
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨seq_pos f g n, ?_⟩
    rintro y hy ⟨m, rfl⟩
    have hmn : m < n := (seq_strictMono f g).lt_iff_lt.1 hy
    have hmem : seq f g m ∈ terms f g n := (mem_terms f g).2 ⟨m, hmn, rfl⟩
    have hfree := (next_spec f g (terms f g n)).1
    change excluded f g (terms f g n) (seq f g n) = false at hfree
    unfold excluded at hfree
    simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.or_eq_true, beq_iff_eq] at hfree
    have := hfree.2 _ hmem
    exact ⟨fun h => this (Or.inl (Or.inr h.symm)), fun h => this (Or.inr h.symm)⟩
  · rintro ⟨hx1, hx⟩
    have hex : ∃ n, x ≤ seq f g n := ⟨x, by have := le_seq f g x; omega⟩
    classical
    let n := Nat.find hex
    have hn : x ≤ seq f g n := Nat.find_spec hex
    have hlt : ∀ m < n, seq f g m < x := fun m hm => by
      have := Nat.find_min hex hm; omega
    refine ⟨n, le_antisymm ?_ hn⟩
    by_contra hc
    push Not at hc
    have hexc := (next_spec f g (terms f g n)).2 x hc
    unfold excluded at hexc
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hexc
    rcases hexc with h0 | ⟨y, hy, hxy⟩
    · omega
    · obtain ⟨m, hm, rfl⟩ := (mem_terms f g).1 hy
      have hmx := hlt m hm
      have := hx _ hmx ⟨m, rfl⟩
      rcases hxy with (h | h) | h
      · omega
      · exact this.1 h.symm
      · exact this.2 h.symm

lemma mem_range_iff_mem_terms (x : ℕ) : x ∈ Set.range (seq f g) ↔ x ∈ terms f g x := by
  rw [mem_terms]
  constructor
  · rintro ⟨m, rfl⟩; exact ⟨m, by have := le_seq f g m; omega, rfl⟩
  · rintro ⟨m, -, h⟩; exact ⟨m, h⟩

instance decMem : DecidablePred (· ∈ Set.range (seq f g)) :=
  fun x => decidable_of_iff _ (mem_range_iff_mem_terms f g x).symm

/-- `n` has no preimage among positive integers below it. -/
def NoPre (n : ℕ) : Prop := ∀ y, 1 ≤ y → y < n → f y ≠ n ∧ g y ≠ n

lemma mem_of_noPre {n : ℕ} (h1 : 1 ≤ n) (h : NoPre f g n) : n ∈ Set.range (seq f g) :=
  (mem_range_iff f g n).2 ⟨h1, fun y hy hmem => h y ((mem_range_iff f g y).1 hmem).1 hy⟩

lemma not_mem_of_pre {n y : ℕ} (hy : y ∈ Set.range (seq f g)) (hyn : y < n)
    (h : f y = n ∨ g y = n) : n ∉ Set.range (seq f g) := by
  intro hn
  have := ((mem_range_iff f g n).1 hn).2 y hyn hy
  rcases h with h | h
  · exact this.1 h
  · exact this.2 h

/-- Gap lemma: if every "first gap" `d` after any `x` lies in `T`, then every difference of
the increasing enumeration `s` of `p` lies in `T`. -/
lemma gap_mem (s : ℕ → ℕ) (hs : StrictMono s) (p : ℕ → Prop) (hp : ∀ x, p x ↔ x ∈ Set.range s)
    (T : Set ℕ)
    (hT : ∀ x d, p x → 0 < d → p (x + d) → (∀ e, 0 < e → e < d → ¬ p (x + e)) → d ∈ T)
    (n : ℕ) : s (n + 1) - s n ∈ T := by
  have hlt : s n < s (n + 1) := hs (by omega)
  apply hT (s n) (s (n + 1) - s n) ((hp _).2 ⟨n, rfl⟩) (by omega)
  · rw [hp, show s n + (s (n + 1) - s n) = s (n + 1) by omega]; exact ⟨_, rfl⟩
  · intro e he1 he2 hpe
    obtain ⟨k, hk⟩ := (hp _).1 hpe
    have h1 : n < k := hs.lt_iff_lt.1 (by omega)
    have h2 : k < n + 1 := hs.lt_iff_lt.1 (by omega)
    omega

/-- The first gap is at most the position of any witness. -/
lemma first_gap_le (p : ℕ → Prop) {x d e : ℕ} (he : 0 < e) (hpe : p (x + e))
    (hfirst : ∀ e, 0 < e → e < d → ¬ p (x + e)) : d ≤ e := by
  by_contra hc; exact hfirst e he (by omega) hpe

/-- A set with a witness in every window `(x, x + D]` is infinite. -/
lemma infinite_of_window (p : ℕ → Prop) (D : ℕ) (h : ∀ x, ∃ e, 0 < e ∧ e ≤ D ∧ p (x + e)) :
    (Set.ofPred p).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨e, he, -, hp⟩ := h a
  exact ⟨a + e, hp, by omega⟩

/-- The complement (positive integers not in the sequence). -/
def IsCompl (x : ℕ) : Prop := 0 < x ∧ x ∉ Set.range (seq f g)

instance : DecidablePred (IsCompl f g) := fun x => by unfold IsCompl; infer_instance

lemma compl_infinite (hf : ∀ y, 1 ≤ y → y < f y) : (Set.ofPred (IsCompl f g)).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  have h1 := seq_pos f g a
  have h2 := le_seq f g a
  have h3 := hf _ h1
  refine ⟨f (seq f g a), ⟨by omega, not_mem_of_pre f g ⟨a, rfl⟩ h3 (Or.inl rfl)⟩, by omega⟩

lemma compl_gap_mem (hf : ∀ y, 1 ≤ y → y < f y) (T : Set ℕ)
    (hT : ∀ x d, IsCompl f g x → 0 < d → IsCompl f g (x + d) →
      (∀ e, 0 < e → e < d → ¬ IsCompl f g (x + e)) → d ∈ T) (n : ℕ) :
    Nat.nth (IsCompl f g) (n + 1) - Nat.nth (IsCompl f g) n ∈ T := by
  have hinf := compl_infinite f g hf
  exact gap_mem _ (Nat.nth_strictMono hinf) _
    (fun x => ⟨fun hx => ⟨_, Nat.nth_count hx⟩, fun ⟨k, hk⟩ => hk ▸ Nat.nth_mem_of_infinite hinf k⟩)
    T hT n

end Avoid


namespace Avoid

lemma compl_of_pre (f g : ℕ → ℕ) {n y : ℕ} (hn : 0 < n) (hy1 : 1 ≤ y) (hyn : y < n) (hy : NoPre f g y)
    (h : f y = n ∨ g y = n) : IsCompl f g n :=
  ⟨hn, not_mem_of_pre f g (mem_of_noPre f g hy1 hy) hyn h⟩

end Avoid

/-! ### Level-1 toolkit: valuation parities

The chain lemmas say that membership on one residue class is the parity of a `p`-adic valuation.
These lemmas let a case split on residues read such parities off linear expressions. -/

namespace Lvl1

lemma val2_q (a β : ℕ) : padicValNat 2 (2 ^ a * 3 ^ β) = a := by
  rw [padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (fun h => by
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h; omega)]
  simp

lemma val3_q (a β : ℕ) : padicValNat 3 (2 ^ a * 3 ^ β) = β := by
  rw [padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (fun h => by
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h; omega)]
  simp

/-- Two expressions with a common multiple have 2-adic valuations that differ by a known amount. -/
lemma val2_rel (a1 β1 a2 β2 q1 q2 t1 t2 : ℕ) (hq1 : q1 = 2 ^ a1 * 3 ^ β1)
    (hq2 : q2 = 2 ^ a2 * 3 ^ β2) (h : q1 * t1 = q2 * t2) (h1 : 0 < t1) (h2 : 0 < t2) :
    a1 + padicValNat 2 t1 = a2 + padicValNat 2 t2 := by
  have e1 : padicValNat 2 (q1 * t1) = a1 + padicValNat 2 t1 := by
    rw [padicValNat.mul (by rw [hq1]; positivity) (by omega), hq1, val2_q]
  have e2 : padicValNat 2 (q2 * t2) = a2 + padicValNat 2 t2 := by
    rw [padicValNat.mul (by rw [hq2]; positivity) (by omega), hq2, val2_q]
  rw [← e1, ← e2, h]

lemma val3_rel (a1 β1 a2 β2 q1 q2 t1 t2 : ℕ) (hq1 : q1 = 2 ^ a1 * 3 ^ β1)
    (hq2 : q2 = 2 ^ a2 * 3 ^ β2) (h : q1 * t1 = q2 * t2) (h1 : 0 < t1) (h2 : 0 < t2) :
    β1 + padicValNat 3 t1 = β2 + padicValNat 3 t2 := by
  have e1 : padicValNat 3 (q1 * t1) = β1 + padicValNat 3 t1 := by
    rw [padicValNat.mul (by rw [hq1]; positivity) (by omega), hq1, val3_q]
  have e2 : padicValNat 3 (q2 * t2) = β2 + padicValNat 3 t2 := by
    rw [padicValNat.mul (by rw [hq2]; positivity) (by omega), hq2, val3_q]
  rw [← e1, ← e2, h]

lemma val2_exact (j P t u : ℕ) (hP : P = 2 ^ j) (ht : t = P * u) (hu : u % 2 = 1) :
    padicValNat 2 t = j := by
  subst hP ht
  rw [padicValNat.mul (by positivity) (by rintro rfl; simp at hu), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega)]
  simp

lemma val3_exact (j P t u : ℕ) (hP : P = 3 ^ j) (ht : t = P * u) (hu : u % 3 ≠ 0) :
    padicValNat 3 t = j := by
  subst hP ht
  rw [padicValNat.mul (by positivity) (by rintro rfl; simp at hu), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega)]
  simp

lemma val2_even (j P t u : ℕ) (hj : j % 2 = 0) (hP : P = 2 ^ j) (ht : t = P * u)
    (hu : u % 2 = 1) : padicValNat 2 t % 2 = 0 := by
  rw [val2_exact j P t u hP ht hu]; exact hj

lemma val2_odd (j P t u : ℕ) (hj : j % 2 = 1) (hP : P = 2 ^ j) (ht : t = P * u)
    (hu : u % 2 = 1) : padicValNat 2 t % 2 = 1 := by
  rw [val2_exact j P t u hP ht hu]; exact hj

lemma val3_even (j P t u : ℕ) (hj : j % 2 = 0) (hP : P = 3 ^ j) (ht : t = P * u)
    (hu : u % 3 ≠ 0) : padicValNat 3 t % 2 = 0 := by
  rw [val3_exact j P t u hP ht hu]; exact hj

lemma val3_odd (j P t u : ℕ) (hj : j % 2 = 1) (hP : P = 3 ^ j) (ht : t = P * u)
    (hu : u % 3 ≠ 0) : padicValNat 3 t % 2 = 1 := by
  rw [val3_exact j P t u hP ht hu]; exact hj

end Lvl1

namespace A325497

open Avoid

/-- First map in the name of A077477. -/
def f (y : ℕ) : ℕ := 2 * y + 1

/-- Second map in the name of A077477. -/
def g (y : ℕ) : ℕ := 3 * y + 1

/-- OEIS A077477 (offset 1): Least positive integers not excluded by the rule that if n is present then 2n+1 and 3n+1 are not allowed. -/
def A077477 (n : ℕ) : ℕ := seq f g (n - 1)

example : (List.range' 1 40).map A077477 = [1, 2, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 22, 24, 26, 27, 30, 32, 35, 36, 38, 39, 40, 42, 44, 47, 48, 50, 51, 52, 54, 56, 57, 58, 59, 60, 62, 63, 64] := by decide +kernel

/-- OEIS A325422 (offset 1): the positive integers not in A077477, in increasing order. -/
noncomputable def A325422 (n : ℕ) : ℕ := Nat.nth (IsCompl f g) (n - 1)

lemma range_A077477 : Set.range A077477 = Set.range (seq f g) := by
  ext x; constructor
  · rintro ⟨n, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨n, rfl⟩; exact ⟨n + 1, by simp [A077477]⟩

/-- `IsCompl f g` is exactly "positive and not a term of A077477". -/
lemma isCompl_iff (x : ℕ) : IsCompl f g x ↔ 0 < x ∧ x ∉ Set.range A077477 := by
  rw [range_A077477]; rfl

lemma A325422_1 : A325422 1 = 3 := by
  unfold A325422; rw [show 1 - 1 = Nat.count (IsCompl f g) 3 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325422_2 : A325422 2 = 4 := by
  unfold A325422; rw [show 2 - 1 = Nat.count (IsCompl f g) 4 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325422_3 : A325422 3 = 5 := by
  unfold A325422; rw [show 3 - 1 = Nat.count (IsCompl f g) 5 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325422_4 : A325422 4 = 7 := by
  unfold A325422; rw [show 4 - 1 = Nat.count (IsCompl f g) 7 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325422_5 : A325422 5 = 13 := by
  unfold A325422; rw [show 5 - 1 = Nat.count (IsCompl f g) 13 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325422_6 : A325422 6 = 17 := by
  unfold A325422; rw [show 6 - 1 = Nat.count (IsCompl f g) 17 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325422_7 : A325422 7 = 19 := by
  unfold A325422; rw [show 7 - 1 = Nat.count (IsCompl f g) 19 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325422_8 : A325422 8 = 21 := by
  unfold A325422; rw [show 8 - 1 = Nat.count (IsCompl f g) 21 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325422_9 : A325422 9 = 23 := by
  unfold A325422; rw [show 9 - 1 = Nat.count (IsCompl f g) 23 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325422_10 : A325422 10 = 25 := by
  unfold A325422; rw [show 10 - 1 = Nat.count (IsCompl f g) 25 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325422_11 : A325422 11 = 28 := by
  unfold A325422; rw [show 11 - 1 = Nat.count (IsCompl f g) 28 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325422_12 : A325422 12 = 29 := by
  unfold A325422; rw [show 12 - 1 = Nat.count (IsCompl f g) 29 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325422_13 : A325422 13 = 31 := by
  unfold A325422; rw [show 13 - 1 = Nat.count (IsCompl f g) 31 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325422_14 : A325422 14 = 33 := by
  unfold A325422; rw [show 14 - 1 = Nat.count (IsCompl f g) 33 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325422_15 : A325422 15 = 34 := by
  unfold A325422; rw [show 15 - 1 = Nat.count (IsCompl f g) 34 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325422_16 : A325422 16 = 37 := by
  unfold A325422; rw [show 16 - 1 = Nat.count (IsCompl f g) 37 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)

/-- OEIS A325497 (offset 1): the difference sequence of A325422. -/
noncomputable def A325497 (n : ℕ) : ℕ := A325422 (n + 1) - A325422 n

example : A325497 1 = 1 := by rw [A325497, A325422_2, A325422_1]
example : A325497 2 = 1 := by rw [A325497, A325422_3, A325422_2]
example : A325497 3 = 2 := by rw [A325497, A325422_4, A325422_3]
example : A325497 4 = 6 := by rw [A325497, A325422_5, A325422_4]
example : A325497 5 = 4 := by rw [A325497, A325422_6, A325422_5]
example : A325497 6 = 2 := by rw [A325497, A325422_7, A325422_6]
example : A325497 7 = 2 := by rw [A325497, A325422_8, A325422_7]
example : A325497 8 = 2 := by rw [A325497, A325422_9, A325422_8]
example : A325497 9 = 2 := by rw [A325497, A325422_10, A325422_9]
example : A325497 10 = 3 := by rw [A325497, A325422_11, A325422_10]
example : A325497 11 = 1 := by rw [A325497, A325422_12, A325422_11]
example : A325497 12 = 2 := by rw [A325497, A325422_13, A325422_12]
example : A325497 13 = 2 := by rw [A325497, A325422_14, A325422_13]
example : A325497 14 = 1 := by rw [A325497, A325422_15, A325422_14]
example : A325497 15 = 3 := by rw [A325497, A325422_16, A325422_15]

lemma compl_ge (x : ℕ) (hx : IsCompl f g x) : 3 ≤ x := by
  by_contra hc
  interval_cases x <;> revert hx <;> decide +kernel


/-- Membership in the base sequence. -/
abbrev Mem (n : ℕ) : Prop := n ∈ Set.range (seq f g)

/-- A number with no preimage under either map is a member. -/
lemma mem_free {n : ℕ} (h1 : 1 ≤ n) (hf : n % 2 ≠ 1) (hg : n % 3 ≠ 1) : Mem n :=
  mem_of_noPre f g h1 (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)

/-- A number whose only preimage is a non-member is a member. -/
lemma mem_in1 {n p : ℕ} (h1 : 1 ≤ n) (hp : ¬ Mem p)
    (hu : ∀ y, y < n → (f y = n ∨ g y = n) → y = p) : Mem n :=
  (mem_range_iff f g n).2 ⟨h1, fun y hy hm =>
    ⟨fun hF => hp (hu y hy (Or.inl hF) ▸ hm), fun hF => hp (hu y hy (Or.inr hF) ▸ hm)⟩⟩

/-- A number whose two preimages are non-members is a member. -/
lemma mem_in2 {n p q : ℕ} (h1 : 1 ≤ n) (hp : ¬ Mem p) (hq : ¬ Mem q)
    (hu : ∀ y, y < n → (f y = n ∨ g y = n) → y = p ∨ y = q) : Mem n :=
  (mem_range_iff f g n).2 ⟨h1, fun y hy hm =>
    ⟨fun hF => (hu y hy (Or.inl hF)).elim (fun e => hp (e ▸ hm)) (fun e => hq (e ▸ hm)),
     fun hF => (hu y hy (Or.inr hF)).elim (fun e => hp (e ▸ hm)) (fun e => hq (e ▸ hm))⟩⟩

/-- Chain lemma at the fixed point of `y ↦ 2y+1`: on the class `5 mod 6`, membership is the
parity of the exponent of 2 in `n + 1`. -/
theorem chain2 : ∀ n, 2 ≤ n → n % 6 = 5 → (Mem n ↔ padicValNat 2 (n + 1) % 2 = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hc
    obtain ⟨y, hy⟩ : ∃ y, n + 0 = 2 * y + 1 := ⟨(n + 0 - 1) / 2, by omega⟩
    have hy1 : 1 ≤ y := by omega
    have hyn : y < n := by omega
    have hstep : Mem n ↔ ¬ Mem y := by
      constructor
      · intro hm hmy
        exact (((mem_range_iff f g n).1 hm).2 y hyn hmy).1 (by simp only [f]; omega)
      · intro hmy
        refine (mem_range_iff f g n).2 ⟨by omega, fun y' hy' hm' => ⟨fun hF => ?_, fun hF => ?_⟩⟩
        · simp only [f] at hF
          have e : y' = y := by omega
          subst e
          exact hmy hm'
        · simp only [g] at hF
          omega
    have hval := Lvl1.val2_rel 0 0 1 0 1 2 (n + 1) (y + 1) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    by_cases hpar : (y + 1) % 2 = 0
    · have hi := ih y hyn (by omega) (by omega)
      rw [hstep, hi]
      constructor <;> intro h <;> omega
    · have hfree : Mem y := mem_free hy1 (by omega) (by omega)
      have hv0 : padicValNat 2 (y + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
      rw [hstep]
      exact ⟨fun h => absurd hfree h, fun h => by omega⟩

lemma chain2_not (n : ℕ) (hn : 2 ≤ n) (hc : n % 6 = 5) (hv : padicValNat 2 (n + 1) % 2 = 1) : ¬ Mem n :=
  fun h => by have := (chain2 n hn hc).1 h; omega

/-- What has to be shown at a non-member `x`: the next non-member is within reach, and not at
an excluded distance. -/
abbrev Claim (x : ℕ) : Prop :=
  (∃ e, 0 < e ∧ e ≤ 6 ∧ IsCompl f g (x + e)) ∧
    ((∃ e, 0 < e ∧ e < 5 ∧ IsCompl f g (x + e)) ∨ ¬ IsCompl f g (x + 5))

lemma leaf_6_0 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 6 = 0) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 6 * k + 60 := ⟨(x - 60) / 6, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (3 * k + 33)) with hP2 | hP2
  · have m6_60 : Mem (6 * k + 60) := mem_free (by omega) (by omega) (by omega)
    exact absurd m6_60 hx.2
  · have m6_60 : Mem (6 * k + 60) := mem_free (by omega) (by omega) (by omega)
    exact absurd m6_60 hx.2

lemma leaf_12_1 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 12 = 1) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 12 * k + 61 := ⟨(x - 61) / 12, by omega⟩
  have n12_65 : ¬ Mem (12 * k + 61 + 4) := chain2_not (12 * k + 61 + 4) (by omega) (by omega) (Lvl1.val2_odd 1 2 (12 * k + 61 + 4 + 1) (6 * k + 33) (by norm_num) (by norm_num) (by omega) (by omega))
  exact ⟨⟨4, by omega, by omega, ⟨by omega, n12_65⟩⟩, Or.inl ⟨4, by omega, by omega, ⟨by omega, n12_65⟩⟩⟩

lemma leaf_12_7 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 12 = 7) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 12 * k + 67 := ⟨(x - 67) / 12, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (3 * k + 18)) with hP2 | hP2
  · have m6_36 : Mem (6 * k + 36) := mem_free (by omega) (by omega) (by omega)
    have n12_73 : ¬ Mem (12 * k + 67 + 6) := not_mem_of_pre f g m6_36 (by omega) (Or.inl (by simp only [f]; omega))
    have m12_72 : Mem (12 * k + 67 + 5) := mem_free (by omega) (by omega) (by omega)
    exact ⟨⟨6, by omega, by omega, ⟨by omega, n12_73⟩⟩, Or.inr (fun h => h.2 m12_72)⟩
  · have n12_71 : ¬ Mem (12 * k + 67 + 4) := chain2_not (12 * k + 67 + 4) (by omega) (by omega) (by have := Lvl1.val2_rel 0 0 2 0 1 4 (12 * k + 67 + 4 + 1) (3 * k + 18) (by norm_num) (by norm_num) (by omega) (by omega) (by omega); omega)
    exact ⟨⟨4, by omega, by omega, ⟨by omega, n12_71⟩⟩, Or.inl ⟨4, by omega, by omega, ⟨by omega, n12_71⟩⟩⟩

lemma leaf_6_2 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 6 = 2) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 6 * k + 62 := ⟨(x - 62) / 6, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (3 * k + 33)) with hP2 | hP2
  · have m6_62 : Mem (6 * k + 62) := mem_free (by omega) (by omega) (by omega)
    exact absurd m6_62 hx.2
  · have m6_62 : Mem (6 * k + 62) := mem_free (by omega) (by omega) (by omega)
    exact absurd m6_62 hx.2

lemma leaf_12_3 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 12 = 3) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 12 * k + 63 := ⟨(x - 63) / 12, by omega⟩
  have n12_65 : ¬ Mem (12 * k + 63 + 2) := chain2_not (12 * k + 63 + 2) (by omega) (by omega) (Lvl1.val2_odd 1 2 (12 * k + 63 + 2 + 1) (6 * k + 33) (by norm_num) (by norm_num) (by omega) (by omega))
  exact ⟨⟨2, by omega, by omega, ⟨by omega, n12_65⟩⟩, Or.inl ⟨2, by omega, by omega, ⟨by omega, n12_65⟩⟩⟩

lemma leaf_12_9 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 12 = 9) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 12 * k + 69 := ⟨(x - 69) / 12, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (3 * k + 18)) with hP2 | hP2
  · have m6_36 : Mem (6 * k + 36) := mem_free (by omega) (by omega) (by omega)
    have n12_73 : ¬ Mem (12 * k + 69 + 4) := not_mem_of_pre f g m6_36 (by omega) (Or.inl (by simp only [f]; omega))
    exact ⟨⟨4, by omega, by omega, ⟨by omega, n12_73⟩⟩, Or.inl ⟨4, by omega, by omega, ⟨by omega, n12_73⟩⟩⟩
  · have n12_71 : ¬ Mem (12 * k + 69 + 2) := chain2_not (12 * k + 69 + 2) (by omega) (by omega) (by have := Lvl1.val2_rel 0 0 2 0 1 4 (12 * k + 69 + 2 + 1) (3 * k + 18) (by norm_num) (by norm_num) (by omega) (by omega) (by omega); omega)
    exact ⟨⟨2, by omega, by omega, ⟨by omega, n12_71⟩⟩, Or.inl ⟨2, by omega, by omega, ⟨by omega, n12_71⟩⟩⟩

lemma leaf_12_4 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 12 = 4) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 12 * k + 64 := ⟨(x - 64) / 12, by omega⟩
  have n12_65 : ¬ Mem (12 * k + 64 + 1) := chain2_not (12 * k + 64 + 1) (by omega) (by omega) (Lvl1.val2_odd 1 2 (12 * k + 64 + 1 + 1) (6 * k + 33) (by norm_num) (by norm_num) (by omega) (by omega))
  exact ⟨⟨1, by omega, by omega, ⟨by omega, n12_65⟩⟩, Or.inl ⟨1, by omega, by omega, ⟨by omega, n12_65⟩⟩⟩

lemma leaf_12_10 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 12 = 10) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 12 * k + 70 := ⟨(x - 70) / 12, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (3 * k + 18)) with hP2 | hP2
  · have m6_36 : Mem (6 * k + 36) := mem_free (by omega) (by omega) (by omega)
    have n12_73 : ¬ Mem (12 * k + 70 + 3) := not_mem_of_pre f g m6_36 (by omega) (Or.inl (by simp only [f]; omega))
    exact ⟨⟨3, by omega, by omega, ⟨by omega, n12_73⟩⟩, Or.inl ⟨3, by omega, by omega, ⟨by omega, n12_73⟩⟩⟩
  · have n12_71 : ¬ Mem (12 * k + 70 + 1) := chain2_not (12 * k + 70 + 1) (by omega) (by omega) (by have := Lvl1.val2_rel 0 0 2 0 1 4 (12 * k + 70 + 1 + 1) (3 * k + 18) (by norm_num) (by norm_num) (by omega) (by omega) (by omega); omega)
    exact ⟨⟨1, by omega, by omega, ⟨by omega, n12_71⟩⟩, Or.inl ⟨1, by omega, by omega, ⟨by omega, n12_71⟩⟩⟩

lemma leaf_36_5 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 36 = 5) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 36 * k + 77 := ⟨(x - 77) / 36, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (9 * k + 21)) with hP2 | hP2
  · have m12_26 : Mem (12 * k + 26) := mem_free (by omega) (by omega) (by omega)
    have n36_79 : ¬ Mem (36 * k + 77 + 2) := not_mem_of_pre f g m12_26 (by omega) (Or.inr (by simp only [g]; omega))
    exact ⟨⟨2, by omega, by omega, ⟨by omega, n36_79⟩⟩, Or.inl ⟨2, by omega, by omega, ⟨by omega, n36_79⟩⟩⟩
  · have m12_26 : Mem (12 * k + 26) := mem_free (by omega) (by omega) (by omega)
    have n36_79 : ¬ Mem (36 * k + 77 + 2) := not_mem_of_pre f g m12_26 (by omega) (Or.inr (by simp only [g]; omega))
    exact ⟨⟨2, by omega, by omega, ⟨by omega, n36_79⟩⟩, Or.inl ⟨2, by omega, by omega, ⟨by omega, n36_79⟩⟩⟩

lemma leaf_36_17 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 36 = 17) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 36 * k + 89 := ⟨(x - 89) / 36, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (9 * k + 24)) with hP2 | hP2
  · have m12_30 : Mem (12 * k + 30) := mem_free (by omega) (by omega) (by omega)
    have n36_91 : ¬ Mem (36 * k + 89 + 2) := not_mem_of_pre f g m12_30 (by omega) (Or.inr (by simp only [g]; omega))
    exact ⟨⟨2, by omega, by omega, ⟨by omega, n36_91⟩⟩, Or.inl ⟨2, by omega, by omega, ⟨by omega, n36_91⟩⟩⟩
  · have m12_30 : Mem (12 * k + 30) := mem_free (by omega) (by omega) (by omega)
    have n36_91 : ¬ Mem (36 * k + 89 + 2) := not_mem_of_pre f g m12_30 (by omega) (Or.inr (by simp only [g]; omega))
    exact ⟨⟨2, by omega, by omega, ⟨by omega, n36_91⟩⟩, Or.inl ⟨2, by omega, by omega, ⟨by omega, n36_91⟩⟩⟩

lemma leaf_36_29 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 36 = 29) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 36 * k + 65 := ⟨(x - 65) / 36, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (9 * k + 18)) with hP2 | hP2
  · have n6_11 : ¬ Mem (6 * k + 11) := chain2_not (6 * k + 11) (by omega) (by omega) (by have := Lvl1.val2_rel 1 1 2 0 6 4 (6 * k + 11 + 1) (9 * k + 18) (by norm_num) (by norm_num) (by omega) (by omega) (by omega); omega)
    have m18_34 : Mem (18 * k + 34) := mem_in1 (by omega) n6_11 (fun y _ h => by simp only [f, g] at h; omega)
    have n36_69 : ¬ Mem (36 * k + 65 + 4) := not_mem_of_pre f g m18_34 (by omega) (Or.inl (by simp only [f]; omega))
    exact ⟨⟨4, by omega, by omega, ⟨by omega, n36_69⟩⟩, Or.inl ⟨4, by omega, by omega, ⟨by omega, n36_69⟩⟩⟩
  · have n36_71 : ¬ Mem (36 * k + 65 + 6) := chain2_not (36 * k + 65 + 6) (by omega) (by omega) (by have := Lvl1.val2_rel 0 0 2 0 1 4 (36 * k + 65 + 6 + 1) (9 * k + 18) (by norm_num) (by norm_num) (by omega) (by omega) (by omega); omega)
    have n12_23 : ¬ Mem (12 * k + 23) := chain2_not (12 * k + 23) (by omega) (by omega) (by have := Lvl1.val2_rel 0 1 2 0 3 4 (12 * k + 23 + 1) (9 * k + 18) (by norm_num) (by norm_num) (by omega) (by omega) (by omega); omega)
    have m36_70 : Mem (36 * k + 65 + 5) := mem_in1 (by omega) n12_23 (fun y _ h => by simp only [f, g] at h; omega)
    exact ⟨⟨6, by omega, by omega, ⟨by omega, n36_71⟩⟩, Or.inr (fun h => h.2 m36_70)⟩

lemma leaf_12_11 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 12 = 11) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 12 * k + 71 := ⟨(x - 71) / 12, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (3 * k + 18)) with hP2 | hP2
  · have m12_71 : Mem (12 * k + 71) := (chain2 (12 * k + 71) (by omega) (by omega)).2 (by have := Lvl1.val2_rel 0 0 2 0 1 4 (12 * k + 71 + 1) (3 * k + 18) (by norm_num) (by norm_num) (by omega) (by omega) (by omega); omega)
    exact absurd m12_71 hx.2
  · have m6_36 : Mem (6 * k + 36) := mem_free (by omega) (by omega) (by omega)
    have n12_73 : ¬ Mem (12 * k + 71 + 2) := not_mem_of_pre f g m6_36 (by omega) (Or.inl (by simp only [f]; omega))
    exact ⟨⟨2, by omega, by omega, ⟨by omega, n12_73⟩⟩, Or.inl ⟨2, by omega, by omega, ⟨by omega, n12_73⟩⟩⟩

lemma core (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) : Claim x := by
  rcases (by omega : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5) with h | h | h | h | h | h
  · exact leaf_6_0 x hx hx0 h
  · rcases (by omega : x % 12 = 1 ∨ x % 12 = 7) with h | h
    · exact leaf_12_1 x hx hx0 h
    · exact leaf_12_7 x hx hx0 h
  · exact leaf_6_2 x hx hx0 h
  · rcases (by omega : x % 12 = 3 ∨ x % 12 = 9) with h | h
    · exact leaf_12_3 x hx hx0 h
    · exact leaf_12_9 x hx hx0 h
  · rcases (by omega : x % 12 = 4 ∨ x % 12 = 10) with h | h
    · exact leaf_12_4 x hx hx0 h
    · exact leaf_12_10 x hx hx0 h
  · rcases (by omega : x % 12 = 5 ∨ x % 12 = 11) with h | h
    · rcases (by omega : x % 36 = 5 ∨ x % 36 = 17 ∨ x % 36 = 29) with h | h | h
      · exact leaf_36_5 x hx hx0 h
      · exact leaf_36_17 x hx hx0 h
      · exact leaf_36_29 x hx hx0 h
    · exact leaf_12_11 x hx hx0 h

lemma s1 : Mem 1 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s2 : Mem 2 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s3 : ¬ Mem 3 := not_mem_of_pre f g s1 (by norm_num) (Or.inl (by norm_num [f]))
lemma s4 : ¬ Mem 4 := not_mem_of_pre f g s1 (by norm_num) (Or.inr (by norm_num [g]))
lemma s5 : ¬ Mem 5 := not_mem_of_pre f g s2 (by norm_num) (Or.inl (by norm_num [f]))
lemma s6 : Mem 6 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s7 : ¬ Mem 7 := not_mem_of_pre f g s2 (by norm_num) (Or.inr (by norm_num [g]))
lemma s8 : Mem 8 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s9 : Mem 9 := mem_in1 (by norm_num) s4 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s10 : Mem 10 := mem_in1 (by norm_num) s3 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s11 : Mem 11 := mem_in1 (by norm_num) s5 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s12 : Mem 12 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s13 : ¬ Mem 13 := not_mem_of_pre f g s6 (by norm_num) (Or.inl (by norm_num [f]))
lemma s14 : Mem 14 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s15 : Mem 15 := mem_in1 (by norm_num) s7 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s16 : Mem 16 := mem_in1 (by norm_num) s5 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s17 : ¬ Mem 17 := not_mem_of_pre f g s8 (by norm_num) (Or.inl (by norm_num [f]))
lemma s18 : Mem 18 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s19 : ¬ Mem 19 := not_mem_of_pre f g s9 (by norm_num) (Or.inl (by norm_num [f]))
lemma s20 : Mem 20 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s21 : ¬ Mem 21 := not_mem_of_pre f g s10 (by norm_num) (Or.inl (by norm_num [f]))
lemma s22 : Mem 22 := mem_in1 (by norm_num) s7 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s23 : ¬ Mem 23 := not_mem_of_pre f g s11 (by norm_num) (Or.inl (by norm_num [f]))
lemma s24 : Mem 24 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s25 : ¬ Mem 25 := not_mem_of_pre f g s12 (by norm_num) (Or.inl (by norm_num [f]))
lemma s26 : Mem 26 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s27 : Mem 27 := mem_in1 (by norm_num) s13 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s28 : ¬ Mem 28 := not_mem_of_pre f g s9 (by norm_num) (Or.inr (by norm_num [g]))
lemma s29 : ¬ Mem 29 := not_mem_of_pre f g s14 (by norm_num) (Or.inl (by norm_num [f]))
lemma s30 : Mem 30 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s31 : ¬ Mem 31 := not_mem_of_pre f g s15 (by norm_num) (Or.inl (by norm_num [f]))
lemma s32 : Mem 32 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s33 : ¬ Mem 33 := not_mem_of_pre f g s16 (by norm_num) (Or.inl (by norm_num [f]))
lemma s34 : ¬ Mem 34 := not_mem_of_pre f g s11 (by norm_num) (Or.inr (by norm_num [g]))
lemma s35 : Mem 35 := mem_in1 (by norm_num) s17 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s36 : Mem 36 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s37 : ¬ Mem 37 := not_mem_of_pre f g s18 (by norm_num) (Or.inl (by norm_num [f]))
lemma s38 : Mem 38 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s39 : Mem 39 := mem_in1 (by norm_num) s19 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s40 : Mem 40 := mem_in1 (by norm_num) s13 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s41 : ¬ Mem 41 := not_mem_of_pre f g s20 (by norm_num) (Or.inl (by norm_num [f]))
lemma s42 : Mem 42 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s43 : ¬ Mem 43 := not_mem_of_pre f g s14 (by norm_num) (Or.inr (by norm_num [g]))
lemma s44 : Mem 44 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s45 : ¬ Mem 45 := not_mem_of_pre f g s22 (by norm_num) (Or.inl (by norm_num [f]))
lemma s46 : ¬ Mem 46 := not_mem_of_pre f g s15 (by norm_num) (Or.inr (by norm_num [g]))
lemma s47 : Mem 47 := mem_in1 (by norm_num) s23 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s48 : Mem 48 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s49 : ¬ Mem 49 := not_mem_of_pre f g s24 (by norm_num) (Or.inl (by norm_num [f]))
lemma s50 : Mem 50 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s51 : Mem 51 := mem_in1 (by norm_num) s25 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s52 : Mem 52 := mem_in1 (by norm_num) s17 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s53 : ¬ Mem 53 := not_mem_of_pre f g s26 (by norm_num) (Or.inl (by norm_num [f]))
lemma s54 : Mem 54 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s55 : ¬ Mem 55 := not_mem_of_pre f g s27 (by norm_num) (Or.inl (by norm_num [f]))
lemma s56 : Mem 56 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s57 : Mem 57 := mem_in1 (by norm_num) s28 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s58 : Mem 58 := mem_in1 (by norm_num) s19 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s59 : Mem 59 := mem_in1 (by norm_num) s29 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s60 : Mem 60 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s61 : ¬ Mem 61 := not_mem_of_pre f g s30 (by norm_num) (Or.inl (by norm_num [f]))
lemma s62 : Mem 62 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s63 : Mem 63 := mem_in1 (by norm_num) s31 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s64 : Mem 64 := mem_in1 (by norm_num) s21 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s65 : ¬ Mem 65 := not_mem_of_pre f g s32 (by norm_num) (Or.inl (by norm_num [f]))
lemma s66 : Mem 66 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s67 : ¬ Mem 67 := not_mem_of_pre f g s22 (by norm_num) (Or.inr (by norm_num [g]))

lemma core_small (x : ℕ) (hx : IsCompl f g x) (hx0 : x < 60) : Claim x := by
  interval_cases x
  · exact absurd hx.1 (by norm_num)
  · exact absurd s1 hx.2
  · exact absurd s2 hx.2
  · exact ⟨⟨1, by norm_num, by norm_num, ⟨by norm_num, s4⟩⟩, Or.inl ⟨1, by norm_num, by norm_num, ⟨by norm_num, s4⟩⟩⟩
  · exact ⟨⟨1, by norm_num, by norm_num, ⟨by norm_num, s5⟩⟩, Or.inl ⟨1, by norm_num, by norm_num, ⟨by norm_num, s5⟩⟩⟩
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s7⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s7⟩⟩⟩
  · exact absurd s6 hx.2
  · exact ⟨⟨6, by norm_num, by norm_num, ⟨by norm_num, s13⟩⟩, Or.inr (fun h => h.2 s12)⟩
  · exact absurd s8 hx.2
  · exact absurd s9 hx.2
  · exact absurd s10 hx.2
  · exact absurd s11 hx.2
  · exact absurd s12 hx.2
  · exact ⟨⟨4, by norm_num, by norm_num, ⟨by norm_num, s17⟩⟩, Or.inl ⟨4, by norm_num, by norm_num, ⟨by norm_num, s17⟩⟩⟩
  · exact absurd s14 hx.2
  · exact absurd s15 hx.2
  · exact absurd s16 hx.2
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s19⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s19⟩⟩⟩
  · exact absurd s18 hx.2
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s21⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s21⟩⟩⟩
  · exact absurd s20 hx.2
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s23⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s23⟩⟩⟩
  · exact absurd s22 hx.2
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s25⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s25⟩⟩⟩
  · exact absurd s24 hx.2
  · exact ⟨⟨3, by norm_num, by norm_num, ⟨by norm_num, s28⟩⟩, Or.inl ⟨3, by norm_num, by norm_num, ⟨by norm_num, s28⟩⟩⟩
  · exact absurd s26 hx.2
  · exact absurd s27 hx.2
  · exact ⟨⟨1, by norm_num, by norm_num, ⟨by norm_num, s29⟩⟩, Or.inl ⟨1, by norm_num, by norm_num, ⟨by norm_num, s29⟩⟩⟩
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s31⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s31⟩⟩⟩
  · exact absurd s30 hx.2
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s33⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s33⟩⟩⟩
  · exact absurd s32 hx.2
  · exact ⟨⟨1, by norm_num, by norm_num, ⟨by norm_num, s34⟩⟩, Or.inl ⟨1, by norm_num, by norm_num, ⟨by norm_num, s34⟩⟩⟩
  · exact ⟨⟨3, by norm_num, by norm_num, ⟨by norm_num, s37⟩⟩, Or.inl ⟨3, by norm_num, by norm_num, ⟨by norm_num, s37⟩⟩⟩
  · exact absurd s35 hx.2
  · exact absurd s36 hx.2
  · exact ⟨⟨4, by norm_num, by norm_num, ⟨by norm_num, s41⟩⟩, Or.inl ⟨4, by norm_num, by norm_num, ⟨by norm_num, s41⟩⟩⟩
  · exact absurd s38 hx.2
  · exact absurd s39 hx.2
  · exact absurd s40 hx.2
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s43⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s43⟩⟩⟩
  · exact absurd s42 hx.2
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s45⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s45⟩⟩⟩
  · exact absurd s44 hx.2
  · exact ⟨⟨1, by norm_num, by norm_num, ⟨by norm_num, s46⟩⟩, Or.inl ⟨1, by norm_num, by norm_num, ⟨by norm_num, s46⟩⟩⟩
  · exact ⟨⟨3, by norm_num, by norm_num, ⟨by norm_num, s49⟩⟩, Or.inl ⟨3, by norm_num, by norm_num, ⟨by norm_num, s49⟩⟩⟩
  · exact absurd s47 hx.2
  · exact absurd s48 hx.2
  · exact ⟨⟨4, by norm_num, by norm_num, ⟨by norm_num, s53⟩⟩, Or.inl ⟨4, by norm_num, by norm_num, ⟨by norm_num, s53⟩⟩⟩
  · exact absurd s50 hx.2
  · exact absurd s51 hx.2
  · exact absurd s52 hx.2
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s55⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s55⟩⟩⟩
  · exact absurd s54 hx.2
  · exact ⟨⟨6, by norm_num, by norm_num, ⟨by norm_num, s61⟩⟩, Or.inr (fun h => h.2 s60)⟩
  · exact absurd s56 hx.2
  · exact absurd s57 hx.2
  · exact absurd s58 hx.2
  · exact absurd s59 hx.2

lemma window (x : ℕ) (hx : IsCompl f g x) : ∃ e, 0 < e ∧ e ≤ 6 ∧ IsCompl f g (x + e) := by
  rcases Nat.lt_or_ge x 60 with h | h
  · exact (core_small x hx h).1
  · exact (core x hx h).1

lemma no_gap_5 (x : ℕ) (hx : IsCompl f g x) : (∃ e, 0 < e ∧ e < 5 ∧ IsCompl f g (x + e)) ∨ ¬ IsCompl f g (x + 5) := by
  rcases Nat.lt_or_ge x 60 with h | h
  · exact (core_small x hx h).2
  · exact (core x hx h).2

/-- Kimberling's conjecture for A325497: every term is in {1, 2, 3, 4, 6}. -/
theorem main : ∀ n, 1 ≤ n → A325497 n ∈ ({1, 2, 3, 4, 6} : Set ℕ) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := compl_gap_mem f g (fun y hy => by simp only [f]; omega) {1, 2, 3, 4, 6} ?_ k
  · simpa [A325497, A325422] using this
  · intro x d hx hd hpd hfirst
    obtain ⟨e, he0, heD, hce⟩ := window x hx
    have hle := first_gap_le _ he0 hce hfirst
    have h5 : d ≠ 5 := by
      rintro rfl
      rcases no_gap_5 x hx with ⟨e', he'0, he'g, hce'⟩ | hn
      · exact hfirst e' he'0 he'g hce'
      · exact hn hpd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

end A325497

#print axioms A325497.main
