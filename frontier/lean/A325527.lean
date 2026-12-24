-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

set_option linter.dupNamespace false

/-! # OEIS A325527: Kimberling's conjecture on the differences of A325463

* A325527 (Clark Kimberling, 2019): "Difference sequence of A325463."
  Conjecture line: "See A325417 for a guide to related sequences. Conjecture: every term is in {1,2,3,4,6}; 5 is missing."
* A325463: "Complement of A325462."
* A325462: "a(n) is the least number not 2*a(m) or 3*a(m)-1 for any m < n."

Main theorem: `A325527.main`.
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

namespace A325527

open Avoid

/-- First map in the name of A325462. -/
def f (y : ℕ) : ℕ := 2 * y

/-- Second map in the name of A325462. -/
def g (y : ℕ) : ℕ := 3 * y - 1

/-- OEIS A325462 (offset 1): a(n) is the least number not 2*a(m) or 3*a(m)-1 for any m < n. -/
def A325462 (n : ℕ) : ℕ := seq f g (n - 1)

example : (List.range' 1 40).map A325462 = [1, 3, 4, 5, 7, 9, 12, 13, 15, 16, 17, 19, 21, 22, 23, 25, 27, 28, 29, 31, 33, 36, 37, 39, 40, 41, 43, 45, 48, 49, 51, 52, 53, 55, 57, 59, 60, 61, 63, 64] := by decide +kernel

/-- OEIS A325463 (offset 1): the positive integers not in A325462, in increasing order. -/
noncomputable def A325463 (n : ℕ) : ℕ := Nat.nth (IsCompl f g) (n - 1)

lemma range_A325462 : Set.range A325462 = Set.range (seq f g) := by
  ext x; constructor
  · rintro ⟨n, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨n, rfl⟩; exact ⟨n + 1, by simp [A325462]⟩

/-- `IsCompl f g` is exactly "positive and not a term of A325462". -/
lemma isCompl_iff (x : ℕ) : IsCompl f g x ↔ 0 < x ∧ x ∉ Set.range A325462 := by
  rw [range_A325462]; rfl

lemma A325463_1 : A325463 1 = 2 := by
  unfold A325463; rw [show 1 - 1 = Nat.count (IsCompl f g) 2 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325463_2 : A325463 2 = 6 := by
  unfold A325463; rw [show 2 - 1 = Nat.count (IsCompl f g) 6 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325463_3 : A325463 3 = 8 := by
  unfold A325463; rw [show 3 - 1 = Nat.count (IsCompl f g) 8 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325463_4 : A325463 4 = 10 := by
  unfold A325463; rw [show 4 - 1 = Nat.count (IsCompl f g) 10 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325463_5 : A325463 5 = 11 := by
  unfold A325463; rw [show 5 - 1 = Nat.count (IsCompl f g) 11 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325463_6 : A325463 6 = 14 := by
  unfold A325463; rw [show 6 - 1 = Nat.count (IsCompl f g) 14 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325463_7 : A325463 7 = 18 := by
  unfold A325463; rw [show 7 - 1 = Nat.count (IsCompl f g) 18 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325463_8 : A325463 8 = 20 := by
  unfold A325463; rw [show 8 - 1 = Nat.count (IsCompl f g) 20 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325463_9 : A325463 9 = 24 := by
  unfold A325463; rw [show 9 - 1 = Nat.count (IsCompl f g) 24 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325463_10 : A325463 10 = 26 := by
  unfold A325463; rw [show 10 - 1 = Nat.count (IsCompl f g) 26 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325463_11 : A325463 11 = 30 := by
  unfold A325463; rw [show 11 - 1 = Nat.count (IsCompl f g) 30 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325463_12 : A325463 12 = 32 := by
  unfold A325463; rw [show 12 - 1 = Nat.count (IsCompl f g) 32 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325463_13 : A325463 13 = 34 := by
  unfold A325463; rw [show 13 - 1 = Nat.count (IsCompl f g) 34 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325463_14 : A325463 14 = 35 := by
  unfold A325463; rw [show 14 - 1 = Nat.count (IsCompl f g) 35 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325463_15 : A325463 15 = 38 := by
  unfold A325463; rw [show 15 - 1 = Nat.count (IsCompl f g) 38 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325463_16 : A325463 16 = 42 := by
  unfold A325463; rw [show 16 - 1 = Nat.count (IsCompl f g) 42 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)

/-- OEIS A325527 (offset 1): the difference sequence of A325463. -/
noncomputable def A325527 (n : ℕ) : ℕ := A325463 (n + 1) - A325463 n

example : A325527 1 = 4 := by rw [A325527, A325463_2, A325463_1]
example : A325527 2 = 2 := by rw [A325527, A325463_3, A325463_2]
example : A325527 3 = 2 := by rw [A325527, A325463_4, A325463_3]
example : A325527 4 = 1 := by rw [A325527, A325463_5, A325463_4]
example : A325527 5 = 3 := by rw [A325527, A325463_6, A325463_5]
example : A325527 6 = 4 := by rw [A325527, A325463_7, A325463_6]
example : A325527 7 = 2 := by rw [A325527, A325463_8, A325463_7]
example : A325527 8 = 4 := by rw [A325527, A325463_9, A325463_8]
example : A325527 9 = 2 := by rw [A325527, A325463_10, A325463_9]
example : A325527 10 = 4 := by rw [A325527, A325463_11, A325463_10]
example : A325527 11 = 2 := by rw [A325527, A325463_12, A325463_11]
example : A325527 12 = 2 := by rw [A325527, A325463_13, A325463_12]
example : A325527 13 = 1 := by rw [A325527, A325463_14, A325463_13]
example : A325527 14 = 3 := by rw [A325527, A325463_15, A325463_14]
example : A325527 15 = 4 := by rw [A325527, A325463_16, A325463_15]

lemma compl_ge (x : ℕ) (hx : IsCompl f g x) : 2 ≤ x := by
  by_contra hc
  interval_cases x <;> revert hx <;> decide +kernel


/-- Membership in the base sequence. -/
abbrev Mem (n : ℕ) : Prop := n ∈ Set.range (seq f g)

/-- A number with no preimage under either map is a member. -/
lemma mem_free {n : ℕ} (h1 : 1 ≤ n) (hf : n % 2 ≠ 0) (hg : n % 3 ≠ 2) : Mem n :=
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

/-- Chain lemma at the fixed point of `y ↦ 2y+0`: on the class `0 mod 6`, membership is the
parity of the exponent of 2 in `n`. -/
theorem chain2 : ∀ n, 2 ≤ n → n % 6 = 0 → (Mem n ↔ padicValNat 2 (n) % 2 = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hc
    obtain ⟨y, hy⟩ : ∃ y, n + 0 = 2 * y + 0 := ⟨(n + 0 - 0) / 2, by omega⟩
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
    have hval := Lvl1.val2_rel 0 0 1 0 1 2 (n) (y) (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    by_cases hpar : (y) % 2 = 0
    · have hi := ih y hyn (by omega) (by omega)
      rw [hstep, hi]
      constructor <;> intro h <;> omega
    · have hfree : Mem y := mem_free hy1 (by omega) (by omega)
      have hv0 : padicValNat 2 (y) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
      rw [hstep]
      exact ⟨fun h => absurd hfree h, fun h => by omega⟩

lemma chain2_not (n : ℕ) (hn : 2 ≤ n) (hc : n % 6 = 0) (hv : padicValNat 2 (n) % 2 = 1) : ¬ Mem n :=
  fun h => by have := (chain2 n hn hc).1 h; omega

/-- What has to be shown at a non-member `x`: the next non-member is within reach, and not at
an excluded distance. -/
abbrev Claim (x : ℕ) : Prop :=
  (∃ e, 0 < e ∧ e ≤ 6 ∧ IsCompl f g (x + e)) ∧
    ((∃ e, 0 < e ∧ e < 5 ∧ IsCompl f g (x + e)) ∨ ¬ IsCompl f g (x + 5))

lemma leaf_12_0 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 12 = 0) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 12 * k + 60 := ⟨(x - 60) / 12, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (3 * k + 15)) with hP2 | hP2
  · have m12_60 : Mem (12 * k + 60) := (chain2 (12 * k + 60) (by omega) (by omega)).2 (by have := Lvl1.val2_rel 0 0 2 0 1 4 (12 * k + 60) (3 * k + 15) (by norm_num) (by norm_num) (by omega) (by omega) (by omega); omega)
    exact absurd m12_60 hx.2
  · have m6_31 : Mem (6 * k + 31) := mem_free (by omega) (by omega) (by omega)
    have n12_62 : ¬ Mem (12 * k + 60 + 2) := not_mem_of_pre f g m6_31 (by omega) (Or.inl (by simp only [f]; omega))
    exact ⟨⟨2, by omega, by omega, ⟨by omega, n12_62⟩⟩, Or.inl ⟨2, by omega, by omega, ⟨by omega, n12_62⟩⟩⟩

lemma leaf_36_6 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 36 = 6) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 36 * k + 78 := ⟨(x - 78) / 36, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (9 * k + 21)) with hP2 | hP2
  · have m12_27 : Mem (12 * k + 27) := mem_free (by omega) (by omega) (by omega)
    have n36_80 : ¬ Mem (36 * k + 78 + 2) := not_mem_of_pre f g m12_27 (by omega) (Or.inr (by simp only [g]; omega))
    exact ⟨⟨2, by omega, by omega, ⟨by omega, n36_80⟩⟩, Or.inl ⟨2, by omega, by omega, ⟨by omega, n36_80⟩⟩⟩
  · have m12_27 : Mem (12 * k + 27) := mem_free (by omega) (by omega) (by omega)
    have n36_80 : ¬ Mem (36 * k + 78 + 2) := not_mem_of_pre f g m12_27 (by omega) (Or.inr (by simp only [g]; omega))
    exact ⟨⟨2, by omega, by omega, ⟨by omega, n36_80⟩⟩, Or.inl ⟨2, by omega, by omega, ⟨by omega, n36_80⟩⟩⟩

lemma leaf_36_18 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 36 = 18) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 36 * k + 90 := ⟨(x - 90) / 36, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (9 * k + 24)) with hP2 | hP2
  · have m12_31 : Mem (12 * k + 31) := mem_free (by omega) (by omega) (by omega)
    have n36_92 : ¬ Mem (36 * k + 90 + 2) := not_mem_of_pre f g m12_31 (by omega) (Or.inr (by simp only [g]; omega))
    exact ⟨⟨2, by omega, by omega, ⟨by omega, n36_92⟩⟩, Or.inl ⟨2, by omega, by omega, ⟨by omega, n36_92⟩⟩⟩
  · have m12_31 : Mem (12 * k + 31) := mem_free (by omega) (by omega) (by omega)
    have n36_92 : ¬ Mem (36 * k + 90 + 2) := not_mem_of_pre f g m12_31 (by omega) (Or.inr (by simp only [g]; omega))
    exact ⟨⟨2, by omega, by omega, ⟨by omega, n36_92⟩⟩, Or.inl ⟨2, by omega, by omega, ⟨by omega, n36_92⟩⟩⟩

lemma leaf_36_30 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 36 = 30) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 36 * k + 66 := ⟨(x - 66) / 36, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (9 * k + 18)) with hP2 | hP2
  · have n6_12 : ¬ Mem (6 * k + 12) := chain2_not (6 * k + 12) (by omega) (by omega) (by have := Lvl1.val2_rel 1 1 2 0 6 4 (6 * k + 12) (9 * k + 18) (by norm_num) (by norm_num) (by omega) (by omega) (by omega); omega)
    have m18_35 : Mem (18 * k + 35) := mem_in1 (by omega) n6_12 (fun y _ h => by simp only [f, g] at h; omega)
    have n36_70 : ¬ Mem (36 * k + 66 + 4) := not_mem_of_pre f g m18_35 (by omega) (Or.inl (by simp only [f]; omega))
    exact ⟨⟨4, by omega, by omega, ⟨by omega, n36_70⟩⟩, Or.inl ⟨4, by omega, by omega, ⟨by omega, n36_70⟩⟩⟩
  · have n36_72 : ¬ Mem (36 * k + 66 + 6) := chain2_not (36 * k + 66 + 6) (by omega) (by omega) (by have := Lvl1.val2_rel 0 0 2 0 1 4 (36 * k + 66 + 6) (9 * k + 18) (by norm_num) (by norm_num) (by omega) (by omega) (by omega); omega)
    have n12_24 : ¬ Mem (12 * k + 24) := chain2_not (12 * k + 24) (by omega) (by omega) (by have := Lvl1.val2_rel 0 1 2 0 3 4 (12 * k + 24) (9 * k + 18) (by norm_num) (by norm_num) (by omega) (by omega) (by omega); omega)
    have m36_71 : Mem (36 * k + 66 + 5) := mem_in1 (by omega) n12_24 (fun y _ h => by simp only [f, g] at h; omega)
    exact ⟨⟨6, by omega, by omega, ⟨by omega, n36_72⟩⟩, Or.inr (fun h => h.2 m36_71)⟩

lemma leaf_6_1 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 6 = 1) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 6 * k + 61 := ⟨(x - 61) / 6, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (3 * k + 33)) with hP2 | hP2
  · have m6_61 : Mem (6 * k + 61) := mem_free (by omega) (by omega) (by omega)
    exact absurd m6_61 hx.2
  · have m6_61 : Mem (6 * k + 61) := mem_free (by omega) (by omega) (by omega)
    exact absurd m6_61 hx.2

lemma leaf_12_2 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 12 = 2) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 12 * k + 62 := ⟨(x - 62) / 12, by omega⟩
  have n12_66 : ¬ Mem (12 * k + 62 + 4) := chain2_not (12 * k + 62 + 4) (by omega) (by omega) (Lvl1.val2_odd 1 2 (12 * k + 62 + 4) (6 * k + 33) (by norm_num) (by norm_num) (by omega) (by omega))
  exact ⟨⟨4, by omega, by omega, ⟨by omega, n12_66⟩⟩, Or.inl ⟨4, by omega, by omega, ⟨by omega, n12_66⟩⟩⟩

lemma leaf_12_8 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 12 = 8) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 12 * k + 68 := ⟨(x - 68) / 12, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (3 * k + 18)) with hP2 | hP2
  · have m6_37 : Mem (6 * k + 37) := mem_free (by omega) (by omega) (by omega)
    have n12_74 : ¬ Mem (12 * k + 68 + 6) := not_mem_of_pre f g m6_37 (by omega) (Or.inl (by simp only [f]; omega))
    have m12_73 : Mem (12 * k + 68 + 5) := mem_free (by omega) (by omega) (by omega)
    exact ⟨⟨6, by omega, by omega, ⟨by omega, n12_74⟩⟩, Or.inr (fun h => h.2 m12_73)⟩
  · have n12_72 : ¬ Mem (12 * k + 68 + 4) := chain2_not (12 * k + 68 + 4) (by omega) (by omega) (by have := Lvl1.val2_rel 0 0 2 0 1 4 (12 * k + 68 + 4) (3 * k + 18) (by norm_num) (by norm_num) (by omega) (by omega) (by omega); omega)
    exact ⟨⟨4, by omega, by omega, ⟨by omega, n12_72⟩⟩, Or.inl ⟨4, by omega, by omega, ⟨by omega, n12_72⟩⟩⟩

lemma leaf_6_3 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 6 = 3) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 6 * k + 63 := ⟨(x - 63) / 6, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (3 * k + 33)) with hP2 | hP2
  · have m6_63 : Mem (6 * k + 63) := mem_free (by omega) (by omega) (by omega)
    exact absurd m6_63 hx.2
  · have m6_63 : Mem (6 * k + 63) := mem_free (by omega) (by omega) (by omega)
    exact absurd m6_63 hx.2

lemma leaf_12_4 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 12 = 4) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 12 * k + 64 := ⟨(x - 64) / 12, by omega⟩
  have n12_66 : ¬ Mem (12 * k + 64 + 2) := chain2_not (12 * k + 64 + 2) (by omega) (by omega) (Lvl1.val2_odd 1 2 (12 * k + 64 + 2) (6 * k + 33) (by norm_num) (by norm_num) (by omega) (by omega))
  exact ⟨⟨2, by omega, by omega, ⟨by omega, n12_66⟩⟩, Or.inl ⟨2, by omega, by omega, ⟨by omega, n12_66⟩⟩⟩

lemma leaf_12_10 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 12 = 10) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 12 * k + 70 := ⟨(x - 70) / 12, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (3 * k + 18)) with hP2 | hP2
  · have m6_37 : Mem (6 * k + 37) := mem_free (by omega) (by omega) (by omega)
    have n12_74 : ¬ Mem (12 * k + 70 + 4) := not_mem_of_pre f g m6_37 (by omega) (Or.inl (by simp only [f]; omega))
    exact ⟨⟨4, by omega, by omega, ⟨by omega, n12_74⟩⟩, Or.inl ⟨4, by omega, by omega, ⟨by omega, n12_74⟩⟩⟩
  · have n12_72 : ¬ Mem (12 * k + 70 + 2) := chain2_not (12 * k + 70 + 2) (by omega) (by omega) (by have := Lvl1.val2_rel 0 0 2 0 1 4 (12 * k + 70 + 2) (3 * k + 18) (by norm_num) (by norm_num) (by omega) (by omega) (by omega); omega)
    exact ⟨⟨2, by omega, by omega, ⟨by omega, n12_72⟩⟩, Or.inl ⟨2, by omega, by omega, ⟨by omega, n12_72⟩⟩⟩

lemma leaf_12_5 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 12 = 5) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 12 * k + 65 := ⟨(x - 65) / 12, by omega⟩
  have n12_66 : ¬ Mem (12 * k + 65 + 1) := chain2_not (12 * k + 65 + 1) (by omega) (by omega) (Lvl1.val2_odd 1 2 (12 * k + 65 + 1) (6 * k + 33) (by norm_num) (by norm_num) (by omega) (by omega))
  exact ⟨⟨1, by omega, by omega, ⟨by omega, n12_66⟩⟩, Or.inl ⟨1, by omega, by omega, ⟨by omega, n12_66⟩⟩⟩

lemma leaf_12_11 (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) (hr : x % 12 = 11) : Claim x := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 12 * k + 71 := ⟨(x - 71) / 12, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (3 * k + 18)) with hP2 | hP2
  · have m6_37 : Mem (6 * k + 37) := mem_free (by omega) (by omega) (by omega)
    have n12_74 : ¬ Mem (12 * k + 71 + 3) := not_mem_of_pre f g m6_37 (by omega) (Or.inl (by simp only [f]; omega))
    exact ⟨⟨3, by omega, by omega, ⟨by omega, n12_74⟩⟩, Or.inl ⟨3, by omega, by omega, ⟨by omega, n12_74⟩⟩⟩
  · have n12_72 : ¬ Mem (12 * k + 71 + 1) := chain2_not (12 * k + 71 + 1) (by omega) (by omega) (by have := Lvl1.val2_rel 0 0 2 0 1 4 (12 * k + 71 + 1) (3 * k + 18) (by norm_num) (by norm_num) (by omega) (by omega) (by omega); omega)
    exact ⟨⟨1, by omega, by omega, ⟨by omega, n12_72⟩⟩, Or.inl ⟨1, by omega, by omega, ⟨by omega, n12_72⟩⟩⟩

lemma core (x : ℕ) (hx : IsCompl f g x) (hx0 : 60 ≤ x) : Claim x := by
  rcases (by omega : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5) with h | h | h | h | h | h
  · rcases (by omega : x % 12 = 0 ∨ x % 12 = 6) with h | h
    · exact leaf_12_0 x hx hx0 h
    · rcases (by omega : x % 36 = 6 ∨ x % 36 = 18 ∨ x % 36 = 30) with h | h | h
      · exact leaf_36_6 x hx hx0 h
      · exact leaf_36_18 x hx hx0 h
      · exact leaf_36_30 x hx hx0 h
  · exact leaf_6_1 x hx hx0 h
  · rcases (by omega : x % 12 = 2 ∨ x % 12 = 8) with h | h
    · exact leaf_12_2 x hx hx0 h
    · exact leaf_12_8 x hx hx0 h
  · exact leaf_6_3 x hx hx0 h
  · rcases (by omega : x % 12 = 4 ∨ x % 12 = 10) with h | h
    · exact leaf_12_4 x hx hx0 h
    · exact leaf_12_10 x hx hx0 h
  · rcases (by omega : x % 12 = 5 ∨ x % 12 = 11) with h | h
    · exact leaf_12_5 x hx hx0 h
    · exact leaf_12_11 x hx hx0 h

lemma s1 : Mem 1 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s2 : ¬ Mem 2 := not_mem_of_pre f g s1 (by norm_num) (Or.inl (by norm_num [f]))
lemma s3 : Mem 3 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s4 : Mem 4 := mem_in1 (by norm_num) s2 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s5 : Mem 5 := mem_in1 (by norm_num) s2 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s6 : ¬ Mem 6 := not_mem_of_pre f g s3 (by norm_num) (Or.inl (by norm_num [f]))
lemma s7 : Mem 7 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s8 : ¬ Mem 8 := not_mem_of_pre f g s4 (by norm_num) (Or.inl (by norm_num [f]))
lemma s9 : Mem 9 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s10 : ¬ Mem 10 := not_mem_of_pre f g s5 (by norm_num) (Or.inl (by norm_num [f]))
lemma s11 : ¬ Mem 11 := not_mem_of_pre f g s4 (by norm_num) (Or.inr (by norm_num [g]))
lemma s12 : Mem 12 := mem_in1 (by norm_num) s6 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s13 : Mem 13 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s14 : ¬ Mem 14 := not_mem_of_pre f g s7 (by norm_num) (Or.inl (by norm_num [f]))
lemma s15 : Mem 15 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s16 : Mem 16 := mem_in1 (by norm_num) s8 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s17 : Mem 17 := mem_in1 (by norm_num) s6 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s18 : ¬ Mem 18 := not_mem_of_pre f g s9 (by norm_num) (Or.inl (by norm_num [f]))
lemma s19 : Mem 19 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s20 : ¬ Mem 20 := not_mem_of_pre f g s7 (by norm_num) (Or.inr (by norm_num [g]))
lemma s21 : Mem 21 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s22 : Mem 22 := mem_in1 (by norm_num) s11 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s23 : Mem 23 := mem_in1 (by norm_num) s8 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s24 : ¬ Mem 24 := not_mem_of_pre f g s12 (by norm_num) (Or.inl (by norm_num [f]))
lemma s25 : Mem 25 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s26 : ¬ Mem 26 := not_mem_of_pre f g s13 (by norm_num) (Or.inl (by norm_num [f]))
lemma s27 : Mem 27 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s28 : Mem 28 := mem_in1 (by norm_num) s14 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s29 : Mem 29 := mem_in1 (by norm_num) s10 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s30 : ¬ Mem 30 := not_mem_of_pre f g s15 (by norm_num) (Or.inl (by norm_num [f]))
lemma s31 : Mem 31 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s32 : ¬ Mem 32 := not_mem_of_pre f g s16 (by norm_num) (Or.inl (by norm_num [f]))
lemma s33 : Mem 33 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s34 : ¬ Mem 34 := not_mem_of_pre f g s17 (by norm_num) (Or.inl (by norm_num [f]))
lemma s35 : ¬ Mem 35 := not_mem_of_pre f g s12 (by norm_num) (Or.inr (by norm_num [g]))
lemma s36 : Mem 36 := mem_in1 (by norm_num) s18 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s37 : Mem 37 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s38 : ¬ Mem 38 := not_mem_of_pre f g s19 (by norm_num) (Or.inl (by norm_num [f]))
lemma s39 : Mem 39 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s40 : Mem 40 := mem_in1 (by norm_num) s20 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s41 : Mem 41 := mem_in1 (by norm_num) s14 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s42 : ¬ Mem 42 := not_mem_of_pre f g s21 (by norm_num) (Or.inl (by norm_num [f]))
lemma s43 : Mem 43 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s44 : ¬ Mem 44 := not_mem_of_pre f g s22 (by norm_num) (Or.inl (by norm_num [f]))
lemma s45 : Mem 45 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s46 : ¬ Mem 46 := not_mem_of_pre f g s23 (by norm_num) (Or.inl (by norm_num [f]))
lemma s47 : ¬ Mem 47 := not_mem_of_pre f g s16 (by norm_num) (Or.inr (by norm_num [g]))
lemma s48 : Mem 48 := mem_in1 (by norm_num) s24 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s49 : Mem 49 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s50 : ¬ Mem 50 := not_mem_of_pre f g s25 (by norm_num) (Or.inl (by norm_num [f]))
lemma s51 : Mem 51 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s52 : Mem 52 := mem_in1 (by norm_num) s26 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s53 : Mem 53 := mem_in1 (by norm_num) s18 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s54 : ¬ Mem 54 := not_mem_of_pre f g s27 (by norm_num) (Or.inl (by norm_num [f]))
lemma s55 : Mem 55 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s56 : ¬ Mem 56 := not_mem_of_pre f g s28 (by norm_num) (Or.inl (by norm_num [f]))
lemma s57 : Mem 57 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s58 : ¬ Mem 58 := not_mem_of_pre f g s29 (by norm_num) (Or.inl (by norm_num [f]))
lemma s59 : Mem 59 := mem_in1 (by norm_num) s20 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s60 : Mem 60 := mem_in1 (by norm_num) s30 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s61 : Mem 61 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s62 : ¬ Mem 62 := not_mem_of_pre f g s31 (by norm_num) (Or.inl (by norm_num [f]))
lemma s63 : Mem 63 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)
lemma s64 : Mem 64 := mem_in1 (by norm_num) s32 (fun y h1 h => by simp only [f, g] at h; omega)
lemma s65 : ¬ Mem 65 := not_mem_of_pre f g s22 (by norm_num) (Or.inr (by norm_num [g]))
lemma s66 : ¬ Mem 66 := not_mem_of_pre f g s33 (by norm_num) (Or.inl (by norm_num [f]))
lemma s67 : Mem 67 := mem_of_noPre f g (by norm_num) (fun y h1 h2 => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)

lemma core_small (x : ℕ) (hx : IsCompl f g x) (hx0 : x < 60) : Claim x := by
  interval_cases x
  · exact absurd hx.1 (by norm_num)
  · exact absurd s1 hx.2
  · exact ⟨⟨4, by norm_num, by norm_num, ⟨by norm_num, s6⟩⟩, Or.inl ⟨4, by norm_num, by norm_num, ⟨by norm_num, s6⟩⟩⟩
  · exact absurd s3 hx.2
  · exact absurd s4 hx.2
  · exact absurd s5 hx.2
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s8⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s8⟩⟩⟩
  · exact absurd s7 hx.2
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s10⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s10⟩⟩⟩
  · exact absurd s9 hx.2
  · exact ⟨⟨1, by norm_num, by norm_num, ⟨by norm_num, s11⟩⟩, Or.inl ⟨1, by norm_num, by norm_num, ⟨by norm_num, s11⟩⟩⟩
  · exact ⟨⟨3, by norm_num, by norm_num, ⟨by norm_num, s14⟩⟩, Or.inl ⟨3, by norm_num, by norm_num, ⟨by norm_num, s14⟩⟩⟩
  · exact absurd s12 hx.2
  · exact absurd s13 hx.2
  · exact ⟨⟨4, by norm_num, by norm_num, ⟨by norm_num, s18⟩⟩, Or.inl ⟨4, by norm_num, by norm_num, ⟨by norm_num, s18⟩⟩⟩
  · exact absurd s15 hx.2
  · exact absurd s16 hx.2
  · exact absurd s17 hx.2
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s20⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s20⟩⟩⟩
  · exact absurd s19 hx.2
  · exact ⟨⟨4, by norm_num, by norm_num, ⟨by norm_num, s24⟩⟩, Or.inl ⟨4, by norm_num, by norm_num, ⟨by norm_num, s24⟩⟩⟩
  · exact absurd s21 hx.2
  · exact absurd s22 hx.2
  · exact absurd s23 hx.2
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s26⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s26⟩⟩⟩
  · exact absurd s25 hx.2
  · exact ⟨⟨4, by norm_num, by norm_num, ⟨by norm_num, s30⟩⟩, Or.inl ⟨4, by norm_num, by norm_num, ⟨by norm_num, s30⟩⟩⟩
  · exact absurd s27 hx.2
  · exact absurd s28 hx.2
  · exact absurd s29 hx.2
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s32⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s32⟩⟩⟩
  · exact absurd s31 hx.2
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s34⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s34⟩⟩⟩
  · exact absurd s33 hx.2
  · exact ⟨⟨1, by norm_num, by norm_num, ⟨by norm_num, s35⟩⟩, Or.inl ⟨1, by norm_num, by norm_num, ⟨by norm_num, s35⟩⟩⟩
  · exact ⟨⟨3, by norm_num, by norm_num, ⟨by norm_num, s38⟩⟩, Or.inl ⟨3, by norm_num, by norm_num, ⟨by norm_num, s38⟩⟩⟩
  · exact absurd s36 hx.2
  · exact absurd s37 hx.2
  · exact ⟨⟨4, by norm_num, by norm_num, ⟨by norm_num, s42⟩⟩, Or.inl ⟨4, by norm_num, by norm_num, ⟨by norm_num, s42⟩⟩⟩
  · exact absurd s39 hx.2
  · exact absurd s40 hx.2
  · exact absurd s41 hx.2
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s44⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s44⟩⟩⟩
  · exact absurd s43 hx.2
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s46⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s46⟩⟩⟩
  · exact absurd s45 hx.2
  · exact ⟨⟨1, by norm_num, by norm_num, ⟨by norm_num, s47⟩⟩, Or.inl ⟨1, by norm_num, by norm_num, ⟨by norm_num, s47⟩⟩⟩
  · exact ⟨⟨3, by norm_num, by norm_num, ⟨by norm_num, s50⟩⟩, Or.inl ⟨3, by norm_num, by norm_num, ⟨by norm_num, s50⟩⟩⟩
  · exact absurd s48 hx.2
  · exact absurd s49 hx.2
  · exact ⟨⟨4, by norm_num, by norm_num, ⟨by norm_num, s54⟩⟩, Or.inl ⟨4, by norm_num, by norm_num, ⟨by norm_num, s54⟩⟩⟩
  · exact absurd s51 hx.2
  · exact absurd s52 hx.2
  · exact absurd s53 hx.2
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s56⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s56⟩⟩⟩
  · exact absurd s55 hx.2
  · exact ⟨⟨2, by norm_num, by norm_num, ⟨by norm_num, s58⟩⟩, Or.inl ⟨2, by norm_num, by norm_num, ⟨by norm_num, s58⟩⟩⟩
  · exact absurd s57 hx.2
  · exact ⟨⟨4, by norm_num, by norm_num, ⟨by norm_num, s62⟩⟩, Or.inl ⟨4, by norm_num, by norm_num, ⟨by norm_num, s62⟩⟩⟩
  · exact absurd s59 hx.2

lemma window (x : ℕ) (hx : IsCompl f g x) : ∃ e, 0 < e ∧ e ≤ 6 ∧ IsCompl f g (x + e) := by
  rcases Nat.lt_or_ge x 60 with h | h
  · exact (core_small x hx h).1
  · exact (core x hx h).1

lemma no_gap_5 (x : ℕ) (hx : IsCompl f g x) : (∃ e, 0 < e ∧ e < 5 ∧ IsCompl f g (x + e)) ∨ ¬ IsCompl f g (x + 5) := by
  rcases Nat.lt_or_ge x 60 with h | h
  · exact (core_small x hx h).2
  · exact (core x hx h).2

/-- Kimberling's conjecture for A325527: every term is in {1, 2, 3, 4, 6}. -/
theorem main : ∀ n, 1 ≤ n → A325527 n ∈ ({1, 2, 3, 4, 6} : Set ℕ) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := compl_gap_mem f g (fun y hy => by simp only [f]; omega) {1, 2, 3, 4, 6} ?_ k
  · simpa [A325527, A325463] using this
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

end A325527

#print axioms A325527.main
