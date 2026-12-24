-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

set_option linter.dupNamespace false

/-! # OEIS A325533: Kimberling's conjecture on the differences of A325443

* A325533 (Clark Kimberling, 2019): "Difference sequence of A325443."
  Conjecture line: "See A325417 for a guide to related sequences. Conjecture: every term is in {1,2,3,4}."
* A325443: "Complement of A325442."
* A325442: "a(n) is the least number not 2*a(m)-1 or 3*a(m) for any m < n."

Main theorem: `A325533.main`.
The proof reads membership off residues mod 6 (Lemma B of `last-five-proofs.md`, the same
lemmas as `A325532.lean`): numbers `≡ 3 (mod 6)` are never members, and `6k + 5`, `6k + 6`,
`6k + 7` are never all three members (`no_triple`). -/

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

namespace A325533

open Avoid

/-- The map `3y` of A325442. The name lists `2y - 1` first; the rule does not depend on the
order, and `compl_gap_mem` needs `y < f y` for `y ≥ 1`, which `2y - 1` fails at `y = 1`. -/
def f (y : ℕ) : ℕ := 3 * y

/-- The map `2y - 1` of A325442. -/
def g (y : ℕ) : ℕ := 2 * y - 1

/-- OEIS A325442 (offset 1): a(n) is the least number not 2*a(m)-1 or 3*a(m) for any m < n. -/
def A325442 (n : ℕ) : ℕ := seq f g (n - 1)

example : (List.range' 1 40).map A325442 = [1, 2, 4, 5, 8, 10, 11, 13, 14, 16, 17, 18, 20, 22, 23, 26, 28, 29, 32, 34, 36, 37, 38, 40, 41, 44, 46, 47, 49, 50, 52, 53, 56, 58, 59, 61, 62, 64, 65, 68] := by decide +kernel

/-- OEIS A325443 (offset 1): the positive integers not in A325442, in increasing order. -/
noncomputable def A325443 (n : ℕ) : ℕ := Nat.nth (IsCompl f g) (n - 1)

lemma range_A325442 : Set.range A325442 = Set.range (seq f g) := by
  ext x; constructor
  · rintro ⟨n, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨n, rfl⟩; exact ⟨n + 1, by simp [A325442]⟩

/-- `IsCompl f g` is exactly "positive and not a term of A325442". -/
lemma isCompl_iff (x : ℕ) : IsCompl f g x ↔ 0 < x ∧ x ∉ Set.range A325442 := by
  rw [range_A325442]; rfl

lemma A325443_1 : A325443 1 = 3 := by
  unfold A325443; rw [show 1 - 1 = Nat.count (IsCompl f g) 3 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325443_2 : A325443 2 = 6 := by
  unfold A325443; rw [show 2 - 1 = Nat.count (IsCompl f g) 6 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325443_3 : A325443 3 = 7 := by
  unfold A325443; rw [show 3 - 1 = Nat.count (IsCompl f g) 7 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325443_4 : A325443 4 = 9 := by
  unfold A325443; rw [show 4 - 1 = Nat.count (IsCompl f g) 9 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325443_5 : A325443 5 = 12 := by
  unfold A325443; rw [show 5 - 1 = Nat.count (IsCompl f g) 12 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325443_6 : A325443 6 = 15 := by
  unfold A325443; rw [show 6 - 1 = Nat.count (IsCompl f g) 15 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325443_7 : A325443 7 = 19 := by
  unfold A325443; rw [show 7 - 1 = Nat.count (IsCompl f g) 19 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325443_8 : A325443 8 = 21 := by
  unfold A325443; rw [show 8 - 1 = Nat.count (IsCompl f g) 21 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325443_9 : A325443 9 = 24 := by
  unfold A325443; rw [show 9 - 1 = Nat.count (IsCompl f g) 24 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325443_10 : A325443 10 = 25 := by
  unfold A325443; rw [show 10 - 1 = Nat.count (IsCompl f g) 25 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325443_11 : A325443 11 = 27 := by
  unfold A325443; rw [show 11 - 1 = Nat.count (IsCompl f g) 27 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325443_12 : A325443 12 = 30 := by
  unfold A325443; rw [show 12 - 1 = Nat.count (IsCompl f g) 30 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325443_13 : A325443 13 = 31 := by
  unfold A325443; rw [show 13 - 1 = Nat.count (IsCompl f g) 31 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325443_14 : A325443 14 = 33 := by
  unfold A325443; rw [show 14 - 1 = Nat.count (IsCompl f g) 33 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325443_15 : A325443 15 = 35 := by
  unfold A325443; rw [show 15 - 1 = Nat.count (IsCompl f g) 35 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325443_16 : A325443 16 = 39 := by
  unfold A325443; rw [show 16 - 1 = Nat.count (IsCompl f g) 39 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325443_17 : A325443 17 = 42 := by
  unfold A325443; rw [show 17 - 1 = Nat.count (IsCompl f g) 42 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)

/-- OEIS A325533 (offset 1): the difference sequence of A325443. -/
noncomputable def A325533 (n : ℕ) : ℕ := A325443 (n + 1) - A325443 n

example : A325533 1 = 3 := by rw [A325533, A325443_2, A325443_1]
example : A325533 2 = 1 := by rw [A325533, A325443_3, A325443_2]
example : A325533 3 = 2 := by rw [A325533, A325443_4, A325443_3]
example : A325533 4 = 3 := by rw [A325533, A325443_5, A325443_4]
example : A325533 5 = 3 := by rw [A325533, A325443_6, A325443_5]
example : A325533 6 = 4 := by rw [A325533, A325443_7, A325443_6]
example : A325533 7 = 2 := by rw [A325533, A325443_8, A325443_7]
example : A325533 8 = 3 := by rw [A325533, A325443_9, A325443_8]
example : A325533 9 = 1 := by rw [A325533, A325443_10, A325443_9]
example : A325533 10 = 2 := by rw [A325533, A325443_11, A325443_10]
example : A325533 11 = 3 := by rw [A325533, A325443_12, A325443_11]
example : A325533 12 = 1 := by rw [A325533, A325443_13, A325443_12]
example : A325533 13 = 2 := by rw [A325533, A325443_14, A325443_13]
example : A325533 14 = 2 := by rw [A325533, A325443_15, A325443_14]
example : A325533 15 = 4 := by rw [A325533, A325443_16, A325443_15]
example : A325533 16 = 3 := by rw [A325533, A325443_17, A325443_16]

/-- Membership in A325442. -/
abbrev Mem (n : ℕ) : Prop := n ∈ Set.range (seq f g)

/-- An even number prime to 3 has no preimage, so it is a member. -/
lemma mem_free {n : ℕ} (h1 : 1 ≤ n) (h2 : n % 2 = 0) (h3 : n % 3 ≠ 0) : Mem n :=
  mem_of_noPre f g h1 (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)

/-- A number with exactly one preimage `p` is a member iff `p` is not. -/
lemma mem_iff_not {n p : ℕ} (h1 : 1 ≤ n) (hpn : p < n) (hpre : f p = n ∨ g p = n)
    (hu : ∀ y, y < n → (f y = n ∨ g y = n) → y = p) : Mem n ↔ ¬ Mem p :=
  ⟨fun hn hp => not_mem_of_pre f g hp hpn hpre hn,
   fun hp => (mem_range_iff f g n).2 ⟨h1, fun y hy hm =>
    ⟨fun hF => hp (hu y hy (Or.inl hF) ▸ hm), fun hF => hp (hu y hy (Or.inr hF) ▸ hm)⟩⟩⟩

/-- Lemma B, row 0: for `n ≡ 0 (mod 6)`, `n` is a member iff `v₃(n)` is even. -/
theorem row0 : ∀ n, n % 6 = 0 → 6 ≤ n → (Mem n ↔ padicValNat 3 n % 2 = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hc hn
    obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
    rw [mem_iff_not (n := 3 * m) (p := m) (by omega) (by omega) (by simp [f, g])
      (fun y _ h => by rcases h with h | h <;> simp only [f, g] at h <;> omega)]
    by_cases hm : m % 3 = 0
    · have hrel := Lvl1.val3_rel 0 0 0 1 1 3 (3 * m) m (by norm_num) (by norm_num) (by omega)
        (by omega) (by omega)
      rw [ih m (by omega) (by omega) (by omega)]
      constructor <;> intro h <;> omega
    · rw [Lvl1.val3_exact 1 3 (3 * m) m (by norm_num) rfl hm]
      exact iff_of_false (not_not.2 (mem_free (by omega) (by omega) hm)) (by omega)

/-- Lemma B, row 1: for `n ≡ 1 (mod 6)`, `n ≥ 7`, `n` is a member iff `v₂(n - 1)` is even. -/
theorem row1 : ∀ n, n % 6 = 1 → 7 ≤ n → (Mem n ↔ padicValNat 2 (n - 1) % 2 = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hc hn
    obtain ⟨m, rfl⟩ : ∃ m, n = 6 * m + 1 := ⟨n / 6, by omega⟩
    rw [mem_iff_not (n := 6 * m + 1) (p := 3 * m + 1) (by omega) (by omega)
      (by simp only [f, g]; omega)
      (fun y _ h => by rcases h with h | h <;> simp only [f, g] at h <;> omega)]
    by_cases hm : m % 2 = 0
    · have hrel := Lvl1.val2_rel 0 0 1 0 1 2 (6 * m + 1 - 1) (3 * m + 1 - 1) (by norm_num)
        (by norm_num) (by omega) (by omega) (by omega)
      rw [ih (3 * m + 1) (by omega) (by omega) (by omega)]
      constructor <;> intro h <;> omega
    · rw [Lvl1.val2_exact 1 2 (6 * m + 1 - 1) (3 * m) (by norm_num) (by omega) (by omega)]
      exact iff_of_false (not_not.2 (mem_free (by omega) (by omega) (by omega))) (by omega)

/-- Lemma B, rows 3 and 5: `≡ 3 (mod 6)` is never a member, `≡ 5 (mod 12)` always is, and
`x ≡ 11 (mod 12)` is a member iff `v₃(x + 1)` is odd. -/
theorem rows35 : ∀ x, (x % 6 = 3 → ¬ Mem x) ∧ (x % 12 = 5 → Mem x) ∧
    (x % 12 = 11 → (Mem x ↔ padicValNat 3 (x + 1) % 2 = 1)) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    have r11 : x % 12 = 11 → (Mem x ↔ padicValNat 3 (x + 1) % 2 = 1) := by
      intro hc
      obtain ⟨m, rfl⟩ : ∃ m, x = 12 * m + 11 := ⟨x / 12, by omega⟩
      rw [mem_iff_not (n := 12 * m + 11) (p := 6 * m + 6) (by omega) (by omega)
        (by simp only [f, g]; omega)
        (fun y _ h => by rcases h with h | h <;> simp only [f, g] at h <;> omega),
        row0 (6 * m + 6) (by omega) (by omega)]
      have hrel := Lvl1.val3_rel 0 0 1 0 1 2 (12 * m + 11 + 1) (6 * m + 6) (by norm_num)
        (by norm_num) (by omega) (by omega) (by omega)
      constructor <;> intro h <;> omega
    have r5 : x % 12 = 5 → Mem x := by
      intro hc
      obtain ⟨m, rfl⟩ : ∃ m, x = 12 * m + 5 := ⟨x / 12, by omega⟩
      exact (mem_iff_not (n := 12 * m + 5) (p := 6 * m + 3) (by omega) (by omega)
        (by simp only [f, g]; omega)
        (fun y _ h => by rcases h with h | h <;> simp only [f, g] at h <;> omega)).2
        ((ih (6 * m + 3) (by omega)).1 (by omega))
    refine ⟨fun hc => ?_, r5, r11⟩
    have kill : ∀ y, Mem y → y < x → (f y = x ∨ g y = x) → ¬ Mem x :=
      fun y hy hyx h => not_mem_of_pre f g hy hyx h
    rcases (by omega : (x / 6) % 2 = 0 ∨ (x / 6) % 4 = 1 ∨ (x / 6) % 4 = 3) with hk | hk | hk
    · exact kill (x / 2 + 1) (mem_free (by omega) (by omega) (by omega)) (by omega)
        (by simp only [f, g]; omega)
    · exact kill (x / 2 + 1) ((ih _ (by omega)).2.1 (by omega)) (by omega)
        (by simp only [f, g]; omega)
    · obtain ⟨i, hi⟩ : ∃ i, x = 24 * i + 21 := ⟨x / 24, by omega⟩
      have hy1 := (ih (12 * i + 11) (by omega)).2.2 (by omega)
      by_cases hv : padicValNat 3 (12 * i + 11 + 1) % 2 = 1
      · exact kill (12 * i + 11) (hy1.2 hv) (by omega) (by simp only [f, g]; omega)
      · have hi3 : (i + 1) % 3 = 0 := by
          by_contra hi3
          exact hv (Lvl1.val3_odd 1 3 (12 * i + 11 + 1) (4 * (i + 1)) (by norm_num) (by norm_num)
            (by omega) (by omega))
        obtain ⟨t, ht⟩ : ∃ t, i + 1 = 3 * t := ⟨(i + 1) / 3, by omega⟩
        have e36 := Lvl1.val3_rel 0 0 2 2 1 36 (12 * i + 11 + 1) t (by norm_num)
          (by norm_num) (by omega) (by omega) (by omega)
        have hy2 := (ih (24 * t - 1) (by omega)).2.2 (by omega)
        have e24 := Lvl1.val3_rel 0 0 3 1 1 24 (24 * t - 1 + 1) t (by norm_num)
          (by norm_num) (by omega) (by omega) (by omega)
        exact kill (24 * t - 1) (hy2.2 (by omega)) (by omega) (by simp only [f, g]; omega)

/-- Key step: for `n ≡ 0 (mod 6)` with `v₃(n)` odd, `n - 1` is a member. -/
lemma key (n : ℕ) (hc : n % 6 = 0) (hn : 6 ≤ n) (hv : padicValNat 3 n % 2 = 1) : Mem (n - 1) := by
  rcases (by omega : (n - 1) % 12 = 5 ∨ (n - 1) % 12 = 11) with h | h
  · exact (rows35 (n - 1)).2.1 h
  · exact ((rows35 (n - 1)).2.2 h).2 (by rw [show n - 1 + 1 = n by omega]; exact hv)

/-- `n - 1`, `n`, `n + 1` are never all members when `n ≡ 0 (mod 6)`. -/
lemma no_triple (n : ℕ) (hc : n % 6 = 0) (hn : 6 ≤ n) :
    ¬ Mem (n - 1) ∨ ¬ Mem n ∨ ¬ Mem (n + 1) := by
  by_contra hall
  simp only [not_or, not_not] at hall
  obtain ⟨h1, h2, h3⟩ := hall
  have hv3 := (row0 n hc hn).1 h2
  have hv2 := (row1 (n + 1) (by omega) (by omega)).1 h3
  rw [show n + 1 - 1 = n by omega] at hv2
  have h4 : n % 4 = 0 := by
    by_contra h4
    have := Lvl1.val2_exact 1 2 n (n / 2) (by norm_num) (by omega) (by omega)
    omega
  have := ((rows35 (n - 1)).2.2 (by omega)).1 h1
  rw [show n - 1 + 1 = n by omega] at this
  omega

lemma compl3 (x : ℕ) (hc : x % 6 = 3) : IsCompl f g x := ⟨by omega, (rows35 x).1 hc⟩

/-- Every window `(x, x + 4]` contains a non-member. -/
lemma window (x : ℕ) : ∃ e, 0 < e ∧ e ≤ 4 ∧ IsCompl f g (x + e) := by
  rcases (by omega : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5)
    with h | h | h | h | h | h
  · exact ⟨3, by omega, by omega, compl3 _ (by omega)⟩
  · exact ⟨2, by omega, by omega, compl3 _ (by omega)⟩
  · exact ⟨1, by omega, by omega, compl3 _ (by omega)⟩
  · rcases no_triple (x + 3) (by omega) (by omega) with h' | h' | h'
    · exact ⟨2, by omega, by omega, ⟨by omega, by simpa using h'⟩⟩
    · exact ⟨3, by omega, by omega, ⟨by omega, h'⟩⟩
    · exact ⟨4, by omega, by omega, ⟨by omega, h'⟩⟩
  · rcases no_triple (x + 2) (by omega) (by omega) with h' | h' | h'
    · exact ⟨1, by omega, by omega, ⟨by omega, by simpa using h'⟩⟩
    · exact ⟨2, by omega, by omega, ⟨by omega, h'⟩⟩
    · exact ⟨3, by omega, by omega, ⟨by omega, h'⟩⟩
  · exact ⟨4, by omega, by omega, compl3 _ (by omega)⟩

/-- Kimberling's conjecture for A325533: every term is in {1, 2, 3, 4}. -/
theorem main : ∀ n, 1 ≤ n → A325533 n ∈ ({1, 2, 3, 4} : Set ℕ) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := compl_gap_mem f g (fun y hy => by simp only [f]; omega) {1, 2, 3, 4} ?_ k
  · simpa [A325533, A325443] using this
  · intro x d hx hd hpd hfirst
    obtain ⟨e, he0, heD, hce⟩ := window x
    have := first_gap_le _ he0 hce hfirst
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

end A325533

#print axioms A325533.main
