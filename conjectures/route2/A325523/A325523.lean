-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

set_option linter.dupNamespace false

/-! # OEIS A325523: Kimberling's conjecture on the differences of A325430

* A325523 (Clark Kimberling, 2019): "Difference sequence of A325430."
  Conjecture line: "See A325417 for a guide to related sequences. Conjecture: every term is in {1,2,3,5}."
* A325430: "Complement of A325429."
* A325429: "a(n) is the least number not 3*a(m) or floor(3*a(m)/2) for any m < n."

Main theorem: `A325523.main`. -/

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

namespace A325523

open Avoid

/-- First map in the name of A325429. -/
def f (y : ℕ) : ℕ := 3 * y

/-- Second map in the name of A325429. -/
def g (y : ℕ) : ℕ := 3 * y / 2

/-- OEIS A325429 (offset 1): a(n) is the least number not 3*a(m) or floor(3*a(m)/2) for any m < n. -/
def A325429 (n : ℕ) : ℕ := seq f g (n - 1)

example : (List.range' 1 40).map A325429 = [1, 2, 4, 5, 8, 9, 10, 11, 14, 17, 18, 19, 20, 22, 23, 26, 29, 31, 32, 35, 36, 37, 38, 40, 41, 44, 45, 47, 49, 50, 53, 56, 58, 59, 62, 63, 64, 65, 68, 71] := by decide +kernel

/-- OEIS A325430 (offset 1): the positive integers not in A325429, in increasing order. -/
noncomputable def A325430 (n : ℕ) : ℕ := Nat.nth (IsCompl f g) (n - 1)

lemma range_A325429 : Set.range A325429 = Set.range (seq f g) := by
  ext x; constructor
  · rintro ⟨n, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨n, rfl⟩; exact ⟨n + 1, by simp [A325429]⟩

/-- `IsCompl f g` is exactly "positive and not a term of A325429". -/
lemma isCompl_iff (x : ℕ) : IsCompl f g x ↔ 0 < x ∧ x ∉ Set.range A325429 := by
  rw [range_A325429]; rfl

lemma A325430_1 : A325430 1 = 3 := by
  unfold A325430; rw [show 1 - 1 = Nat.count (IsCompl f g) 3 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325430_2 : A325430 2 = 6 := by
  unfold A325430; rw [show 2 - 1 = Nat.count (IsCompl f g) 6 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325430_3 : A325430 3 = 7 := by
  unfold A325430; rw [show 3 - 1 = Nat.count (IsCompl f g) 7 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325430_4 : A325430 4 = 12 := by
  unfold A325430; rw [show 4 - 1 = Nat.count (IsCompl f g) 12 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325430_5 : A325430 5 = 13 := by
  unfold A325430; rw [show 5 - 1 = Nat.count (IsCompl f g) 13 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325430_6 : A325430 6 = 15 := by
  unfold A325430; rw [show 6 - 1 = Nat.count (IsCompl f g) 15 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325430_7 : A325430 7 = 16 := by
  unfold A325430; rw [show 7 - 1 = Nat.count (IsCompl f g) 16 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325430_8 : A325430 8 = 21 := by
  unfold A325430; rw [show 8 - 1 = Nat.count (IsCompl f g) 21 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325430_9 : A325430 9 = 24 := by
  unfold A325430; rw [show 9 - 1 = Nat.count (IsCompl f g) 24 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325430_10 : A325430 10 = 25 := by
  unfold A325430; rw [show 10 - 1 = Nat.count (IsCompl f g) 25 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325430_11 : A325430 11 = 27 := by
  unfold A325430; rw [show 11 - 1 = Nat.count (IsCompl f g) 27 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325430_12 : A325430 12 = 28 := by
  unfold A325430; rw [show 12 - 1 = Nat.count (IsCompl f g) 28 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325430_13 : A325430 13 = 30 := by
  unfold A325430; rw [show 13 - 1 = Nat.count (IsCompl f g) 30 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325430_14 : A325430 14 = 33 := by
  unfold A325430; rw [show 14 - 1 = Nat.count (IsCompl f g) 33 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325430_15 : A325430 15 = 34 := by
  unfold A325430; rw [show 15 - 1 = Nat.count (IsCompl f g) 34 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325430_16 : A325430 16 = 39 := by
  unfold A325430; rw [show 16 - 1 = Nat.count (IsCompl f g) 39 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)

/-- OEIS A325523 (offset 1): the difference sequence of A325430. -/
noncomputable def A325523 (n : ℕ) : ℕ := A325430 (n + 1) - A325430 n

example : A325523 1 = 3 := by rw [A325523, A325430_2, A325430_1]
example : A325523 2 = 1 := by rw [A325523, A325430_3, A325430_2]
example : A325523 3 = 5 := by rw [A325523, A325430_4, A325430_3]
example : A325523 4 = 1 := by rw [A325523, A325430_5, A325430_4]
example : A325523 5 = 2 := by rw [A325523, A325430_6, A325430_5]
example : A325523 6 = 1 := by rw [A325523, A325430_7, A325430_6]
example : A325523 7 = 5 := by rw [A325523, A325430_8, A325430_7]
example : A325523 8 = 3 := by rw [A325523, A325430_9, A325430_8]
example : A325523 9 = 1 := by rw [A325523, A325430_10, A325430_9]
example : A325523 10 = 2 := by rw [A325523, A325430_11, A325430_10]
example : A325523 11 = 1 := by rw [A325523, A325430_12, A325430_11]
example : A325523 12 = 2 := by rw [A325523, A325430_13, A325430_12]
example : A325523 13 = 3 := by rw [A325523, A325430_14, A325430_13]
example : A325523 14 = 1 := by rw [A325523, A325430_15, A325430_14]
example : A325523 15 = 5 := by rw [A325523, A325430_16, A325430_15]

lemma compl_ge (x : ℕ) (hx : IsCompl f g x) : 3 ≤ x := by
  by_contra hc
  interval_cases x <;> revert hx <;> decide +kernel


lemma window (x : ℕ) (hx : IsCompl f g x) : ∃ e, 0 < e ∧ e ≤ 5 ∧ IsCompl f g (x + e) := by
  have h := Nat.mod_lt x (show 36 > 0 by norm_num)
  have hx0 := compl_ge x hx
  interval_cases hr : x % 36
  · exact ⟨3, by omega, by omega, compl_of_pre f g (y := 2 * (x + 3) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact ⟨2, by omega, by omega, compl_of_pre f g (y := 2 * (x + 2) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact ⟨3, by omega, by omega, compl_of_pre f g (y := (x + 3) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inl (by simp only [f]; omega))⟩
  · exact ⟨2, by omega, by omega, compl_of_pre f g (y := (x + 2) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inl (by simp only [f]; omega))⟩
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact ⟨1, by omega, by omega, compl_of_pre f g (y := (2 * (x + 1) + 1) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact ⟨5, by omega, by omega, compl_of_pre f g (y := 2 * (x + 5) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact ⟨3, by omega, by omega, compl_of_pre f g (y := 2 * (x + 3) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact ⟨2, by omega, by omega, compl_of_pre f g (y := 2 * (x + 2) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact ⟨3, by omega, by omega, compl_of_pre f g (y := (x + 3) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inl (by simp only [f]; omega))⟩
  · exact ⟨2, by omega, by omega, compl_of_pre f g (y := (x + 2) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inl (by simp only [f]; omega))⟩
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact ⟨1, by omega, by omega, compl_of_pre f g (y := (2 * (x + 1) + 1) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact ⟨5, by omega, by omega, compl_of_pre f g (y := 2 * (x + 5) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact ⟨3, by omega, by omega, compl_of_pre f g (y := 2 * (x + 3) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact ⟨2, by omega, by omega, compl_of_pre f g (y := 2 * (x + 2) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact ⟨3, by omega, by omega, compl_of_pre f g (y := (x + 3) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inl (by simp only [f]; omega))⟩
  · exact ⟨2, by omega, by omega, compl_of_pre f g (y := (x + 2) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inl (by simp only [f]; omega))⟩
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact ⟨1, by omega, by omega, compl_of_pre f g (y := (2 * (x + 1) + 1) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact ⟨5, by omega, by omega, compl_of_pre f g (y := 2 * (x + 5) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact ⟨3, by omega, by omega, compl_of_pre f g (y := 2 * (x + 3) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact ⟨2, by omega, by omega, compl_of_pre f g (y := 2 * (x + 2) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact ⟨3, by omega, by omega, compl_of_pre f g (y := (x + 3) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inl (by simp only [f]; omega))⟩
  · exact ⟨2, by omega, by omega, compl_of_pre f g (y := (x + 2) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inl (by simp only [f]; omega))⟩
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact ⟨1, by omega, by omega, compl_of_pre f g (y := (2 * (x + 1) + 1) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact ⟨5, by omega, by omega, compl_of_pre f g (y := 2 * (x + 5) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2

lemma no_gap_4 (x : ℕ) (hx : IsCompl f g x) : (∃ e, 0 < e ∧ e < 4 ∧ IsCompl f g (x + e)) ∨ ¬ IsCompl f g (x + 4) := by
  have h := Nat.mod_lt x (show 36 > 0 by norm_num)
  have hx0 := compl_ge x hx
  interval_cases hr : x % 36
  · exact Or.inl ⟨3, by omega, by omega, compl_of_pre f g (y := 2 * (x + 3) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact Or.inr fun hc => hc.2 (mem_of_noPre f g (by omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩))
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact Or.inl ⟨3, by omega, by omega, compl_of_pre f g (y := (x + 3) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inl (by simp only [f]; omega))⟩
  · exact Or.inr fun hc => hc.2 (mem_of_noPre f g (by omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩))
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact Or.inl ⟨1, by omega, by omega, compl_of_pre f g (y := (2 * (x + 1) + 1) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact Or.inr fun hc => hc.2 (mem_of_noPre f g (by omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩))
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact Or.inl ⟨3, by omega, by omega, compl_of_pre f g (y := 2 * (x + 3) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact Or.inr fun hc => hc.2 (mem_of_noPre f g (by omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩))
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact Or.inl ⟨3, by omega, by omega, compl_of_pre f g (y := (x + 3) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inl (by simp only [f]; omega))⟩
  · exact Or.inr fun hc => hc.2 (mem_of_noPre f g (by omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩))
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact Or.inl ⟨1, by omega, by omega, compl_of_pre f g (y := (2 * (x + 1) + 1) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact Or.inr fun hc => hc.2 (mem_of_noPre f g (by omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩))
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact Or.inl ⟨3, by omega, by omega, compl_of_pre f g (y := 2 * (x + 3) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact Or.inr fun hc => hc.2 (mem_of_noPre f g (by omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩))
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact Or.inl ⟨3, by omega, by omega, compl_of_pre f g (y := (x + 3) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inl (by simp only [f]; omega))⟩
  · exact Or.inr fun hc => hc.2 (mem_of_noPre f g (by omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩))
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact Or.inl ⟨1, by omega, by omega, compl_of_pre f g (y := (2 * (x + 1) + 1) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact Or.inr fun hc => hc.2 (mem_of_noPre f g (by omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩))
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact Or.inl ⟨3, by omega, by omega, compl_of_pre f g (y := 2 * (x + 3) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact Or.inr fun hc => hc.2 (mem_of_noPre f g (by omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩))
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact Or.inl ⟨3, by omega, by omega, compl_of_pre f g (y := (x + 3) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inl (by simp only [f]; omega))⟩
  · exact Or.inr fun hc => hc.2 (mem_of_noPre f g (by omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩))
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2
  · exact Or.inl ⟨1, by omega, by omega, compl_of_pre f g (y := (2 * (x + 1) + 1) / 3) (by omega) (by omega) (by omega) (fun z _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩) (Or.inr (by simp only [g]; omega))⟩
  · exact Or.inr fun hc => hc.2 (mem_of_noPre f g (by omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩))
  · exact absurd (mem_of_noPre f g (by have := hx.1; omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)) hx.2

/-- Kimberling's conjecture for A325523: every term is in {1, 2, 3, 5}. -/
theorem main : ∀ n, 1 ≤ n → A325523 n ∈ ({1, 2, 3, 5} : Set ℕ) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := compl_gap_mem f g (fun y hy => by simp only [f]; omega) {1, 2, 3, 5} ?_ k
  · simpa [A325523, A325430] using this
  · intro x d hx hd hpd hfirst
    obtain ⟨e, he0, heD, hce⟩ := window x hx
    have hle := first_gap_le _ he0 hce hfirst
    have h4 : d ≠ 4 := by
      rintro rfl
      rcases no_gap_4 x hx with ⟨e', he'0, he'g, hce'⟩ | hn
      · exact hfirst e' he'0 he'g hce'
      · exact hn hpd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

end A325523

#print axioms A325523.main
