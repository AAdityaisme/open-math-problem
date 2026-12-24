-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

set_option linter.dupNamespace false

/-! # OEIS A325519: Kimberling's conjecture on the differences of A325426

* A325519 (Clark Kimberling, 2019): "Difference sequence of A325426."
  Conjecture line: "See A325417 for a guide to related sequences. Conjecture: every term is in {1,2,3,4,5,6,7}."
* A325426: "Complement of A325425."
* A325425: "a(n) is the least number not 2*a(m) or floor(3*a(m)/2) for any m < n."

Main theorem: `A325519.main`.
The proof follows section 3 of `last-five-proofs.md` (lemmas C1 to C8): eight residues
modulo 36 are always non-members (C3, C4), and C8 puts a non-member among `36k`, `36k + 3`,
`36k + 4`. C8 rests on C2 (`x ∈ S ↔ 3x ∈ S`) and the walk lemma C6. -/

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


namespace A325519

open Avoid

/-- First map in the name of A325425. -/
def f (y : ℕ) : ℕ := 2 * y

/-- Second map in the name of A325425. -/
def g (y : ℕ) : ℕ := 3 * y / 2

/-- OEIS A325425 (offset 1): a(n) is the least number not 2*a(m) or floor(3*a(m)/2) for any m < n. -/
def A325425 (n : ℕ) : ℕ := seq f g (n - 1)

example : (List.range' 1 40).map A325425 = [1, 3, 5, 8, 9, 11, 14, 15, 17, 19, 20, 23, 24, 26, 27, 29, 31, 32, 33, 35, 37, 41, 42, 44, 45, 47, 50, 51, 53, 56, 57, 59, 60, 65, 68, 69, 71, 72, 73, 77] := by decide +kernel

/-- OEIS A325426 (offset 1): the positive integers not in A325425, in increasing order. -/
noncomputable def A325426 (n : ℕ) : ℕ := Nat.nth (IsCompl f g) (n - 1)

lemma range_A325425 : Set.range A325425 = Set.range (seq f g) := by
  ext x; constructor
  · rintro ⟨n, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨n, rfl⟩; exact ⟨n + 1, by simp [A325425]⟩

/-- `IsCompl f g` is exactly "positive and not a term of A325425". -/
lemma isCompl_iff (x : ℕ) : IsCompl f g x ↔ 0 < x ∧ x ∉ Set.range A325425 := by
  rw [range_A325425]; rfl

lemma A325426_1 : A325426 1 = 2 := by
  unfold A325426; rw [show 1 - 1 = Nat.count (IsCompl f g) 2 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_2 : A325426 2 = 4 := by
  unfold A325426; rw [show 2 - 1 = Nat.count (IsCompl f g) 4 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_3 : A325426 3 = 6 := by
  unfold A325426; rw [show 3 - 1 = Nat.count (IsCompl f g) 6 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_4 : A325426 4 = 7 := by
  unfold A325426; rw [show 4 - 1 = Nat.count (IsCompl f g) 7 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_5 : A325426 5 = 10 := by
  unfold A325426; rw [show 5 - 1 = Nat.count (IsCompl f g) 10 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_6 : A325426 6 = 12 := by
  unfold A325426; rw [show 6 - 1 = Nat.count (IsCompl f g) 12 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_7 : A325426 7 = 13 := by
  unfold A325426; rw [show 7 - 1 = Nat.count (IsCompl f g) 13 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_8 : A325426 8 = 16 := by
  unfold A325426; rw [show 8 - 1 = Nat.count (IsCompl f g) 16 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_9 : A325426 9 = 18 := by
  unfold A325426; rw [show 9 - 1 = Nat.count (IsCompl f g) 18 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_10 : A325426 10 = 21 := by
  unfold A325426; rw [show 10 - 1 = Nat.count (IsCompl f g) 21 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_11 : A325426 11 = 22 := by
  unfold A325426; rw [show 11 - 1 = Nat.count (IsCompl f g) 22 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_12 : A325426 12 = 25 := by
  unfold A325426; rw [show 12 - 1 = Nat.count (IsCompl f g) 25 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_13 : A325426 13 = 28 := by
  unfold A325426; rw [show 13 - 1 = Nat.count (IsCompl f g) 28 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_14 : A325426 14 = 30 := by
  unfold A325426; rw [show 14 - 1 = Nat.count (IsCompl f g) 30 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_15 : A325426 15 = 34 := by
  unfold A325426; rw [show 15 - 1 = Nat.count (IsCompl f g) 34 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_16 : A325426 16 = 36 := by
  unfold A325426; rw [show 16 - 1 = Nat.count (IsCompl f g) 36 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_17 : A325426 17 = 38 := by
  unfold A325426; rw [show 17 - 1 = Nat.count (IsCompl f g) 38 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_18 : A325426 18 = 39 := by
  unfold A325426; rw [show 18 - 1 = Nat.count (IsCompl f g) 39 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_19 : A325426 19 = 40 := by
  unfold A325426; rw [show 19 - 1 = Nat.count (IsCompl f g) 40 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_20 : A325426 20 = 43 := by
  unfold A325426; rw [show 20 - 1 = Nat.count (IsCompl f g) 43 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)
lemma A325426_21 : A325426 21 = 46 := by
  unfold A325426; rw [show 21 - 1 = Nat.count (IsCompl f g) 46 by decide +kernel]
  exact Nat.nth_count (by decide +kernel)

/-- OEIS A325519 (offset 1): the difference sequence of A325426. -/
noncomputable def A325519 (n : ℕ) : ℕ := A325426 (n + 1) - A325426 n

example : A325519 1 = 2 := by rw [A325519, A325426_2, A325426_1]
example : A325519 2 = 2 := by rw [A325519, A325426_3, A325426_2]
example : A325519 3 = 1 := by rw [A325519, A325426_4, A325426_3]
example : A325519 4 = 3 := by rw [A325519, A325426_5, A325426_4]
example : A325519 5 = 2 := by rw [A325519, A325426_6, A325426_5]
example : A325519 6 = 1 := by rw [A325519, A325426_7, A325426_6]
example : A325519 7 = 3 := by rw [A325519, A325426_8, A325426_7]
example : A325519 8 = 2 := by rw [A325519, A325426_9, A325426_8]
example : A325519 9 = 3 := by rw [A325519, A325426_10, A325426_9]
example : A325519 10 = 1 := by rw [A325519, A325426_11, A325426_10]
example : A325519 11 = 3 := by rw [A325519, A325426_12, A325426_11]
example : A325519 12 = 3 := by rw [A325519, A325426_13, A325426_12]
example : A325519 13 = 2 := by rw [A325519, A325426_14, A325426_13]
example : A325519 14 = 4 := by rw [A325519, A325426_15, A325426_14]
example : A325519 15 = 2 := by rw [A325519, A325426_16, A325426_15]
example : A325519 16 = 2 := by rw [A325519, A325426_17, A325426_16]
example : A325519 17 = 1 := by rw [A325519, A325426_18, A325426_17]
example : A325519 18 = 1 := by rw [A325519, A325426_19, A325426_18]
example : A325519 19 = 3 := by rw [A325519, A325426_20, A325426_19]
example : A325519 20 = 3 := by rw [A325519, A325426_21, A325426_20]

/-- Membership in the base sequence A325425. -/
abbrev Mem (n : ℕ) : Prop := n ∈ Set.range (seq f g)

/-- A member `p < n` with `f p = n` or `g p = n` makes `n` a non-member. -/
lemma not_mem {n p : ℕ} (hp : Mem p) (hpn : p < n) (h : f p = n ∨ g p = n) : ¬ Mem n :=
  not_mem_of_pre f g hp hpn h

/-- A non-member `n ≥ 1` has a member preimage below it. -/
lemma exists_pre {n : ℕ} (h1 : 1 ≤ n) (h : ¬ Mem n) :
    ∃ p, p < n ∧ Mem p ∧ (f p = n ∨ g p = n) := by
  by_contra hc
  exact h ((mem_range_iff f g n).2 ⟨h1, fun y hy hm =>
    ⟨fun e => hc ⟨y, hy, hm, Or.inl e⟩, fun e => hc ⟨y, hy, hm, Or.inr e⟩⟩⟩)

/-- If `p` is the only preimage of `n` below `n`, then `n` is a member iff `p` is not. -/
lemma mem_iff_not {n p : ℕ} (h1 : 1 ≤ n) (hpn : p < n) (hp : f p = n ∨ g p = n)
    (hu : ∀ y, y < n → (f y = n ∨ g y = n) → y = p) : Mem n ↔ ¬ Mem p := by
  constructor
  · intro hn hm
    exact not_mem hm hpn hp hn
  · intro hm
    exact (mem_range_iff f g n).2 ⟨h1, fun y hy hmy =>
      ⟨fun hF => hm (hu y hy (Or.inl hF) ▸ hmy), fun hF => hm (hu y hy (Or.inr hF) ▸ hmy)⟩⟩

/-- C1: every `x ≡ 5 (mod 6)` is a member (it has no preimage). -/
lemma c1 (x : ℕ) (hx : x % 6 = 5) : Mem x :=
  mem_of_noPre f g (by omega) (fun y _ _ => ⟨by simp only [f]; omega, by simp only [g]; omega⟩)

/-- C2: `x` is a member iff `3x` is. -/
theorem c2 : ∀ x, Mem x ↔ Mem (3 * x) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  constructor
  · intro hx
    have hx1 := ((mem_range_iff f g x).1 hx).1
    refine (mem_range_iff f g _).2 ⟨by omega, fun y hy hmy => ⟨fun hF => ?_, fun hG => ?_⟩⟩
    · simp only [f] at hF
      exact not_mem hx (show x < y by omega) (Or.inr (by simp only [g]; omega)) hmy
    · simp only [g] at hG
      exact not_mem hx (show x < y by omega) (Or.inl (by simp only [f]; omega)) hmy
  · intro h3
    by_contra hx
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · have := ((mem_range_iff f g _).1 h3).1
      omega
    obtain ⟨p, hpx, hp, hpre⟩ := exists_pre hx0 hx
    have hp1 := ((mem_range_iff f g p).1 hp).1
    rcases hpre with hF | hG
    · simp only [f] at hF
      exact not_mem ((ih p hpx).1 hp) (by omega) (Or.inl (by simp only [f]; omega)) h3
    · simp only [g] at hG
      obtain ⟨t, rfl | rfl⟩ : ∃ t, p = 2 * t ∨ p = 2 * t + 1 := ⟨p / 2, by omega⟩
      · exact not_mem ((ih _ hpx).1 hp) (by omega) (Or.inr (by simp only [g]; omega)) h3
      · have h2x : Mem (2 * x) :=
          (mem_iff_not (n := 2 * x) (p := x) (by omega) (by omega) (Or.inl (by simp only [f]))
            (fun y _ h => by rcases h with h | h <;> simp only [f, g] at h <;> omega)).2 hx
        exact not_mem h2x (by omega) (Or.inr (by simp only [g]; omega)) h3

/-- C2 iterated: `x` is a member iff `3 ^ b * x` is. -/
lemma c2_pow (b x : ℕ) : Mem x ↔ Mem (3 ^ b * x) := by
  induction b with
  | zero => simp
  | succ b ih => rw [ih, c2 (3 ^ b * x), show 3 ^ (b + 1) * x = 3 * (3 ^ b * x) by ring]

/-- C3 (first part): every `x ≡ 7 (mod 9)` is a non-member (preimage `(2x + 1)/3 ≡ 5 (mod 6)`). -/
lemma c3a (x : ℕ) (hx : x % 9 = 7) : ¬ Mem x :=
  not_mem (p := (2 * x + 1) / 3) (c1 _ (by omega)) (by omega) (Or.inr (by simp only [g]; omega))

/-- C3 (second part): every `x ≡ 10 (mod 12)` is a non-member (preimage `x/2 ≡ 5 (mod 6)`). -/
lemma c3b (x : ℕ) (hx : x % 12 = 10) : ¬ Mem x :=
  not_mem (p := x / 2) (c1 _ (by omega)) (by omega) (Or.inl (by simp only [f]; omega))

/-- C3 (third part): every `x ≡ 30 (mod 36)` is a non-member (C2 applied to `x/3 ≡ 10 (mod 12)`). -/
lemma c3c (x : ℕ) (hx : x % 36 = 30) : ¬ Mem x := by
  rw [show x = 3 * (x / 3) by omega, ← c2]
  exact c3b _ (by omega)

/-- C3′: every `x ≡ 14 (mod 18)` is a member (its only preimage `x/2 ≡ 7 (mod 9)` is not). -/
lemma c3' (x : ℕ) (hx : x % 18 = 14) : Mem x :=
  (mem_iff_not (p := x / 2) (by omega) (by omega) (Or.inl (by simp only [f]; omega))
    (fun y _ h => by rcases h with h | h <;> simp only [f, g] at h <;> omega)).2 (c3a _ (by omega))

/-- C4: every `x ≡ 10 (mod 18)` is a non-member (its preimage `x/2` is a member by C1 or C3′). -/
lemma c4 (x : ℕ) (hx : x % 18 = 10) : ¬ Mem x := by
  have hm : Mem (x / 2) := by
    by_cases h : x / 2 % 6 = 5
    · exact c1 _ h
    · exact c3' _ (by omega)
  exact not_mem hm (by omega) (Or.inl (by simp only [f]; omega))

/-- C5: every `x ≡ 16 (mod 24)` is a non-member. -/
lemma c5 (x : ℕ) (hx : x % 24 = 16) : ¬ Mem x := by
  have step : ¬ Mem (x / 4) → ¬ Mem x := fun h =>
    not_mem (p := x / 2)
      ((mem_iff_not (p := x / 4) (by omega) (by omega) (Or.inl (by simp only [f]; omega))
        (fun y _ h => by rcases h with h | h <;> simp only [f, g] at h <;> omega)).2 h)
      (by omega) (Or.inl (by simp only [f]; omega))
  by_cases h0 : x / 24 % 6 = 0
  · exact not_mem (p := (2 * x + 1) / 3) (c1 _ (by omega)) (by omega)
      (Or.inr (by simp only [g]; omega))
  apply step
  by_cases h2 : x / 24 % 6 = 2
  · exact not_mem (p := (x + 2) / 6) (c1 _ (by omega)) (by omega) (Or.inr (by simp only [g]; omega))
  · have hm : Mem (x / 8) := by
      by_cases h4 : x / 24 % 6 = 4
      · exact c3' _ (by omega)
      · exact c1 _ (by omega)
    exact not_mem hm (by omega) (Or.inl (by simp only [f]; omega))

/-- One step of the walk: for even `t ≥ 1`, `3t + 1` is odd and its only preimage is `2t + 1`. -/
lemma step_odd (t : ℕ) (ht : t % 2 = 0) (ht1 : 1 ≤ t) : Mem (3 * t + 1) ↔ ¬ Mem (2 * t + 1) :=
  mem_iff_not (by omega) (by omega) (Or.inr (by simp only [g]; omega))
    (fun y _ h => by rcases h with h | h <;> simp only [f, g] at h <;> omega)

/-- C6: for even `M > 0` and any `c`, `P(1 + 3^c M) = P(1 + 2^c M) xor [c odd]`, written as
`P(1 + 3^c M) ↔ (P(1 + 2^c M) ↔ c even)`. -/
theorem c6 (c : ℕ) : ∀ M, M % 2 = 0 → 0 < M →
    (Mem (1 + 3 ^ c * M) ↔ (Mem (1 + 2 ^ c * M) ↔ c % 2 = 0)) := by
  induction c with
  | zero => intro M _ _; simp
  | succ c ih =>
    intro M hM hM0
    have hP : 0 < 3 ^ c := by positivity
    have hev : 3 ^ c * M % 2 = 0 := by rw [Nat.mul_mod, hM]; simp
    have hpos : 1 ≤ 3 ^ c * M := Nat.mul_pos hP hM0
    have hih := ih (2 * M) (by omega) (by omega)
    rw [show 1 + 3 ^ c * (2 * M) = 2 * (3 ^ c * M) + 1 by ring,
      show 2 ^ c * (2 * M) = 2 ^ (c + 1) * M by ring] at hih
    rw [show 1 + 3 ^ (c + 1) * M = 3 * (3 ^ c * M) + 1 by ring, step_odd _ hev hpos, hih]
    have hc : (c + 1) % 2 = 0 ↔ ¬ c % 2 = 0 := by omega
    rw [hc]
    tauto

/-- `2 ^ b mod 3` is `1` for even `b` and `2` for odd `b`. -/
lemma pow2_mod3 (b : ℕ) : 2 ^ b % 3 = if b % 2 = 0 then 1 else 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

/-- C7: there is no `k ≥ 1` with `4k ∈ S`, `8k + 1 ∉ S` and `9k + 1 ∈ S`. -/
theorem c7 (k : ℕ) (hk : 1 ≤ k) (h4 : Mem (4 * k)) (h8 : ¬ Mem (8 * k + 1))
    (h9 : Mem (9 * k + 1)) : False := by
  have hke : k % 2 = 0 := by
    by_contra hko
    exact c4 (9 * k + 1) (by omega) h9
  have h41 : Mem (4 * k + 1) := by
    have h61 : ¬ Mem (6 * k + 1) := fun h =>
      not_mem h (by omega) (Or.inr (by simp only [g]; omega)) h9
    have hs := step_odd (2 * k) (by omega) (by omega)
    rw [show 3 * (2 * k) + 1 = 6 * k + 1 by ring, show 2 * (2 * k) + 1 = 4 * k + 1 by ring] at hs
    by_contra h
    exact h61 (hs.2 h)
  obtain ⟨b, u, hu3, hkdef⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show k ≠ 0 by omega) 3 (by norm_num)
  have h3b : 3 ^ b % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have hue : u % 2 = 0 := by
    have := Nat.mul_mod (3 ^ b) u 2
    rw [h3b, ← hkdef] at this
    omega
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at hkdef; omega
    · exact h
  have h4u : Mem (4 * u) :=
    (c2_pow b (4 * u)).2 (by rw [show 3 ^ b * (4 * u) = 4 * k by rw [hkdef]; ring]; exact h4)
  have hu2 : u % 3 = 2 := by
    have : u % 3 ≠ 0 := fun h => hu3 (Nat.dvd_of_mod_eq_zero h)
    by_contra h
    exact c5 (4 * u) (by omega) h4u
  have hA := c6 b (4 * u) (by omega) (by omega)
  have hB := c6 b (8 * u) (by omega) (by omega)
  rw [show 1 + 3 ^ b * (4 * u) = 4 * k + 1 by rw [hkdef]; ring,
    show 1 + 2 ^ b * (4 * u) = 4 * (2 ^ b * u) + 1 by ring] at hA
  rw [show 1 + 3 ^ b * (8 * u) = 8 * k + 1 by rw [hkdef]; ring,
    show 1 + 2 ^ b * (8 * u) = 8 * (2 ^ b * u) + 1 by ring] at hB
  have hw3 := Nat.mul_mod (2 ^ b) u 3
  have hw2 : 2 ^ b * u % 2 = 0 := by rw [Nat.mul_mod, hue]; simp
  rw [pow2_mod3 b, hu2] at hw3
  generalize 2 ^ b * u = w at hA hB hw3 hw2
  by_cases hb : b % 2 = 0
  · simp only [hb, ↓reduceIte] at hw3
    exact h8 (hB.2 (iff_of_true (c1 _ (by omega)) hb))
  · simp only [hb, ↓reduceIte] at hw3
    exact hb (hA.1 h41 |>.1 (c1 _ (by omega)))

/-- C8: for `k ≥ 1`, the numbers `36k`, `36k + 3`, `36k + 4` are not all members. -/
theorem c8 (k : ℕ) (hk : 1 ≤ k) : ¬ (Mem (36 * k) ∧ Mem (36 * k + 3) ∧ Mem (36 * k + 4)) := by
  rintro ⟨h0, h3, h4⟩
  have h4k : Mem (4 * k) := by
    rw [c2 (4 * k), c2 (3 * (4 * k)), show 3 * (3 * (4 * k)) = 36 * k by ring]
    exact h0
  have h12 : Mem (12 * k + 1) := by
    rw [c2 (12 * k + 1), show 3 * (12 * k + 1) = 36 * k + 3 by ring]
    exact h3
  have h8 : ¬ Mem (8 * k + 1) := by
    have hs := step_odd (4 * k) (by omega) (by omega)
    rw [show 3 * (4 * k) + 1 = 12 * k + 1 by ring, show 2 * (4 * k) + 1 = 8 * k + 1 by ring] at hs
    exact hs.1 h12
  have h18 : ¬ Mem (18 * k + 2) := fun h =>
    not_mem h (by omega) (Or.inl (by simp only [f]; omega)) h4
  have h9 : Mem (9 * k + 1) := by
    have hs := mem_iff_not (n := 18 * k + 2) (p := 9 * k + 1) (by omega) (by omega)
      (Or.inl (by simp only [f]; omega))
      (fun y _ h => by rcases h with h | h <;> simp only [f, g] at h <;> omega)
    by_contra hc
    exact h18 (hs.2 hc)
  exact c7 k hk h4k h8 h9

/-- C3 and C4 together: the eight residues `7, 10, 16, 22, 25, 28, 30, 34 (mod 36)` are in the
complement. -/
lemma compl_of_res (x : ℕ) (h : x % 9 = 7 ∨ x % 12 = 10 ∨ x % 18 = 10 ∨ x % 36 = 30) :
    IsCompl f g x := by
  refine ⟨by omega, ?_⟩
  rcases h with h | h | h | h
  · exact c3a x h
  · exact c3b x h
  · exact c4 x h
  · exact c3c x h

/-- Every window `(x, x + 7]` contains a member of the complement. -/
lemma window (x : ℕ) : ∃ e, 0 < e ∧ e ≤ 7 ∧ IsCompl f g (x + e) := by
  by_cases hr34 : 34 ≤ x % 36
  · obtain ⟨K, hK⟩ : ∃ K, K = x / 36 + 1 := ⟨_, rfl⟩
    have hc8 := c8 K (by omega)
    have pick : ∀ j, j ≤ 4 → ¬ Mem (36 * K + j) → ∃ e, 0 < e ∧ e ≤ 7 ∧ IsCompl f g (x + e) := by
      intro j hj hn
      refine ⟨36 * K + j - x, by omega, by omega, ?_⟩
      rw [show x + (36 * K + j - x) = 36 * K + j by omega]
      exact ⟨by omega, hn⟩
    by_cases h0 : Mem (36 * K)
    · by_cases h3 : Mem (36 * K + 3)
      · exact pick 4 (by norm_num) (fun h4 => hc8 ⟨h0, h3, h4⟩)
      · exact pick 3 (by norm_num) h3
    · exact pick 0 (by norm_num) (by simpa using h0)
  · have hlt : x % 36 < 34 := by omega
    interval_cases hr : x % 36
    · exact ⟨7, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨6, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨5, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨4, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨3, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨2, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨1, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨3, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨2, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨1, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨6, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨5, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨4, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨3, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨2, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨1, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨6, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨5, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨4, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨3, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨2, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨1, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨3, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨2, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨1, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨3, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨2, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨1, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨2, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨1, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨4, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨3, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨2, by omega, by omega, compl_of_res _ (by omega)⟩
    · exact ⟨1, by omega, by omega, compl_of_res _ (by omega)⟩

/-- Kimberling's conjecture for A325519: every term is in {1, 2, 3, 4, 5, 6, 7}. -/
theorem main : ∀ n, 1 ≤ n → A325519 n ∈ ({1, 2, 3, 4, 5, 6, 7} : Set ℕ) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := compl_gap_mem f g (fun y hy => by simp only [f]; omega) {1, 2, 3, 4, 5, 6, 7} ?_ k
  · simpa [A325519, A325426] using this
  · intro x d _ hd hpd hfirst
    obtain ⟨e, he0, heD, hce⟩ := window x
    have := first_gap_le _ he0 hce hfirst
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

end A325519

#print axioms A325519.main
