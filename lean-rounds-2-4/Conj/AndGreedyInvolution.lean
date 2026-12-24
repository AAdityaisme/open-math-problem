-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# OEIS A238757 and A238758 are self-inverse permutations (Paul Tek, 2014)

The two sequences are defined literally: the lexicographically earliest sequence of distinct positive
integers `a(1), a(2), ...` such that `n AND a(n) = 0` (A238757), or `n AND a(n)` is a power of 2 (A238758).
Indices and values are `ℕ+`.

The only property of the two relations that the involution proof uses is symmetry.
-/

namespace AndGreedyInvolution

/-- A sequence of distinct positive integers with `R n (a n)` for every `n > 0`. -/
def Valid (R : ℕ+ → ℕ+ → Prop) (a : ℕ+ → ℕ+) : Prop :=
  Function.Injective a ∧ ∀ n, R n (a n)

/-- `a` is the lexicographically earliest valid sequence: it is valid, and every other valid
sequence is larger at the first place where they differ. -/
def LexEarliest (R : ℕ+ → ℕ+ → Prop) (a : ℕ+ → ℕ+) : Prop :=
  Valid R a ∧ ∀ b, Valid R b → b ≠ a → ∃ n, (∀ k < n, b k = a k) ∧ a n < b n

/-- The relation of A238757. -/
def RelZero (n m : ℕ+) : Prop := (m : ℕ) &&& (n : ℕ) = 0

/-- The relation of A238758. -/
def RelPow (n m : ℕ+) : Prop := ∃ k : ℕ, (m : ℕ) &&& (n : ℕ) = 2 ^ k

/-- Term-by-term greedy rule: `a n` is the least unused value related to `n`. -/
def IsGreedy (R : ℕ+ → ℕ+ → Prop) (a : ℕ+ → ℕ+) : Prop :=
  ∀ n, IsLeast {m | (∀ k < n, a k ≠ m) ∧ R n m} (a n)

variable {R : ℕ+ → ℕ+ → Prop}

theorem IsGreedy.injective {a : ℕ+ → ℕ+} (h : IsGreedy R a) : Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hlt
  · exact absurd hij ((h j).1.1 i hlt)
  · exact heq
  · exact absurd hij.symm ((h i).1.1 j hlt)

/-- The greedy sequence of a symmetric relation is an involution. -/
theorem IsGreedy.involutive (hR : ∀ n m, R n m → R m n) {a : ℕ+ → ℕ+} (h : IsGreedy R a) :
    Function.Involutive a := by
  have inj := h.injective
  have le_of : ∀ n m, R n m → (∀ k < n, a k ≠ m) → a n ≤ m := fun n m hr hk => (h n).2 ⟨hk, hr⟩
  have key : ∀ N i j : ℕ+, i ≤ N → j ≤ N → a i = j → a j = i := by
    intro N
    induction N using PNat.strongInductionOn with
    | _ N ih =>
    have ih' : ∀ i j, i < N → j < N → a i = j → a j = i := fun i j hi hj hij =>
      ih (max i j) (max_lt hi hj) i j (le_max_left _ _) (le_max_right _ _) hij
    have up : ∀ j, j < N → a j = N → a N = j := by
      intro j hj hjN
      have h1 : a N ≤ j := le_of N j (hR _ _ (hjN ▸ (h j).1.2)) fun i hi hij => by
        have := ih' i j hi hj hij
        exact hi.ne (this.symm.trans hjN)
      by_contra hne
      have hm : a N < j := lt_of_le_of_ne h1 hne
      have h2 : a (a N) ≤ N := le_of _ N (hR _ _ (h N).1.2) fun i hi hiN =>
        absurd (inj (hiN.trans hjN.symm)) (hi.trans hm).ne
      rcases h2.lt_or_eq with h3 | h3
      · have := ih' (a N) (a (a N)) (hm.trans hj) h3 rfl
        exact h3.ne (inj this)
      · exact hm.ne (inj (h3.trans hjN.symm))
    have down : ∀ j, j < N → a N = j → a j = N := by
      intro j hj hNj
      have h2 : a j ≤ N := le_of j N (hR _ _ (hNj ▸ (h N).1.2)) fun i hi hiN =>
        absurd ((up i (hi.trans hj) hiN).symm.trans hNj) hi.ne
      rcases h2.lt_or_eq with h3 | h3
      · have := ih' j (a j) hj h3 rfl
        exact absurd (inj (this.trans hNj.symm)) h3.ne
      · exact h3
    intro i j hi hj hij
    rcases hi.lt_or_eq with hi | rfl
    · rcases hj.lt_or_eq with hj | rfl
      · exact ih' i j hi hj hij
      · exact up i hi hij
    · rcases hj.lt_or_eq with hj | rfl
      · exact down j hj hij
      · exact hij
  exact fun n => key (max n (a n)) n (a n) (le_max_left _ _) (le_max_right _ _) rfl

theorem exists_unused (hinf : ∀ n, {m | R n m}.Infinite) (n : ℕ+) (f : ∀ k : ℕ+, k < n → ℕ+) :
    {m | (∀ k (hk : k < n), f k hk ≠ m) ∧ R n m}.Nonempty := by
  have hfin : (Set.range fun k : Set.Iio n => f k.1 k.2).Finite := Set.finite_range _
  obtain ⟨m, hm, hm'⟩ := (hinf n).exists_notMem_finite hfin
  exact ⟨m, fun k hk hkm => hm' ⟨⟨k, hk⟩, hkm⟩, hm⟩

/-- The greedy sequence, by well-founded recursion. -/
noncomputable def greedy (hinf : ∀ n, {m | R n m}.Infinite) : ℕ+ → ℕ+ :=
  (wellFounded_lt (α := ℕ+)).fix fun n f =>
    (wellFounded_lt (α := ℕ+)).min _ (exists_unused hinf n f)

theorem greedy_isGreedy (hinf : ∀ n, {m | R n m}.Infinite) : IsGreedy R (greedy hinf) := by
  intro n
  have e : greedy hinf n = (wellFounded_lt (α := ℕ+)).min _
      (exists_unused hinf n fun k _ => greedy hinf k) := by
    conv_lhs => rw [greedy, WellFounded.fix_eq]
    rfl
  rw [e]
  exact ⟨WellFounded.min_mem _ _ _, fun m hm => not_lt.1 (WellFounded.not_lt_min _ _ hm)⟩

theorem IsGreedy.lexEarliest {a : ℕ+ → ℕ+} (h : IsGreedy R a) : LexEarliest R a := by
  refine ⟨⟨h.injective, fun n => (h n).1.2⟩, fun b hb hne => ?_⟩
  have hex : {n | b n ≠ a n}.Nonempty := Function.ne_iff.1 hne
  let n := (wellFounded_lt (α := ℕ+)).min _ hex
  have hn : b n ≠ a n := WellFounded.min_mem _ _ hex
  have hlt : ∀ k < n, b k = a k := fun k hk => by
    by_contra hk'
    exact WellFounded.not_lt_min (wellFounded_lt (α := ℕ+)) _ hk' hk
  refine ⟨n, hlt, lt_of_le_of_ne ((h n).2 ⟨fun k hk hkn => ?_, hb.2 n⟩) hn.symm⟩
  exact hk.ne (hb.1 ((hlt k hk).trans hkn))

theorem LexEarliest.unique {a b : ℕ+ → ℕ+} (ha : LexEarliest R a) (hb : LexEarliest R b) :
    b = a := by
  by_contra hne
  obtain ⟨n, hn, hlt⟩ := ha.2 b hb.1 hne
  obtain ⟨m, hm, hlt'⟩ := hb.2 a ha.1 (Ne.symm hne)
  rcases lt_trichotomy n m with h | rfl | h
  · exact hlt.ne (hm n h)
  · exact lt_asymm hlt hlt'
  · exact hlt'.ne (hn m h)

/-- Existence, uniqueness, bijectivity and self-inverseness of the lexicographically earliest
sequence of a symmetric relation in which every `n` has infinitely many partners. -/
theorem symmetric_main (hR : ∀ n m, R n m → R m n) (hinf : ∀ n, {m | R n m}.Infinite) :
    (∃ a, LexEarliest R a) ∧
      ∀ a, LexEarliest R a → Function.Bijective a ∧ ∀ n, a (a n) = n := by
  have hg := greedy_isGreedy hinf
  refine ⟨⟨_, hg.lexEarliest⟩, fun a ha => ?_⟩
  obtain rfl := hg.lexEarliest.unique ha
  have := hg.involutive hR
  exact ⟨this.bijective, this⟩

theorem infinite_of_unbounded {s : Set ℕ+} (h : ∀ B : ℕ+, ∃ m ∈ s, B < m) : s.Infinite :=
  Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => by
    obtain ⟨m, hm, hlt⟩ := h B
    exact (hB hm).not_gt hlt

theorem testBit_large {n j : ℕ} (h : n ≤ j) : n.testBit j = false :=
  Nat.testBit_lt_two_pow (h.trans_lt j.lt_two_pow_self)

theorem relZero_infinite (n : ℕ+) : {m | RelZero n m}.Infinite := by
  refine infinite_of_unbounded fun B => ⟨⟨2 ^ (n + B : ℕ), by positivity⟩, ?_, ?_⟩
  · change 2 ^ (n + B : ℕ) &&& (n : ℕ) = 0
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : (n + B : ℕ) = i
    · rw [testBit_large (by omega : (n : ℕ) ≤ i), Bool.and_false]
    · simp [hi]
  · change (B : ℕ) < 2 ^ (n + B : ℕ)
    exact (Nat.le_add_left _ _).trans_lt (Nat.lt_two_pow_self)

theorem relPow_infinite (n : ℕ+) : {m | RelPow n m}.Infinite := by
  obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero n.pos.ne'
  refine infinite_of_unbounded fun B => ?_
  have hge : 2 ^ (n + B : ℕ) ≤ 2 ^ (n + B : ℕ) ||| 2 ^ k := Nat.left_le_or
  have hB : (B : ℕ) < 2 ^ (n + B : ℕ) := (Nat.le_add_left _ _).trans_lt (Nat.lt_two_pow_self)
  refine ⟨⟨2 ^ (n + B : ℕ) ||| 2 ^ k, by omega⟩, ⟨k, ?_⟩, hB.trans_le hge⟩
  change (2 ^ (n + B : ℕ) ||| 2 ^ k) &&& (n : ℕ) = 2 ^ k
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
  by_cases hik : k = i
  · subst hik; simp [hk]
  · by_cases hi : (n + B : ℕ) = i
    · rw [testBit_large (by omega : (n : ℕ) ≤ i)]; simp [hik]
    · simp [hik, hi]

/-- **A238757.** The lexicographically earliest sequence of distinct positive integers with
`a(n) AND n = 0` exists, and it is a self-inverse permutation of the positive integers. -/
theorem A238757_self_inverse :
    (∃ a, LexEarliest RelZero a) ∧
      ∀ a, LexEarliest RelZero a → Function.Bijective a ∧ ∀ n, a (a n) = n :=
  symmetric_main (fun n m h => by rw [RelZero, Nat.land_comm]; exact h) relZero_infinite

/-- **A238758.** The lexicographically earliest sequence of distinct positive integers with
`a(n) AND n` a power of 2 exists, and it is a self-inverse permutation of the positive integers. -/
theorem A238758_self_inverse :
    (∃ a, LexEarliest RelPow a) ∧
      ∀ a, LexEarliest RelPow a → Function.Bijective a ∧ ∀ n, a (a n) = n :=
  symmetric_main (fun n m ⟨k, h⟩ => ⟨k, by rw [Nat.land_comm]; exact h⟩) relPow_infinite

end AndGreedyInvolution

#print axioms AndGreedyInvolution.A238757_self_inverse
#print axioms AndGreedyInvolution.A238758_self_inverse
