-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# Greedy XOR walks: OEIS A340447, A340406 and A340446 are permutations (Rémy Sigrist, 2021)

For a set `S` of allowed steps, the walk starts at `0`; each next term is the unused number
`a n XOR s` with `s ∈ S` as small as possible. `S` is the set of Fibonacci numbers in A340447,
of primes in A340406 and of positive cubes in A340446.

`bijective_iff` holds for every `S`: the walk is a permutation of `ℕ` exactly when every number is
an XOR of elements of `S`.
-/

namespace XorFibonacciGreedy

/-- `a 0 = 0`, and `a n XOR a (n+1)` is the least element of `S` leading to a number not among
`a 0, ..., a n`. -/
def IsGreedy (S : Set ℕ) (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ ∀ n, IsLeast {s | s ∈ S ∧ ∀ i ≤ n, a i ≠ a n ^^^ s} (a n ^^^ a (n + 1))

variable {S : Set ℕ} {a : ℕ → ℕ}

theorem IsGreedy.fresh (h : IsGreedy S a) (n i : ℕ) (hi : i ≤ n) : a i ≠ a (n + 1) := by
  have := (h.2 n).1.2 i hi
  rwa [Nat.xor_xor_cancel_left] at this

theorem IsGreedy.injective (h : IsGreedy S a) : Function.Injective a := by
  have key : ∀ i j, i < j → a i ≠ a j := by
    intro i j hij
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact h.fresh k i (by omega)
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hlt
  · exact absurd hij (key i j hlt)
  · exact heq
  · exact absurd hij.symm (key j i hlt)

theorem xor_cancel_outer (s u v : ℕ) : s ^^^ (u ^^^ (v ^^^ s)) = u ^^^ v := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases s.testBit i <;> cases u.testBit i <;> cases v.testBit i <;> rfl

theorem xor_cancel_pair (s u v : ℕ) : u ^^^ v ^^^ (u ^^^ (v ^^^ s)) = s := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases s.testBit i <;> cases u.testBit i <;> cases v.testBit i <;> rfl

theorem xor_cancel_mid (u v w : ℕ) : u ^^^ v ^^^ (v ^^^ w) = u ^^^ w := by
  rw [Nat.xor_assoc, Nat.xor_xor_cancel_left]

/-! ### The XOR span of the steps below a bound -/

/-- XORs of elements of `S` that are less than the bound. -/
def W (S : Set ℕ) : ℕ → Set ℕ
  | 0 => {0}
  | s + 1 => {x | x ∈ W S s ∨ (s ∈ S ∧ s ^^^ x ∈ W S s)}

theorem zero_mem (s : ℕ) : 0 ∈ W S s := by
  induction s with
  | zero => rfl
  | succ s ih => exact Or.inl ih

theorem xor_mem {s x y : ℕ} (hx : x ∈ W S s) (hy : y ∈ W S s) : x ^^^ y ∈ W S s := by
  induction s generalizing x y with
  | zero =>
    obtain rfl : x = 0 := hx
    obtain rfl : y = 0 := hy
    rfl
  | succ s ih =>
    rcases hx with hx | ⟨hs, hx⟩ <;> rcases hy with hy | ⟨hs', hy⟩
    · exact Or.inl (ih hx hy)
    · refine Or.inr ⟨hs', ?_⟩
      have := ih hx hy
      rwa [Nat.xor_left_comm] at this
    · refine Or.inr ⟨hs, ?_⟩
      have := ih hx hy
      rwa [Nat.xor_assoc] at this
    · refine Or.inl ?_
      have := ih hx hy
      rwa [show s ^^^ x ^^^ (s ^^^ y) = x ^^^ y by
        rw [Nat.xor_comm s x, Nat.xor_assoc, Nat.xor_xor_cancel_left]] at this

theorem mono {s t : ℕ} (hst : s ≤ t) : W S s ⊆ W S t := by
  induction t, hst using Nat.le_induction with
  | base => exact subset_rfl
  | succ t _ ih => exact fun x hx => Or.inl (ih hx)

theorem mem_of_lt {s t : ℕ} (hs : s ∈ S) (hst : s < t) : s ∈ W S t :=
  mono hst (Or.inr ⟨hs, by rw [Nat.xor_self]; exact zero_mem s⟩)

open Classical in
/-- The number of elements of `W S s`. -/
noncomputable def L (S : Set ℕ) : ℕ → ℕ
  | 0 => 1
  | s + 1 => if s ∈ S ∧ s ∉ W S s then L S s + L S s else L S s

theorem L_pos (s : ℕ) : 0 < L S s := by
  induction s with
  | zero => exact Nat.one_pos
  | succ s ih => unfold L; split_ifs <;> omega

/-- If no term before `a m` lies in the coset `a m XOR W S s`, then the next `L S s` terms, starting
with `a m`, are exactly that coset. -/
theorem IsGreedy.block (h : IsGreedy S a) (s : ℕ) :
    ∀ m, (∀ i < m, a m ^^^ a i ∉ W S s) →
      ∀ x, a m ^^^ x ∈ W S s ↔ ∃ j < L S s, a (m + j) = x := by
  induction s with
  | zero =>
    intro m _ x
    constructor
    · intro hx
      exact ⟨0, Nat.one_pos, Nat.xor_eq_zero_iff.mp hx⟩
    · rintro ⟨j, hj, rfl⟩
      obtain rfl : j = 0 := by simpa [L] using hj
      exact Nat.xor_self _
  | succ s ih =>
    intro m hm x
    by_cases hc : s ∈ S ∧ s ∉ W S s
    · obtain ⟨hsS, hsW⟩ := hc
      have hL : L S (s + 1) = L S s + L S s := by simp [L, hsS, hsW]
      have hpos := L_pos (S := S) s
      have first := ih m fun i hi hw => hm i hi (Or.inl hw)
      obtain ⟨e, he⟩ : ∃ e, L S s = e + 1 := ⟨L S s - 1, by omega⟩
      have hu : a m ^^^ a (m + e) ∈ W S s := (first _).2 ⟨e, by omega, rfl⟩
      have hnew : ∀ i ≤ m + e, a i ≠ a (m + e) ^^^ s := by
        intro i hi heq
        rcases lt_or_ge i m with him | him
        · refine hm i him (Or.inr ⟨hsS, ?_⟩)
          rw [heq, xor_cancel_outer]
          exact hu
        · have hw : a m ^^^ a i ∈ W S s := (first _).2 ⟨i - m, by omega, by congr 1; omega⟩
          have := xor_mem hu hw
          rw [heq, xor_cancel_pair] at this
          exact hsW this
      have hstep : a (m + e) ^^^ a (m + e + 1) = s := by
        refine le_antisymm ((h.2 (m + e)).2 ⟨hsS, hnew⟩) (not_lt.1 fun hlt => ?_)
        have hw := xor_mem hu (mem_of_lt (h.2 (m + e)).1.1 hlt)
        rw [xor_cancel_mid] at hw
        obtain ⟨j, hj, hja⟩ := (first _).1 hw
        exact h.fresh (m + e) (m + j) (by omega) hja
      have hnext : a (m + L S s) = a (m + e) ^^^ s := by
        have hs : a (m + e + 1) = a (m + e) ^^^ s := by
          rw [← hstep, Nat.xor_xor_cancel_left]
        rw [he]
        exact hs
      have shift : ∀ y, a (m + L S s) ^^^ y ∈ W S s ↔ s ^^^ (a m ^^^ y) ∈ W S s := by
        intro y
        have e1 : (a m ^^^ a (m + e)) ^^^ (a (m + L S s) ^^^ y) = s ^^^ (a m ^^^ y) := by
          rw [hnext]
          apply Nat.eq_of_testBit_eq
          intro i
          simp only [Nat.testBit_xor]
          cases (a m).testBit i <;> cases (a (m + e)).testBit i <;> cases s.testBit i <;>
            cases y.testBit i <;> rfl
        constructor
        · intro hy
          rw [← e1]
          exact xor_mem hu hy
        · intro hy
          have := xor_mem hu hy
          rwa [← e1, Nat.xor_xor_cancel_left] at this
      have second := ih (m + L S s) (by
        intro i hi hw
        rw [shift] at hw
        rcases lt_or_ge i m with him | him
        · exact hm i him (Or.inr ⟨hsS, hw⟩)
        · have hw' : a m ^^^ a i ∈ W S s := (first _).2 ⟨i - m, by omega, by congr 1; omega⟩
          have := xor_mem hw hw'
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
          exact hsW this)
      rw [hL]
      constructor
      · rintro (hx | ⟨-, hx⟩)
        · obtain ⟨j, hj, hja⟩ := (first x).1 hx
          exact ⟨j, by omega, hja⟩
        · obtain ⟨j, hj, hja⟩ := (second x).1 ((shift x).2 hx)
          exact ⟨L S s + j, by omega, by rw [← hja, Nat.add_assoc]⟩
      · rintro ⟨j, hj, hja⟩
        rcases lt_or_ge j (L S s) with hjl | hjl
        · exact Or.inl ((first x).2 ⟨j, hjl, hja⟩)
        · refine Or.inr ⟨hsS, (shift x).1 ((second x).2 ⟨j - L S s, by omega, ?_⟩)⟩
          rw [← hja]
          congr 1
          omega
    · have hL : L S (s + 1) = L S s := by simp only [L, ite_eq_right hc]
      have hW : ∀ y, y ∈ W S (s + 1) ↔ y ∈ W S s := by
        intro y
        refine ⟨?_, Or.inl⟩
        rintro (hy | ⟨hsS, hy⟩)
        · exact hy
        · have := xor_mem (not_not.1 fun hn => hc ⟨hsS, hn⟩) hy
          rwa [Nat.xor_xor_cancel_left] at this
      rw [hL, hW]
      exact ih m (fun i hi hw => hm i hi (Or.inl hw)) x

/-- The first `L S s` terms are exactly the XORs of steps below `s`. -/
theorem IsGreedy.initial (h : IsGreedy S a) (s x : ℕ) :
    x ∈ W S s ↔ ∃ j < L S s, a j = x := by
  simpa [h.1] using h.block s 0 (fun i hi => absurd hi (Nat.not_lt_zero i)) x

/-! ### The general criterion -/

/-- `x` is an XOR of elements of `S`. -/
def Reach (S : Set ℕ) (x : ℕ) : Prop := ∃ s, x ∈ W S s

theorem Reach.xor {x y : ℕ} (hx : Reach S x) (hy : Reach S y) : Reach S (x ^^^ y) := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  exact ⟨max s t, xor_mem (mono (le_max_left s t) hs) (mono (le_max_right s t) ht)⟩

theorem Reach.of_mem {x : ℕ} (hx : x ∈ S) : Reach S x := ⟨x + 1, mem_of_lt hx (Nat.lt_succ_self x)⟩

/-- A greedy walk is a permutation of `ℕ` exactly when its steps span `ℕ` under XOR. -/
theorem IsGreedy.bijective_iff (h : IsGreedy S a) :
    Function.Bijective a ↔ ∀ x, Reach S x := by
  constructor
  · intro hb x
    obtain ⟨n, rfl⟩ := hb.2 x
    induction n with
    | zero => rw [h.1]; exact ⟨0, rfl⟩
    | succ n ih =>
      have := ih.xor (Reach.of_mem (h.2 n).1.1)
      rwa [Nat.xor_xor_cancel_left] at this
  · intro hr
    refine ⟨h.injective, fun x => ?_⟩
    obtain ⟨s, hs⟩ := hr x
    obtain ⟨j, -, hj⟩ := (h.initial s x).1 hs
    exact ⟨j, hj⟩

/-! ### Existence and uniqueness -/

/-- The current term together with the finite set of used numbers. -/
noncomputable def walk (S : Set ℕ) : ℕ → ℕ × Finset ℕ
  | 0 => (0, {0})
  | n + 1 =>
    let v := (walk S n).1 ^^^ sInf {s | s ∈ S ∧ (walk S n).1 ^^^ s ∉ (walk S n).2}
    (v, insert v (walk S n).2)

theorem mem_walk (n x : ℕ) : x ∈ (walk S n).2 ↔ ∃ i ≤ n, (walk S i).1 = x := by
  induction n with
  | zero => simp [walk, eq_comm]
  | succ n ih =>
    have : (walk S (n + 1)).2 = insert (walk S (n + 1)).1 (walk S n).2 := rfl
    rw [this, Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨i, hi, hx⟩)
      · exact ⟨n + 1, le_rfl, rfl⟩
      · exact ⟨i, by omega, hx⟩
    · rintro ⟨i, hi, hx⟩
      rcases Nat.lt_or_ge i (n + 1) with hlt | hge
      · exact Or.inr ⟨i, by omega, hx⟩
      · obtain rfl : i = n + 1 := by omega
        exact Or.inl hx.symm

theorem exists_greedy (hS : S.Infinite) : ∃ a, IsGreedy S a := by
  refine ⟨fun n => (walk S n).1, rfl, fun n => ?_⟩
  have hset : {s | s ∈ S ∧ ∀ i ≤ n, (walk S i).1 ≠ (walk S n).1 ^^^ s} =
      {s | s ∈ S ∧ (walk S n).1 ^^^ s ∉ (walk S n).2} := by
    ext s
    simp only [Set.mem_ofPred_eq, mem_walk, not_exists, not_and, ne_eq]
  have hne : {s | s ∈ S ∧ (walk S n).1 ^^^ s ∉ (walk S n).2}.Nonempty := by
    obtain ⟨s, hs, hn⟩ := hS.exists_notMem_finset ((walk S n).2.image ((walk S n).1 ^^^ ·))
    refine ⟨s, hs, fun hmem => hn (Finset.mem_image.2 ⟨_, hmem, ?_⟩)⟩
    exact Nat.xor_xor_cancel_left _ _
  have hval : (walk S n).1 ^^^ (walk S (n + 1)).1 =
      sInf {s | s ∈ S ∧ (walk S n).1 ^^^ s ∉ (walk S n).2} := Nat.xor_xor_cancel_left _ _
  show IsLeast {s | s ∈ S ∧ ∀ i ≤ n, (walk S i).1 ≠ (walk S n).1 ^^^ s}
    ((walk S n).1 ^^^ (walk S (n + 1)).1)
  rw [hset, hval]
  exact ⟨Nat.sInf_mem hne, fun s hs => Nat.sInf_le hs⟩

theorem IsGreedy.unique {b : ℕ → ℕ} (ha : IsGreedy S a) (hb : IsGreedy S b) : b = a := by
  have key : ∀ n, ∀ i ≤ n, b i = a i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := by omega
      rw [ha.1, hb.1]
    | succ n ih =>
      intro i hi
      rcases Nat.lt_or_ge i (n + 1) with hlt | hge
      · exact ih i (by omega)
      · obtain rfl : i = n + 1 := by omega
        have hset : {s | s ∈ S ∧ ∀ i ≤ n, b i ≠ b n ^^^ s} =
            {s | s ∈ S ∧ ∀ i ≤ n, a i ≠ a n ^^^ s} := by
          ext s
          simp only [Set.mem_ofPred_eq, ih n le_rfl]
          exact and_congr_right fun _ => forall₂_congr fun i hi => by rw [ih i hi]
        have hbn := hb.2 n
        rw [hset, ih n le_rfl] at hbn
        exact Nat.xor_right_injective (hbn.unique (ha.2 n))
  exact funext fun n => key n n le_rfl

/-- If the steps are infinitely many and span `ℕ`, the greedy walk exists, is unique, and is a
permutation. -/
theorem permutation_of_span (hS : S.Infinite) (hr : ∀ x, Reach S x) :
    ∃ a, IsGreedy S a ∧ (∀ b, IsGreedy S b → b = a) ∧ Function.Bijective a := by
  obtain ⟨a, ha⟩ := exists_greedy hS
  exact ⟨a, ha, fun b hb => ha.unique hb, ha.bijective_iff.2 hr⟩

/-! ### A leading-bit criterion for spanning -/

theorem xor_lt_of_same_lead {k x f : ℕ} (hx : 2 ^ k ≤ x) (hx' : x < 2 ^ (k + 1))
    (hf : 2 ^ k ≤ f) (hf' : f < 2 ^ (k + 1)) : x ^^^ f < 2 ^ k := by
  have lead : ∀ y, 2 ^ k ≤ y → y < 2 ^ (k + 1) → y.testBit k = true := by
    intro y h1 h2
    have : y / 2 ^ k = 1 := by
      rw [Nat.div_eq_iff (by positivity)]
      rw [pow_succ] at h2
      omega
    simp [Nat.testBit_eq_decide_div_mod_eq, this]
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Nat.testBit_xor]
  rcases Nat.eq_or_lt_of_le hi with rfl | hlt
  · rw [lead x hx hx', lead f hf hf']; rfl
  · have hp : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hlt
    rw [Nat.testBit_lt_two_pow (hx'.trans_le hp), Nat.testBit_lt_two_pow (hf'.trans_le hp)]
    rfl

theorem reach_all (h : ∀ k, ∃ f, Reach S f ∧ 2 ^ k ≤ f ∧ f < 2 ^ (k + 1)) (x : ℕ) :
    Reach S x := by
  have key : ∀ k, ∀ x < 2 ^ k, Reach S x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      obtain rfl : x = 0 := by simpa using hx
      exact ⟨0, rfl⟩
    | succ k ih =>
      intro x hx
      rcases Nat.lt_or_ge x (2 ^ k) with hlt | hge
      · exact ih x hlt
      · obtain ⟨f, hf, h1, h2⟩ := h k
        have := (ih _ (xor_lt_of_same_lead hge hx h1 h2)).xor hf
        rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
  exact key x x Nat.lt_two_pow_self

/-! ### A340447: Fibonacci numbers -/

theorem fib_lead (k : ℕ) : ∃ n, 2 ^ k ≤ Nat.fib n ∧ Nat.fib n < 2 ^ (k + 1) := by
  induction k with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨n, h1, h2⟩ := ih
    have hn : n ≠ 0 := by
      rintro rfl
      have : 0 < 2 ^ k := by positivity
      simp at h1
    have hm : Nat.fib n ≤ Nat.fib (n + 1) := Nat.fib_le_fib_succ
    have hu : Nat.fib (n + 1) ≤ 2 * Nat.fib n := by
      obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
      have h3 : Nat.fib (p + 1 + 1) = Nat.fib p + Nat.fib (p + 1) := Nat.fib_add_two
      have h4 : Nat.fib p ≤ Nat.fib (p + 1) := Nat.fib_le_fib_succ
      omega
    have h5 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have p1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have p2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    rcases Nat.lt_or_ge (Nat.fib (n + 1)) (2 ^ (k + 1)) with hlt | hge
    · exact ⟨n + 2, by omega, by omega⟩
    · exact ⟨n + 1, hge, by omega⟩

theorem infinite_of_lead (h : ∀ k, ∃ f ∈ S, 2 ^ k ≤ f) : S.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  obtain ⟨f, hf, hk⟩ := h B
  exact absurd (hB hf) (not_le.2 (Nat.lt_two_pow_self.trans_le hk))

/-- **A340447** exists, is unique, and is a permutation of the nonnegative integers. -/
theorem A340447_permutation :
    ∃ a, IsGreedy (Set.range Nat.fib) a ∧ (∀ b, IsGreedy (Set.range Nat.fib) b → b = a) ∧
      Function.Bijective a := by
  apply permutation_of_span
  · exact infinite_of_lead fun k => let ⟨n, h, _⟩ := fib_lead k; ⟨_, ⟨n, rfl⟩, h⟩
  · exact reach_all fun k => let ⟨n, h⟩ := fib_lead k; ⟨_, Reach.of_mem ⟨n, rfl⟩, h⟩

/-- The first `2 ^ k` terms of A340447 are exactly `0, ..., 2 ^ k - 1`. -/
theorem A340447_blocks (h : IsGreedy (Set.range Nat.fib) a) (k x : ℕ) :
    x < 2 ^ k ↔ ∃ j < 2 ^ k, a j = x := by
  have sub : ∀ s ≤ 2 ^ k, ∀ y ∈ W (Set.range Nat.fib) s, y < 2 ^ k := by
    intro s
    induction s with
    | zero => rintro - y rfl; positivity
    | succ s ih =>
      rintro hs y (hy | ⟨-, hy⟩)
      · exact ih (by omega) y hy
      · have := Nat.xor_lt_two_pow (show s < 2 ^ k by omega) (ih (by omega) _ hy)
        rwa [Nat.xor_xor_cancel_left] at this
  have sup : ∀ k, ∀ y < 2 ^ k, y ∈ W (Set.range Nat.fib) (2 ^ k) := by
    intro k
    induction k with
    | zero =>
      intro y hy
      obtain rfl : y = 0 := by simpa using hy
      exact zero_mem _
    | succ k ih =>
      intro y hy
      have hle : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
      rcases Nat.lt_or_ge y (2 ^ k) with hlt | hge
      · exact mono hle (ih y hlt)
      · obtain ⟨n, h1, h2⟩ := fib_lead k
        have := xor_mem (mono hle (ih _ (xor_lt_of_same_lead hge hy h1 h2)))
          (mem_of_lt (S := Set.range Nat.fib) ⟨n, rfl⟩ h2)
        rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
  have hW : ∀ y, y < 2 ^ k ↔ ∃ j < L (Set.range Nat.fib) (2 ^ k), a j = y := fun y =>
    ⟨fun hy => (h.initial _ y).1 (sup k y hy), fun hy => sub _ le_rfl y ((h.initial _ y).2 hy)⟩
  have hcard : (Finset.range (L (Set.range Nat.fib) (2 ^ k))).image a = Finset.range (2 ^ k) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_range]
    exact (hW y).symm
  have := congrArg Finset.card hcard
  rw [Finset.card_image_of_injective _ h.injective, Finset.card_range, Finset.card_range] at this
  rw [hW x, this]

/-! ### A340406: primes -/

theorem prime_lead (k : ℕ) : ∃ f, Reach {p | p.Prime} f ∧ 2 ^ k ≤ f ∧ f < 2 ^ (k + 1) := by
  have mem : ∀ {p : ℕ}, p.Prime → Reach {p | p.Prime} p := fun hp => Reach.of_mem hp
  rcases k with _ | k
  · exact ⟨2 ^^^ 3, (mem Nat.prime_two).xor (mem Nat.prime_three), by decide, by decide⟩
  · obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (k + 1)) (by positivity)
    have e : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    refine ⟨p, mem hp, h1.le, lt_of_le_of_ne (e ▸ h2) ?_⟩
    rintro rfl
    exact Nat.Prime.not_prime_pow (by omega) hp

/-- **A340406** exists, is unique, and is a permutation of the nonnegative integers. -/
theorem A340406_permutation :
    ∃ a, IsGreedy {p | p.Prime} a ∧ (∀ b, IsGreedy {p | p.Prime} b → b = a) ∧
      Function.Bijective a :=
  permutation_of_span Nat.infinite_setOfPred_prime (reach_all prime_lead)

/-! ### A340446: positive cubes -/

/-- The positive cubes. -/
def cubes : Set ℕ := {c | ∃ m, 0 < m ∧ c = m ^ 3}

theorem cube_lead_large (k : ℕ) : ∃ n, 0 < n ∧ 2 ^ (k + 6) ≤ n ^ 3 ∧ n ^ 3 < 2 ^ (k + 6 + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => exact ⟨4, by norm_num⟩
    | 1, _ => exact ⟨6, by norm_num⟩
    | 2, _ => exact ⟨7, by norm_num⟩
    | k + 3, ih =>
      obtain ⟨n, h0, h1, h2⟩ := ih k (by omega)
      have e : (2 * n) ^ 3 = 8 * n ^ 3 := by ring
      have e1 : 2 ^ (k + 3 + 6) = 8 * 2 ^ (k + 6) := by ring
      have e2 : 2 ^ (k + 3 + 6 + 1) = 8 * 2 ^ (k + 6 + 1) := by ring
      exact ⟨2 * n, by omega, by omega, by omega⟩

/-- No cube has leading bit 1, 2 or 5; XORs of cubes supply `3`, `5` and `61`. -/
theorem cube_lead (k : ℕ) : ∃ f, Reach cubes f ∧ 2 ^ k ≤ f ∧ f < 2 ^ (k + 1) := by
  have c : ∀ m, 0 < m → Reach cubes (m ^ 3) := fun m hm => Reach.of_mem ⟨m, hm, rfl⟩
  match k with
  | 0 => exact ⟨1 ^ 3, c 1 (by norm_num), by norm_num, by norm_num⟩
  | 1 =>
    refine ⟨2 ^ 3 ^^^ 3 ^ 3 ^^^ 4 ^ 3 ^^^ 5 ^ 3 ^^^ 8 ^ 3 ^^^ 13 ^ 3 ^^^ 14 ^ 3, ?_, by decide, by decide⟩
    exact ((((((c 2 (by norm_num)).xor (c 3 (by norm_num))).xor (c 4 (by norm_num))).xor
      (c 5 (by norm_num))).xor (c 8 (by norm_num))).xor (c 13 (by norm_num))).xor
      (c 14 (by norm_num))
  | 2 =>
    refine ⟨3 ^ 3 ^^^ 4 ^ 3 ^^^ 8 ^ 3 ^^^ 13 ^ 3 ^^^ 16 ^ 3 ^^^ 19 ^ 3, ?_, by decide, by decide⟩
    exact (((((c 3 (by norm_num)).xor (c 4 (by norm_num))).xor (c 8 (by norm_num))).xor
      (c 13 (by norm_num))).xor (c 16 (by norm_num))).xor (c 19 (by norm_num))
  | 3 => exact ⟨2 ^ 3, c 2 (by norm_num), by norm_num, by norm_num⟩
  | 4 => exact ⟨3 ^ 3, c 3 (by norm_num), by norm_num, by norm_num⟩
  | 5 => exact ⟨4 ^ 3 ^^^ 5 ^ 3, (c 4 (by norm_num)).xor (c 5 (by norm_num)), by decide, by decide⟩
  | k + 6 =>
    obtain ⟨n, h0, h⟩ := cube_lead_large k
    exact ⟨n ^ 3, c n h0, h⟩

/-- **A340446** exists, is unique, and is a permutation of the nonnegative integers. -/
theorem A340446_permutation :
    ∃ a, IsGreedy cubes a ∧ (∀ b, IsGreedy cubes b → b = a) ∧ Function.Bijective a := by
  refine permutation_of_span (infinite_of_lead fun k => ?_) (reach_all cube_lead)
  obtain ⟨n, h0, h1, -⟩ := cube_lead_large k
  exact ⟨n ^ 3, ⟨n, h0, rfl⟩, (Nat.pow_le_pow_right (by norm_num) (by omega)).trans h1⟩

end XorFibonacciGreedy

#print axioms XorFibonacciGreedy.IsGreedy.bijective_iff
#print axioms XorFibonacciGreedy.A340447_permutation
#print axioms XorFibonacciGreedy.A340447_blocks
#print axioms XorFibonacciGreedy.A340406_permutation
#print axioms XorFibonacciGreedy.A340446_permutation
