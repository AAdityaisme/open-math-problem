-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# The longest cycle of the 2-Fibonacci digraph (OEIS A359997)

Pontus von Brömssen (OEIS A359997, 2023): "Apparently, the number of terms in the n-th row (i.e.,
the length of the longest cycle in the 2-Fibonacci digraph of order n) is A080023(n)."
The digraph is Definition 2.1 of Dalfó and Fiol, arXiv:1909.06766, at `d = 2`.
A080023 is the sequence of Lucas numbers (A000032) without the term 1, with offset 1.
-/

namespace FibDigraphLucasCycle

/-- The letter `b` may follow `a`: any letter if `a = 0`, and only `a + 1 (mod d)` otherwise. -/
def Step {d : ℕ} (a b : ZMod d) : Prop := a ≠ 0 → b = a + 1

/-- Words `x₁…xₙ` in which every letter may follow the one before it. -/
def IsVertex {d n : ℕ} (x : Fin n → ZMod d) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < n), Step (x ⟨i, by omega⟩) (x ⟨i + 1, h⟩)

/-- The arcs `x₁x₂…xₙ → x₂…xₙxₙ₊₁`, where `xₙ₊₁` may follow `xₙ`. -/
def IsArc {d n : ℕ} (x y : Fin n → ZMod d) : Prop :=
  (∀ (i : ℕ) (h : i + 1 < n), y ⟨i, by omega⟩ = x ⟨i + 1, h⟩) ∧
    ∀ h : 0 < n, Step (x ⟨n - 1, by omega⟩) (y ⟨n - 1, by omega⟩)

/-- The `d`-Fibonacci digraph `F(d, n)` of order `n`. -/
def fibDigraph (d n : ℕ) : Digraph {x : Fin n → ZMod d // IsVertex x} where
  Adj x y := IsArc x.1 y.1

/-- `G` has a directed cycle of length `k`: `k ≥ 1` distinct vertices in cyclic order, each adjacent
to the next. A loop is a cycle of length 1. -/
def HasCycle {V : Type*} (G : Digraph V) (k : ℕ) : Prop :=
  0 < k ∧ ∃ c : ZMod k → V, Function.Injective c ∧ ∀ i, G.Adj (c i) (c (i + 1))

/-- Lucas numbers, A000032. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- A080023: the Lucas numbers without the term 1, in increasing order, with offset 1. -/
noncomputable def A080023 (n : ℕ) : ℕ := Nat.nth (fun m => m ≠ 1 ∧ ∃ k, lucas k = m) (n - 1)

/-! ### Counting the cyclically admissible words -/

instance {d : ℕ} (a b : ZMod d) : Decidable (Step a b) := by unfold Step; infer_instance

def Between {m : ℕ} (a : ZMod 2) (x : Fin m → ZMod 2) (b : ZMod 2) : Prop :=
  ∀ i : Fin (m + 1), Step ((Fin.cons a x : Fin (m + 1) → ZMod 2) i)
    ((Fin.snoc x b : Fin (m + 1) → ZMod 2) i)

instance {m : ℕ} (a : ZMod 2) (x : Fin m → ZMod 2) (b : ZMod 2) : Decidable (Between a x b) := by
  unfold Between; infer_instance

lemma between_cons {m : ℕ} (a c b : ZMod 2) (x : Fin m → ZMod 2) :
    Between a (Fin.cons c x : Fin (m + 1) → ZMod 2) b ↔ Step a c ∧ Between c x b := by
  unfold Between
  rw [Fin.forall_fin_succ, ← Fin.cons_snoc_eq_snoc_cons]
  simp

def betweenCount (m : ℕ) (a b : ZMod 2) : ℕ :=
  Fintype.card {x : Fin m → ZMod 2 // Between a x b}

lemma betweenCount_succ (m : ℕ) (a b : ZMod 2) :
    betweenCount (m + 1) a b = ∑ c : ZMod 2, if Step a c then betweenCount m c b else 0 := by
  have e : {x : Fin (m + 1) → ZMod 2 // Between a x b} ≃
      Σ c : ZMod 2, {x : Fin m → ZMod 2 // Step a c ∧ Between c x b} :=
    { toFun := fun x => ⟨x.1 0, Fin.tail x.1, by
        rw [← between_cons, Fin.cons_self_tail]; exact x.2⟩
      invFun := fun y => ⟨Fin.cons y.1 y.2.1, (between_cons _ _ _ _).2 y.2.2⟩
      left_inv := fun x => Subtype.ext (Fin.cons_self_tail _)
      right_inv := fun y => Sigma.subtype_ext rfl (Fin.tail_cons (α := fun _ => ZMod 2) y.1 y.2.1) }
  unfold betweenCount
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : Step a c <;> simp [h]

lemma betweenCount_eq (m : ℕ) :
    betweenCount m 0 0 = Nat.fib (m + 2) ∧ betweenCount m 1 0 = Nat.fib (m + 1) ∧
      betweenCount m 0 1 = Nat.fib (m + 1) ∧ betweenCount m 1 1 = Nat.fib m := by
  induction m with
  | zero => decide
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have e (f : ZMod 2 → ℕ) : ∑ c : ZMod 2, f c = f 0 + f 1 := Fin.sum_univ_two f
    have s0 (c : ZMod 2) : Step 0 c := fun h => absurd rfl h
    have s10 : Step (1 : ZMod 2) 0 := by decide
    have s11 : ¬ Step (1 : ZMod 2) 1 := by decide
    simp only [betweenCount_succ, e, s0, s10, s11, ite_true, ite_false, h1, h2, h3, h4]
    have f1 := Nat.fib_add_two (n := m + 1)
    have f2 := Nat.fib_add_two (n := m)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [add_assoc, Nat.reduceAdd] at * <;> omega

/-- `x` is admissible when read cyclically. -/
def IsCyclic {m : ℕ} (x : Fin (m + 1) → ZMod 2) : Prop := ∀ i, Step (x i) (x (i + 1))

instance {m : ℕ} (x : Fin (m + 1) → ZMod 2) : Decidable (IsCyclic x) := by
  unfold IsCyclic; infer_instance

lemma isCyclic_cons {m : ℕ} (a : ZMod 2) (x : Fin m → ZMod 2) :
    IsCyclic (Fin.cons a x : Fin (m + 1) → ZMod 2) ↔ Between a x a := by
  unfold IsCyclic Between
  refine forall_congr' fun i => ?_
  suffices h : (Fin.cons a x : Fin (m + 1) → ZMod 2) (i + 1) =
      (Fin.snoc x a : Fin (m + 1) → ZMod 2) i by rw [h]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [Fin.coeSucc_eq_succ]

lemma lucas_eq_fib (m : ℕ) : lucas (m + 1) = Nat.fib (m + 2) + Nat.fib m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      have f1 := Nat.fib_add_two (n := m + 2)
      have f2 := Nat.fib_add_two (n := m)
      change lucas (m + 2) + lucas (m + 1) = _
      simp only [add_assoc, Nat.reduceAdd] at *
      omega

lemma card_isCyclic (m : ℕ) :
    Fintype.card {x : Fin (m + 1) → ZMod 2 // IsCyclic x} = lucas (m + 1) := by
  have e : {x : Fin (m + 1) → ZMod 2 // IsCyclic x} ≃
      Σ a : ZMod 2, {x : Fin m → ZMod 2 // Between a x a} :=
    { toFun := fun x => ⟨x.1 0, Fin.tail x.1, by
        rw [← isCyclic_cons, Fin.cons_self_tail]; exact x.2⟩
      invFun := fun y => ⟨Fin.cons y.1 y.2.1, (isCyclic_cons _ _).2 y.2.2⟩
      left_inv := fun x => Subtype.ext (Fin.cons_self_tail _)
      right_inv := fun y => Sigma.subtype_ext rfl (Fin.tail_cons (α := fun _ => ZMod 2) y.1 y.2.1) }
  rw [Fintype.card_congr e, Fintype.card_sigma, lucas_eq_fib]
  have h := betweenCount_eq m
  exact (Fin.sum_univ_two (fun a : ZMod 2 => betweenCount m a a)).trans (congrArg₂ (· + ·) h.1 h.2.2.2)

/-! ### Upper bound -/

lemma isArc_iff {m : ℕ} {x y : Fin (m + 1) → ZMod 2} :
    IsArc x y ↔ (∀ i : Fin m, y i.castSucc = x i.succ) ∧
      Step (x (Fin.last m)) (y (Fin.last m)) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => h1 i.1 (by omega), h2 (by omega)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i h => h1 ⟨i, by omega⟩, fun _ => h2⟩

lemma isVertex_iff {m : ℕ} {x : Fin (m + 1) → ZMod 2} :
    IsVertex x ↔ ∀ i : Fin m, Step (x i.castSucc) (x i.succ) :=
  ⟨fun h i => h i.1 (by omega), fun h i hi => h ⟨i, by omega⟩⟩

lemma isCyclic_iff {m : ℕ} {x : Fin (m + 1) → ZMod 2} :
    IsCyclic x ↔ IsVertex x ∧ Step (x (Fin.last m)) (x 0) := by
  rw [isVertex_iff]
  unfold IsCyclic
  rw [Fin.forall_fin_succ']
  simp [Fin.coeSucc_eq_succ]

lemma step_zero_left (b : ZMod 2) : Step 0 b := fun h => absurd rfl h
lemma step_zero_right : ∀ a : ZMod 2, Step a 0 := by decide
lemma eq_zero_of_step_one : ∀ a : ZMod 2, Step a 1 → a = 0 := by decide
lemma step_of_not_both : ∀ a b : ZMod 2, ¬(a = 1 ∧ b = 1) → Step b a := by decide

def close {m : ℕ} (x : Fin (m + 1) → ZMod 2) : Fin (m + 1) → ZMod 2 :=
  if x 0 = 1 ∧ x (Fin.last m) = 1 then Function.update x (Fin.last m) 0 else x

lemma isCyclic_close {m : ℕ} {x : Fin (m + 2) → ZMod 2} (hx : IsVertex x) :
    IsCyclic (close x) := by
  unfold close
  split_ifs with h
  · rw [isCyclic_iff, isVertex_iff]
    refine ⟨fun i => ?_, ?_⟩
    · rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne]
      by_cases hi : i.succ = Fin.last (m + 1)
      · rw [hi, Function.update_self]; exact step_zero_right _
      · rw [Function.update_of_ne hi]; exact isVertex_iff.1 hx i
    · rw [Function.update_self]; exact step_zero_left _
  · exact isCyclic_iff.2 ⟨hx, step_of_not_both _ _ h⟩

lemma pred_unique {m : ℕ} {p q x y : Fin (m + 2) → ZMod 2} (hp : IsVertex p) (hq : IsVertex q)
    (hpx : IsArc p x) (hqy : IsArc q y) (hx : x 0 = 1)
    (hxy : ∀ i : Fin (m + 1), x i.castSucc = y i.castSucc) : p = q := by
  have h (i : Fin (m + 1)) : p i.succ = q i.succ := by
    rw [← (isArc_iff.1 hpx).1 i, ← (isArc_iff.1 hqy).1 i, hxy]
  have p1 : p (Fin.succ 0) = 1 := by rw [← (isArc_iff.1 hpx).1 0]; exact hx
  have p0 : p 0 = 0 := eq_zero_of_step_one _ (p1 ▸ isVertex_iff.1 hp 0)
  have q0 : q 0 = 0 := eq_zero_of_step_one _ ((h 0 ▸ p1) ▸ isVertex_iff.1 hq 0)
  funext i
  refine Fin.cases ?_ h i
  rw [p0, q0]

lemma cycle_le {m k : ℕ} (h : HasCycle (fibDigraph 2 (m + 2)) k) : k ≤ lucas (m + 2) := by
  obtain ⟨hk, c, hc, hadj⟩ := h
  have : NeZero k := ⟨hk.ne'⟩
  have key : ∀ i j, (c i).1 0 = 1 ∧ (c i).1 (Fin.last _) = 1 →
      (∀ t : Fin (m + 1), (c i).1 t.castSucc = (c j).1 t.castSucc) → i = j := by
    intro i j hi hij
    have a1 : IsArc (c (i - 1)).1 (c i).1 := by
      have h := hadj (i - 1); rw [sub_add_cancel] at h; exact h
    have a2 : IsArc (c (j - 1)).1 (c j).1 := by
      have h := hadj (j - 1); rw [sub_add_cancel] at h; exact h
    have := hc (Subtype.ext (pred_unique (c (i - 1)).2 (c (j - 1)).2 a1 a2 hi.1 hij))
    simpa using this
  have off (x : Fin (m + 2) → ZMod 2) (t : Fin (m + 1)) : close x t.castSucc = x t.castSucc := by
    unfold close
    split_ifs
    · rw [Function.update_of_ne (Fin.castSucc_lt_last t).ne]
    · rfl
  let f : ZMod k → {x : Fin (m + 2) → ZMod 2 // IsCyclic x} :=
    fun i => ⟨close (c i).1, isCyclic_close (c i).2⟩
  have hf : Function.Injective f := by
    intro i j hij
    have e : close (c i).1 = close (c j).1 := congrArg Subtype.val hij
    have e' (t : Fin (m + 1)) : (c i).1 t.castSucc = (c j).1 t.castSucc := by
      rw [← off (c i).1, ← off (c j).1, e]
    by_cases hi : (c i).1 0 = 1 ∧ (c i).1 (Fin.last _) = 1
    · exact key i j hi e'
    by_cases hj : (c j).1 0 = 1 ∧ (c j).1 (Fin.last _) = 1
    · exact (key j i hj fun t => (e' t).symm).symm
    · unfold close at e
      simp only [hi, hj, ite_false] at e
      exact hc (Subtype.ext e)
  have := Fintype.card_le_of_injective f hf
  rwa [ZMod.card, card_isCyclic] at this

/-! ### Lower bound -/

section Merge

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma sameCycle_mul_swap {σ : Perm α} {x y : α} (hxy : ¬ σ.SameCycle x y) :
    (∀ u v, σ.SameCycle u v → (σ * swap x y).SameCycle u v) ∧ (σ * swap x y).SameCycle x y := by
  set τ := σ * swap x y with hτ
  have tx : τ x = σ y := by simp [hτ]
  have ty : τ y = σ x := by simp [hτ]
  have tz (z : α) (h1 : z ≠ x) (h2 : z ≠ y) : τ z = σ z := by
    simp [hτ, swap_apply_of_ne_of_ne h1 h2]
  have step (z : α) : τ.SameCycle z (τ z) := ⟨1, by simp⟩
  have walk : ∀ j : ℕ, τ.SameCycle x ((σ ^ (j + 1)) y) ∨ τ.SameCycle x y := by
    intro j
    induction j with
    | zero => left; simpa [tx] using step x
    | succ j ih =>
      rcases ih with ih | ih
      · by_cases h : (σ ^ (j + 1)) y = y
        · right; rwa [h] at ih
        · left
          have hne : (σ ^ (j + 1)) y ≠ x := fun e =>
            hxy (SameCycle.symm ⟨(j + 1 : ℕ), by rw [zpow_natCast]; exact e⟩)
          rw [pow_succ' σ (j + 1), Perm.mul_apply, ← tz _ hne h]
          exact ih.trans (step _)
      · exact Or.inr ih
  have hxy' : τ.SameCycle x y := by
    rcases walk (orderOf σ - 1) with h | h
    · rwa [Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one] at h
    · exact h
  have one (z : α) : τ.SameCycle z (σ z) := by
    by_cases h1 : z = x
    · subst h1; rw [← ty]; exact hxy'.trans (step y)
    by_cases h2 : z = y
    · subst h2; rw [← tx]; exact hxy'.symm.trans (step x)
    · rw [← tz z h1 h2]; exact step z
  refine ⟨fun u v huv => ?_, hxy'⟩
  obtain ⟨n, -, rfl⟩ := huv.exists_pow_eq'
  clear huv
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (one _)

/-- If `R` is realised by a permutation and swapping values at `S`-related points keeps `R`, then
some permutation inside `R` has a cycle whose support is closed under `S`. -/
lemma exists_merged (R S : α → α → Prop) (hS : ∀ x y a b, S x y → R x a → R y b → R x b ∧ R y a)
    (σ₀ : Perm α) (h₀ : ∀ x, R x (σ₀ x)) (o : α) :
    ∃ σ : Perm α, (∀ x, R x (σ x)) ∧ ∀ x y, σ.SameCycle o x → S x y → σ.SameCycle o y := by
  classical
  let size : Perm α → ℕ := fun σ => (Finset.univ.filter fun z => σ.SameCycle o z).card
  obtain ⟨σ, hσ, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun σ : Perm α => ∀ x, R x (σ x)) size ⟨σ₀, by simpa using h₀⟩
  have hσ' : ∀ x, R x (σ x) := by simpa using hσ
  refine ⟨σ, hσ', fun x y hx hxy => ?_⟩
  by_contra hy
  have hn : ¬ σ.SameCycle x y := fun h => hy (hx.trans h)
  obtain ⟨h1, h2⟩ := sameCycle_mul_swap hn
  have hgood : ∀ z, R z ((σ * swap x y) z) := by
    intro z
    have hs := hS x y _ _ hxy (hσ' x) (hσ' y)
    by_cases e1 : z = x
    · subst e1; simpa using hs.1
    by_cases e2 : z = y
    · subst e2; simpa using hs.2
    · simpa [swap_apply_of_ne_of_ne e1 e2] using hσ' z
  have hle := hmax (σ * swap x y) (by simpa using hgood)
  refine absurd hle (not_le.2 (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ?_)))
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact h1 _ _ hz
  · exact ⟨y, by simpa using (h1 _ _ hx).trans h2, by simpa using hy⟩

end Merge

section Cyc

open scoped Fin.CommRing

variable {m : ℕ}

abbrev Cyc (m : ℕ) := {x : Fin (m + 2) → ZMod 2 // IsCyclic x}

def rot : Equiv.Perm (Cyc m) where
  toFun x := ⟨fun i => x.1 (i + 1), fun i => x.2 (i + 1)⟩
  invFun x := ⟨fun i => x.1 (i - 1), fun i => by have := x.2 (i - 1); simpa using this⟩
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

lemma rot_pow (x : Cyc m) (j : ℕ) (i : Fin (m + 2)) :
    ((rot ^ j) x).1 i = x.1 (i + (j : Fin (m + 2))) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change ((rot ^ j) x).1 (i + 1) = _
    rw [ih, Nat.cast_succ, add_assoc, add_comm 1]

lemma isArc_rot (x : Cyc m) : IsArc x.1 (rot x).1 := by
  rw [isArc_iff]
  refine ⟨fun i => ?_, ?_⟩
  · change x.1 (i.castSucc + 1) = _
    rw [Fin.coeSucc_eq_succ]
  · exact x.2 _

def zeroWord : Cyc m := ⟨fun _ => 0, fun _ => step_zero_left _⟩

def Sib (x y : Cyc m) : Prop := ∀ i : Fin (m + 1), x.1 i.succ = y.1 i.succ

def weight (x : Cyc m) : ℕ := (Finset.univ.filter fun i => x.1 i = 1).card

lemma eq_one_of_ne_zero : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

/-- A set of cyclic words containing `0…0`, closed under rotation and under changing the first
letter, contains every cyclic word. -/
lemma reach (P : Cyc m → Prop) (h0 : P zeroWord) (hrot : ∀ x, P x → P (rot x))
    (hsib : ∀ x y, P x → Sib x y → P y) (x : Cyc m) : P x := by
  induction hw : weight x using Nat.strong_induction_on generalizing x with
  | _ w ih =>
    by_cases hz : ∀ i, x.1 i = 0
    · have : x = zeroWord := Subtype.ext (funext hz)
      rwa [this]
    push Not at hz
    obtain ⟨t, ht⟩ := hz
    have hpow : ∀ (j : ℕ) (y : Cyc m), P y → P ((rot ^ j) y) := by
      intro j y hy
      induction j with
      | zero => simpa using hy
      | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hrot _ ih
    let y : Cyc m := (rot ^ t.val) x
    have hy0 : y.1 0 = 1 := by
      change ((rot ^ t.val) x).1 0 = 1
      rw [rot_pow]; simpa using eq_one_of_ne_zero _ ht
    let z : Cyc m := ⟨Function.update y.1 0 0, by
      intro i
      by_cases h1 : i = 0
      · subst h1; rw [Function.update_self]; exact step_zero_left _
      by_cases h2 : i + 1 = 0
      · rw [h2, Function.update_self]; exact step_zero_right _
      · rw [Function.update_of_ne h1, Function.update_of_ne h2]; exact y.2 i⟩
    have hyw : weight y = weight x := by
      unfold weight
      refine Finset.card_bij (fun i _ => i + ((t.val : ℕ) : Fin (m + 2))) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [← rot_pow]; exact hi
      · intro a _ b _ h; exact add_right_cancel h
      · intro b hb
        refine ⟨b - ((t.val : ℕ) : Fin (m + 2)), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        change ((rot ^ t.val) x).1 _ = 1
        rw [rot_pow]; simpa using hb
    have hzw : weight z < weight y := by
      unfold weight
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨0, ?_, ?_⟩)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_cases h1 : i = 0
        · subst h1; exact hy0
        · change Function.update y.1 0 0 i = 1 at hi
          rwa [Function.update_of_ne h1] at hi
      · simpa using hy0
      · simp [z]
    have hz : P z := ih _ (by omega) z rfl
    have hy : P y := hsib z y hz fun i => by
      change Function.update y.1 0 0 i.succ = _
      rw [Function.update_of_ne (Fin.succ_ne_zero i)]
    have hback := hpow (orderOf (rot : Equiv.Perm (Cyc m)) * t.val - t.val) y hy
    change P ((rot ^ _) ((rot ^ t.val) x)) at hback
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel
      (Nat.le_mul_of_pos_left _ (orderOf_pos _)), pow_mul, pow_orderOf_eq_one, one_pow] at hback
    simpa using hback

lemma hasCycle_lucas : HasCycle (fibDigraph 2 (m + 2)) (lucas (m + 2)) := by
  obtain ⟨σ, harc, hclosed⟩ := exists_merged
    (fun x y : Cyc m => IsArc x.1 y.1) Sib (by
      intro x y a b hxy hxa hyb
      have hxa := isArc_iff.1 hxa
      have hyb := isArc_iff.1 hyb
      have hl : x.1 (Fin.last _) = y.1 (Fin.last _) := by
        have := hxy (Fin.last m); rwa [Fin.succ_last] at this
      exact ⟨isArc_iff.2 ⟨fun i => (hyb.1 i).trans (hxy i).symm, by rw [hl]; exact hyb.2⟩,
        isArc_iff.2 ⟨fun i => (hxa.1 i).trans (hxy i), by rw [← hl]; exact hxa.2⟩⟩)
    rot isArc_rot zeroWord
  have hall : ∀ x : Cyc m, σ.SameCycle zeroWord x := by
    refine reach _ (Equiv.Perm.SameCycle.refl _ _) (fun x hx => ?_) hclosed
    have h1 := isArc_iff.1 (isArc_rot x)
    have h2 := isArc_iff.1 (harc (σ.symm (rot x)))
    have hs : Sib x (σ.symm (rot x)) := fun i => by
      rw [← h1.1 i, ← h2.1 i, Equiv.apply_symm_apply]
    have h3 := hclosed _ _ hx hs
    have h4 := h3.trans (⟨1, by simp⟩ : σ.SameCycle _ (σ (σ.symm (rot x))))
    rwa [Equiv.apply_symm_apply] at h4
  have hon : σ.IsCycleOn (Finset.univ : Finset (Cyc m)) := by
    refine ⟨by simp, fun x _ y _ => (hall x).symm.trans (hall y)⟩
  have hcard : (Finset.univ : Finset (Cyc m)).card = lucas (m + 2) := by
    rw [Finset.card_univ]; exact card_isCyclic (m + 1)
  have hpos : 0 < lucas (m + 2) := by
    rw [← hcard]; exact Finset.card_pos.2 ⟨zeroWord, Finset.mem_univ _⟩
  have : NeZero (lucas (m + 2)) := ⟨hpos.ne'⟩
  have hpow (a b : ℕ) : (σ ^ a) zeroWord = (σ ^ b) zeroWord ↔ a ≡ b [MOD lucas (m + 2)] := by
    rw [← hcard]; exact hon.pow_apply_eq_pow_apply (Finset.mem_univ _)
  refine ⟨hpos, fun i => ⟨((σ ^ i.val) zeroWord).1, (isCyclic_iff.1 ((σ ^ i.val) zeroWord).2).1⟩,
    fun i j hij => ?_, fun i => ?_⟩
  · have h0 : ((σ ^ i.val) zeroWord).1 = ((σ ^ j.val) zeroWord).1 :=
      congrArg (fun v => v.1) hij
    have h1 : (σ ^ i.val) zeroWord = (σ ^ j.val) zeroWord := Subtype.ext h0
    have h2 := (hpow _ _).1 h1
    exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt h2 (ZMod.val_lt i) (ZMod.val_lt j))
  · change IsArc ((σ ^ i.val) zeroWord).1 ((σ ^ (i + 1).val) zeroWord).1
    have h : (σ ^ (i + 1).val) zeroWord = σ ((σ ^ i.val) zeroWord) := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', hpow]
      refine (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_
      push_cast
      simp
    rw [h]
    exact harc _

end Cyc

/-! ### Order 1 and the main theorem -/

lemma order_one : IsGreatest {k | HasCycle (fibDigraph 2 1) k} 2 := by
  constructor
  · refine ⟨by norm_num, fun i => ⟨fun _ => i, fun i h => absurd h (by omega)⟩, ?_, ?_⟩
    · intro i j h
      exact congrFun (congrArg Subtype.val h) 0
    · intro i
      refine ⟨fun j h => absurd h (by omega), fun _ => ?_⟩
      exact fun _ => rfl
  · rintro k ⟨hk, c, hc, -⟩
    have : NeZero k := ⟨hk.ne'⟩
    have := Fintype.card_le_of_injective (fun i => (c i).1)
      (Subtype.val_injective.comp hc)
    simpa [ZMod.card] using this

lemma lucas_pos : ∀ n, 0 < lucas n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => Nat.add_pos_left (lucas_pos (n + 1)) _

/-- The explicit form of A080023: `2, 3, 4, 7, 11, 18, …`. -/
def lucasSkip : ℕ → ℕ
  | 0 => 2
  | n + 1 => lucas (n + 2)

lemma lucasSkip_strictMono : StrictMono lucasSkip := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  match n with
  | 0 => decide
  | n + 1 =>
    change lucas (n + 2) < lucas (n + 2) + lucas (n + 1)
    exact Nat.lt_add_of_pos_right (lucas_pos _)

lemma range_lucasSkip : Set.range lucasSkip = {m | m ≠ 1 ∧ ∃ k, lucas k = m} := by
  ext m
  constructor
  · rintro ⟨n, rfl⟩
    have h2 : 2 ≤ lucasSkip n := by simpa [lucasSkip] using lucasSkip_strictMono.monotone n.zero_le
    refine ⟨by omega, ?_⟩
    match n with
    | 0 => exact ⟨0, rfl⟩
    | n + 1 => exact ⟨n + 2, rfl⟩
  · rintro ⟨h, k, rfl⟩
    match k with
    | 0 => exact ⟨0, rfl⟩
    | 1 => exact absurd rfl h
    | k + 2 => exact ⟨k + 1, rfl⟩

lemma nth_eq_lucasSkip (n : ℕ) : Nat.nth (fun m => m ≠ 1 ∧ ∃ k, lucas k = m) n = lucasSkip n := by
  have hinf : {m | m ≠ 1 ∧ ∃ k, lucas k = m}.Infinite := by
    have h := Set.infinite_range_of_injective lucasSkip_strictMono.injective
    rw [range_lucasSkip] at h; exact h
  have h : Nat.nth (fun m => m ≠ 1 ∧ ∃ k, lucas k = m) = lucasSkip :=
    (StrictMono.range_inj_of_wellFoundedLT (Nat.nth_strictMono hinf) lucasSkip_strictMono).1
      ((Nat.range_nth_of_infinite hinf).trans range_lucasSkip.symm)
  rw [h]

/-- For order `n ≥ 2` the longest directed cycle has length the `n`-th Lucas number. -/
theorem longest_cycle_lucas (n : ℕ) (hn : 2 ≤ n) :
    IsGreatest {k | HasCycle (fibDigraph 2 n) k} (lucas n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨hasCycle_lucas, fun k hk => cycle_le hk⟩

/-- Von Brömssen's conjecture (A359997): for every order `n ≥ 1`, the longest directed cycle of the
2-Fibonacci digraph of order `n` has length A080023(n). -/
theorem longest_cycle_eq_A080023 (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest {k | HasCycle (fibDigraph 2 n) k} (A080023 n) := by
  unfold A080023
  rw [nth_eq_lucasSkip]
  match n, hn with
  | 1, _ => exact order_one
  | n + 2, _ => exact longest_cycle_lucas (n + 2) (by omega)

end FibDigraphLucasCycle

#print axioms FibDigraphLucasCycle.longest_cycle_eq_A080023
#print axioms FibDigraphLucasCycle.longest_cycle_lucas
