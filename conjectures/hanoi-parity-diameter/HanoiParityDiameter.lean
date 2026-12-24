-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
The diameter of the parity-constrained four-peg Hanoi graph.

Source: E.-M. Mehiri, "The Parity-Constrained Four-Peg Tower of Hanoi Problem and Its State Graph",
arXiv:2510.22361v2, last conjecture (label conj:diameter_equals_a_n):
  "For every integer n ≥ 1, the diameter of the state graph H̃_4^n is equal to the optimal number of
   moves for the full-tower transfer objective: diam(H̃_4^n) = A_n = a_n."

Proved here for every n, with no hypothesis:
  `dist_le_a`        any two states are at distance at most a_n;
  `diam_le_a`        diam(H̃_4^n) ≤ a_n;
  `conjecture_iff`   the conjecture is equivalent to "A_n = a_n for every n ≥ 1", which is the
                     objective-(a) part of the paper's main optimality conjecture.
`conjecture_of_optimality` is the conjecture itself with that equality as an explicit hypothesis.

Disc d of the paper (1 ≤ d ≤ n) is the index i = d - 1 of `Fin n`.
-/
import Mathlib

namespace HanoiParityDiameter

/-! ### Definitions from the paper -/

/-- The four pegs, coded N₁ = 0, E = 1, O = 2, N₂ = 3 in the paper. -/
inductive Peg
  | N1 | E | O | N2
  deriving DecidableEq

/-- V(H̃_4^n): words s with (d even ⇒ s_d ≠ O) and (d odd ⇒ s_d ≠ E). -/
def State (n : ℕ) : Type :=
  {s : Fin n → Peg // ∀ i : Fin n,
    (Even (i.val + 1) → s i ≠ Peg.O) ∧ (Odd (i.val + 1) → s i ≠ Peg.E)}

/-- E(H̃_4^n): the states differ in exactly one disc d, and no smaller disc k < d is on either of the
two pegs between which d moves. -/
def Adj {n : ℕ} (s t : State n) : Prop :=
  ∃ d : Fin n, s.1 d ≠ t.1 d ∧ (∀ k, k ≠ d → s.1 k = t.1 k) ∧
    ∀ k, k < d → s.1 k ≠ s.1 d ∧ s.1 k ≠ t.1 d

/-- The state graph H̃_4^n. -/
def graph (n : ℕ) : SimpleGraph (State n) where
  Adj := Adj
  symm := ⟨by
    rintro s t ⟨d, h1, h2, h3⟩
    refine ⟨d, h1.symm, fun k hk => (h2 k hk).symm, fun k hk => ?_⟩
    rw [← h2 k hk.ne]
    exact ⟨(h3 k hk).2, (h3 k hk).1⟩⟩
  loopless := ⟨by rintro s ⟨d, h, -⟩; exact h rfl⟩

/-- The perfect state with all discs on N₁. -/
def tower1 (n : ℕ) : State n := ⟨fun _ => .N1, fun _ => by simp⟩
/-- The perfect state with all discs on N₂. -/
def tower2 (n : ℕ) : State n := ⟨fun _ => .N2, fun _ => by simp⟩

/-- A_n: the optimal number of moves for the full-tower transfer N₁ → N₂. -/
noncomputable def A (n : ℕ) : ℕ := (graph n).dist (tower1 n) (tower2 n)

/-- h_3^k = 2^k - 1. -/
def h3 (k : ℕ) : ℕ := 2 ^ k - 1

mutual
/-- b_n of the paper's recurrence system. -/
def b : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => if Even (n + 2) then c (n + 1) + h3 ((n + 2 - 1) / 2) + 1
             else d (n + 1) + h3 ((n + 2 - 1) / 2) + 1
/-- c_n of the paper's recurrence system. -/
def c : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => if Even (n + 2) then b (n + 1) + h3 ((n + 2 - 1) / 2) + 1
             else b n + 2 * h3 ((n + 2 - 1) / 2) + h3 ((n + 2 - 2) / 2) + 2
/-- d_n of the paper's recurrence system. -/
def d : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => if Even (n + 2) then b n + 3 * h3 ((n + 2 - 2) / 2) + 2
             else b (n + 1) + h3 ((n + 2 - 1) / 2) + 1
end

/-- a_n of the paper's recurrence system: a_0 = 0, a_n = 2 b_{n-1} + 1. -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * b n + 1

/-! ### Arithmetic of b_n -/

theorem h3_add_one (k : ℕ) : h3 k + 1 = 2 ^ k := by
  have := Nat.one_le_two_pow (n := k)
  unfold h3; omega

theorem h3_succ (k : ℕ) : h3 (k + 1) = 2 * h3 k + 1 := by
  have h1 := h3_add_one k
  have h2 := h3_add_one (k + 1)
  rw [pow_succ] at h2
  omega

theorem b_rec (k : ℕ) : b (k + 3) = b k + 3 * h3 (k / 2) + 2 * h3 ((k + 1) / 2) + 4 := by
  have hs := h3_succ (k / 2)
  have e2 : (k + 1 + 2 - 1) / 2 = k / 2 + 1 := by omega
  have e3 : (k + 2 - 1) / 2 = (k + 1) / 2 := by omega
  have e4 : (k + 2 - 2) / 2 = k / 2 := by omega
  show b (k + 1 + 2) = _
  rw [b, e2, hs]
  show (if Even (k + 1 + 2) then c (k + 2) + _ + 1 else d (k + 2) + _ + 1) = _
  by_cases hk : Even k
  · have h1 : ¬ Even (k + 1 + 2) := by rw [Nat.even_iff] at *; omega
    have h2 : Even (k + 2) := by rw [Nat.even_iff] at *; omega
    have e5 : (k + 1) / 2 = k / 2 := by rw [Nat.even_iff] at hk; omega
    rw [ite_eq_right h1, d, ite_eq_left h2, e4, e5]
    omega
  · have h1 : Even (k + 1 + 2) := by rw [Nat.even_iff] at *; omega
    have h2 : ¬ Even (k + 2) := by rw [Nat.even_iff] at *; omega
    rw [ite_eq_left h1, c, ite_eq_right h2, e3, e4]
    omega

theorem b_zero : b 0 = 0 := by rw [b]
theorem b_one : b 1 = 1 := by rw [b]
theorem b_two : b 2 = 2 := by
  show b (0 + 2) = 2
  rw [b, ite_eq_left (by decide), c]; rfl

theorem h3_le (k : ℕ) : h3 (k / 2) ≤ h3 ((k + 1) / 2) ∧ h3 ((k + 1) / 2) ≤ 2 * h3 (k / 2) + 1 := by
  rcases Nat.even_or_odd k with hk | hk
  · have e : (k + 1) / 2 = k / 2 := by rw [Nat.even_iff] at hk; omega
    rw [e]; omega
  · have e : (k + 1) / 2 = k / 2 + 1 := by rw [Nat.odd_iff] at hk; omega
    rw [e, h3_succ]; omega

/-- b_{n+1} - b_n ≥ 2^⌊n/2⌋. -/
theorem b_step : ∀ n, b n + h3 (n / 2) + 1 ≤ b (n + 1)
  | 0 => by rw [b_zero, b_one]; decide
  | 1 => by rw [b_one, b_two]; decide
  | 2 => by rw [b_two, b_rec 0, b_zero]; decide
  | n + 3 => by
      have ih := b_step n
      rw [b_rec n, show n + 3 + 1 = (n + 1) + 3 by omega, b_rec (n + 1)]
      have e1 : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
      have e2 : (n + 3) / 2 = (n + 1) / 2 + 1 := by omega
      rw [e1, e2, h3_succ, h3_succ]
      have := h3_le n
      omega

/-- b_{n+2} ≥ 2 b_n + 2. -/
theorem b_double : ∀ n, 2 * b n + 2 ≤ b (n + 2)
  | 0 => by rw [b_zero, b_two]
  | 1 => by rw [b_one, show 1 + 2 = 0 + 3 from rfl, b_rec 0, b_zero]; decide
  | 2 => by rw [b_two, show 2 + 2 = 1 + 3 from rfl, b_rec 1, b_one]; decide
  | n + 3 => by
      have ih := b_double n
      rw [b_rec n, show n + 3 + 2 = (n + 2) + 3 by omega, b_rec (n + 2)]
      have e1 : (n + 2) / 2 = n / 2 + 1 := by omega
      have e2 : (n + 2 + 1) / 2 = (n + 1) / 2 + 1 := by omega
      rw [e1, e2, h3_succ, h3_succ]
      omega

theorem a_mono_step (n : ℕ) : a n ≤ a (n + 1) := by
  cases n with
  | zero => simp [a]
  | succ n => have := b_step n; simp only [a]; omega

/-! ### Reachability on positions L = N₁, R = N₂, H = parity peg of the disc -/

/-- The position of a disc: N₁, N₂, or its own parity peg ("home"). -/
inductive Pos
  | L | R | H
  deriving DecidableEq

open Pos

instance : Fintype Pos := ⟨{L, R, H}, by intro x; cases x <;> simp⟩

/-- Two positions of discs, whose parities agree iff `same`, are different pegs. -/
def Free (same : Bool) (x y : Pos) : Prop := ¬ (x = y ∧ (x ≠ H ∨ same = true))

instance (same : Bool) (x y : Pos) : Decidable (Free same x y) := by unfold Free; infer_instance

/-- Same parity of two indices, as a Boolean. -/
def sm (i j : ℕ) : Bool := (i + j) % 2 == 0

/-- One legal move of a disc with index below `n`. -/
def Step (n : ℕ) (s t : ℕ → Pos) : Prop :=
  ∃ i < n, s i ≠ t i ∧ (∀ j, j ≠ i → s j = t j) ∧
    ∀ j < i, Free (sm i j) (s j) (s i) ∧ Free (sm i j) (s j) (t i)

theorem Step.symm {n : ℕ} {s t : ℕ → Pos} (h : Step n s t) : Step n t s := by
  obtain ⟨i, hi, h1, h2, h3⟩ := h
  refine ⟨i, hi, h1.symm, fun j hj => (h2 j hj).symm, fun j hj => ?_⟩
  rw [← h2 j hj.ne]
  exact ⟨(h3 j hj).2, (h3 j hj).1⟩

/-- `Reach n s t k`: at most `k` legal moves of discs with index below `n` lead from `s` to `t`. -/
inductive Reach (n : ℕ) : (ℕ → Pos) → (ℕ → Pos) → ℕ → Prop
  | refl (s k) : Reach n s s k
  | cons {s t u k} : Step n s t → Reach n t u k → Reach n s u (k + 1)

namespace Reach

theorem mono {n : ℕ} {s t : ℕ → Pos} {k : ℕ} (h : Reach n s t k) :
    ∀ {l}, k ≤ l → Reach n s t l := by
  induction h with
  | refl s k => intro l _; exact refl s l
  | cons hs _ ih =>
      intro l hl
      obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
      exact cons hs (ih (by omega))

theorem trans {n : ℕ} {s t u : ℕ → Pos} {k l : ℕ} (h : Reach n s t k) (h' : Reach n t u l) :
    Reach n s u (k + l) := by
  induction h with
  | refl s k => exact h'.mono (by omega)
  | cons hs _ ih => exact (cons hs (ih h')).mono (by omega)

theorem symm {n : ℕ} {s t : ℕ → Pos} {k : ℕ} (h : Reach n s t k) : Reach n t s k := by
  induction h with
  | refl s k => exact refl s k
  | cons hs _ ih => exact (ih.trans (cons hs.symm (refl _ 0))).mono (by omega)

theorem lift {n m : ℕ} (hnm : n ≤ m) {s t : ℕ → Pos} {k : ℕ} (h : Reach n s t k) :
    Reach m s t k := by
  induction h with
  | refl s k => exact refl s k
  | cons hs _ ih =>
      obtain ⟨i, hi, h⟩ := hs
      exact cons ⟨i, by omega, h⟩ ih

theorem one {n : ℕ} {s t : ℕ → Pos} (i : ℕ) (hi : i < n) (h2 : ∀ j, j ≠ i → s j = t j)
    (h3 : ∀ j < i, Free (sm i j) (s j) (s i) ∧ Free (sm i j) (s j) (t i)) : Reach n s t 1 := by
  by_cases h : s i = t i
  · have : s = t := by
      funext j
      by_cases hj : j = i
      · rw [hj, h]
      · exact h2 j hj
    rw [this]; exact refl _ _
  · exact cons ⟨i, hi, h, h2, h3⟩ (refl _ 0)

end Reach

/-! ### Moving one parity class while the other is at home -/

/-- Discs below `k`: those with the parity of `k` at `x`, the others at `y`; the rest as in `s`. -/
def F (k : ℕ) (x y : Pos) (s : ℕ → Pos) : ℕ → Pos :=
  fun j => if j < k then (if (j + k) % 2 = 0 then x else y) else s j

theorem F_succ (k : ℕ) (x y : Pos) (s : ℕ → Pos) :
    F (k + 1) x y s = F k y x (Function.update s k y) := by
  funext j
  unfold F Function.update
  split_ifs <;> first | rfl | (exfalso; omega) | simp_all

/-- The three-peg transfer. -/
theorem class_move : ∀ k : ℕ,
    (∀ x x' s, Reach k (F k x H s) (F k x' H s) (h3 (k / 2))) ∧
    (∀ y y' s, Reach k (F k H y s) (F k H y' s) (h3 ((k + 1) / 2)))
  | 0 => by
      have e : ∀ x y s, F 0 x y s = s := fun x y s => by funext j; simp [F]
      constructor <;> intros <;> rw [e, e] <;> exact Reach.refl _ _
  | k + 1 => by
      obtain ⟨ih1, ih2⟩ := class_move k
      constructor
      · intro x x' s
        rw [F_succ, F_succ]
        exact (ih2 x x' _).lift (by omega)
      · intro y y' s
        rw [F_succ, F_succ]
        by_cases hy : y = y'
        · subst hy; exact Reach.refl _ _
        obtain ⟨z, hz1, hz2⟩ : ∃ z : Pos, z ≠ y ∧ z ≠ y' := by
          revert y y'; decide
        have h1 := (ih1 y z (Function.update s k y)).lift (Nat.le_succ k)
        have h3 := (ih1 z y' (Function.update s k y')).lift (Nat.le_succ k)
        have h2 : Reach (k + 1) (F k z H (Function.update s k y))
            (F k z H (Function.update s k y')) 1 := by
          refine Reach.one k (by omega) ?_ ?_
          · intro j hj
            simp [F, Function.update, hj]
          · intro j hj
            by_cases hp : (j + k) % 2 = 0
            · simp [F, hj, hp, Free, hz1, hz2]
            · have hs : sm k j = false := by simp [sm]; omega
              simp only [F, hj, hp, Free, hs, lt_irrefl, ite_true, ite_false, Function.update_self]
              constructor <;> rintro ⟨-, h | h⟩ <;> simp at h
        refine ((h1.trans h2).trans h3).mono ?_
        rw [show (k + 1 + 1) / 2 = k / 2 + 1 by omega, h3_succ]
        omega

/-! ### Plans on the three largest discs -/

/-- The small discs of the parity of disc `k` at `x`, the other small discs at `y`, and discs
`k`, `k+1`, `k+2` at `r`, `q`, `t`. -/
structure Node where
  x : Pos
  y : Pos
  r : Pos
  q : Pos
  t : Pos
  deriving DecidableEq

/-- The state described by a node; discs above `k+2` as in `s`. -/
def G (k : ℕ) (u : Node) (s : ℕ → Pos) : ℕ → Pos :=
  fun j => if j < k then (if (j + k) % 2 = 0 then u.x else u.y)
    else if j = k then u.r else if j = k + 1 then u.q else if j = k + 2 then u.t else s j

/-- The cost of one edge between nodes: (transfers of the `x`-class, of the `y`-class, single moves). -/
def edge (u v : Node) : Option (ℕ × ℕ × ℕ) :=
  if v = { u with x := v.x } ∧ u.y = H then some (1, 0, 0)
  else if v = { u with y := v.y } ∧ u.x = H then some (0, 1, 0)
  else if v = { u with r := v.r } ∧ Free true u.x u.r ∧ Free true u.x v.r ∧
      Free false u.y u.r ∧ Free false u.y v.r then some (0, 0, 1)
  else if v = { u with q := v.q } ∧ Free false u.x u.q ∧ Free false u.x v.q ∧
      Free true u.y u.q ∧ Free true u.y v.q ∧ Free false u.r u.q ∧ Free false u.r v.q then
    some (0, 0, 1)
  else if v = { u with t := v.t } ∧ Free true u.x u.t ∧ Free true u.x v.t ∧
      Free false u.y u.t ∧ Free false u.y v.t ∧ Free true u.r u.t ∧ Free true u.r v.t ∧
      Free false u.q u.t ∧ Free false u.q v.t then some (0, 0, 1)
  else none

/-- The total cost of a chain of nodes ending at `w`. -/
def chain (w : Node) : Node → List Node → Option (ℕ × ℕ × ℕ)
  | u, [] => if u = w then some (0, 0, 0) else none
  | u, v :: l =>
    match edge u v, chain w v l with
    | some (p, q, r), some (p', q', r') => some (p + p', q + q', r + r')
    | _, _ => none

/-- The number of moves a cost stands for. -/
def val (k : ℕ) (c : ℕ × ℕ × ℕ) : ℕ := c.1 * h3 (k / 2) + c.2.1 * h3 ((k + 1) / 2) + c.2.2

theorem sm_low {k j : ℕ} (i : ℕ) (hj : j < k) :
    ((j + k) % 2 = 0 → sm (k + 2 * i) j = true ∧ sm (k + 2 * i + 1) j = false) ∧
    (¬ (j + k) % 2 = 0 → sm (k + 2 * i) j = false ∧ sm (k + 2 * i + 1) j = true) := by
  simp only [sm, beq_iff_eq, beq_eq_false_iff_ne]
  omega

theorem edge_sound {u v : Node} {c : ℕ × ℕ × ℕ} (h : edge u v = some c) (k : ℕ) (s : ℕ → Pos) :
    Reach (k + 3) (G k u s) (G k v s) (val k c) := by
  obtain ⟨x, y, r, q, t⟩ := u
  obtain ⟨x', y', r', q', t'⟩ := v
  have eF : ∀ x y r q t, G k ⟨x, y, r, q, t⟩ s = F k x y (G k ⟨x, y, r, q, t⟩ s) := by
    intros; funext j; unfold F G; split_ifs <;> rfl
  have eG : ∀ x y x' y' r q t,
      F k x' y' (G k ⟨x, y, r, q, t⟩ s) = G k ⟨x', y', r, q, t⟩ s := by
    intros; funext j; unfold F G; split_ifs <;> rfl
  have s0 := fun j (hj : j < k) => sm_low 0 hj
  have s1 := fun j (hj : j < k) => sm_low 1 hj
  have k1 : sm (k + 1) k = false := by simp [sm]; omega
  have k2 : sm (k + 2) k = true := by simp [sm]; omega
  have k3 : sm (k + 2) (k + 1) = false := by simp [sm]; omega
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at s0 s1
  unfold edge at h
  simp only [Node.mk.injEq, true_and, and_true] at h
  split_ifs at h with h1 h2 h3 h4 h5 <;> simp only [Option.some.injEq] at h <;> subst h
  · obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h1
    have := (class_move k).1 x x' (G k ⟨x, H, r', q', t'⟩ s)
    rw [eG, eG] at this
    simpa [val] using this.lift (by omega : k ≤ k + 3)
  · obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h2
    have := (class_move k).2 y y' (G k ⟨H, y, r', q', t'⟩ s)
    rw [eG, eG] at this
    simpa [val] using this.lift (by omega : k ≤ k + 3)
  · obtain ⟨⟨rfl, rfl, rfl, rfl⟩, f1, f2, f3, f4⟩ := h3
    simp only [val, zero_mul, zero_add]
    refine Reach.one k (by omega) ?_ ?_
    · intro j hj; simp [G, hj]
    · intro j hj
      by_cases hp : (j + k) % 2 = 0
      · simpa [G, hj, hp, ((s0 j hj).1 hp).1] using ⟨f1, f2⟩
      · simpa [G, hj, hp, ((s0 j hj).2 hp).1] using ⟨f3, f4⟩
  · obtain ⟨⟨rfl, rfl, rfl, rfl⟩, f1, f2, f3, f4, f5, f6⟩ := h4
    simp only [val, zero_mul, zero_add]
    refine Reach.one (k + 1) (by omega) ?_ ?_
    · intro j hj; simp [G, hj]
    · intro j hj
      rcases (by omega : j < k ∨ j = k) with hj | rfl
      · by_cases hp : (j + k) % 2 = 0
        · simpa [G, hj, hp, ((s0 j hj).1 hp).2] using ⟨f1, f2⟩
        · simpa [G, hj, hp, ((s0 j hj).2 hp).2] using ⟨f3, f4⟩
      · simpa [G, k1] using ⟨f5, f6⟩
  · obtain ⟨⟨rfl, rfl, rfl, rfl⟩, f1, f2, f3, f4, f5, f6, f7, f8⟩ := h5
    simp only [val, zero_mul, zero_add]
    refine Reach.one (k + 2) (by omega) ?_ ?_
    · intro j hj; simp [G, hj]
    · intro j hj
      rcases (by omega : j < k ∨ j = k ∨ j = k + 1) with hj | rfl | rfl
      · by_cases hp : (j + k) % 2 = 0
        · simpa [G, hj, hp, ((s1 j hj).1 hp).1] using ⟨f1, f2⟩
        · simpa [G, hj, hp, ((s1 j hj).2 hp).1] using ⟨f3, f4⟩
      · simpa [G, k2] using ⟨f5, f6⟩
      · simpa [G, k3] using ⟨f7, f8⟩

theorem chain_sound (w : Node) (k : ℕ) (s : ℕ → Pos) : ∀ (l : List Node) (u : Node)
    (c : ℕ × ℕ × ℕ), chain w u l = some c → Reach (k + 3) (G k u s) (G k w s) (val k c)
  | [], u, c, h => by
      unfold chain at h
      split_ifs at h with hu
      subst hu; exact Reach.refl _ _
  | v :: l, u, c, h => by
      unfold chain at h
      split at h
      · rename_i p q r p' q' r' h1 h2
        simp only [Option.some.injEq] at h
        subst h
        refine ((edge_sound h1 k s).trans (chain_sound w k s l v _ h2)).mono (le_of_eq ?_)
        simp only [val]; ring
      · simp at h

/-- `c ≤ cap` as move counts, whenever A ≤ B ≤ 2A+1 for A = h3 (k/2), B = h3 ((k+1)/2). -/
def fits (c cap : ℕ × ℕ × ℕ) : Bool :=
  (c.2.1 ≤ cap.2.1 && c.1 + c.2.1 ≤ cap.1 + cap.2.1 && c.2.2 ≤ cap.2.2) ||
  (cap.2.1 ≤ c.2.1 && c.1 + 2 * (c.2.1 - cap.2.1) ≤ cap.1 &&
    c.2.2 + (c.2.1 - cap.2.1) ≤ cap.2.2)

theorem fits_sound {c cap : ℕ × ℕ × ℕ} (h : fits c cap = true) (k : ℕ) :
    val k c ≤ val k cap := by
  obtain ⟨x, y, z⟩ := c
  obtain ⟨x', y', z'⟩ := cap
  obtain ⟨hA, hB⟩ := h3_le k
  simp only [val]
  generalize h3 (k / 2) = P at *
  generalize h3 ((k + 1) / 2) = Q at *
  simp only [fits, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
    have h4 : x ≤ x' + e := by omega
    nlinarith [Nat.mul_le_mul_right P h4, Nat.mul_le_mul_left e hA]
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
    have h4 : x + 2 * e ≤ x' := by omega
    have h5 : z + e ≤ z' := by omega
    nlinarith [Nat.mul_le_mul_right P h4, Nat.mul_le_mul_left e hB]

/-- A checked chain within a cap. -/
def good (w u : Node) (l : List Node) (cap : ℕ × ℕ × ℕ) : Bool :=
  match chain w u l with
  | some c => fits c cap
  | none => false

theorem good_sound {w u : Node} {l : List Node} {cap : ℕ × ℕ × ℕ} (h : good w u l cap = true)
    (k : ℕ) (s : ℕ → Pos) : Reach (k + 3) (G k u s) (G k w s) (val k cap) := by
  unfold good at h
  split at h
  · rename_i c hc
    exact (chain_sound w k s l u c hc).mono (fits_sound h k)
  · simp at h

/-! ### Any state to a parity-sorted state in b_n moves -/

/-- Which induction hypothesis starts a plan: on the discs below `k`, `k+1` or `k+2`. -/
inductive Entry
  | e0 | e1 | e2
  deriving DecidableEq

/-- The plan for discs `k`, `k+1`, `k+2` at `r`, `q`, `t` and target `y`. -/
def plan : Pos → Pos → Pos → Pos → Entry × Node × List Node
  | .L, .L, .L, .L => (.e2, ⟨.H, .H, .H, .H, .L⟩, [⟨.R, .H, .H, .H, .L⟩, ⟨.R, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .L, .L, .L, .R => (.e2, ⟨.H, .H, .H, .H, .L⟩, [⟨.H, .H, .H, .H, .R⟩, ⟨.L, .H, .H, .H, .R⟩, ⟨.L, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .L, .L, .L, .H => (.e0, ⟨.H, .H, .L, .L, .L⟩, [⟨.H, .H, .R, .L, .L⟩, ⟨.H, .R, .R, .L, .L⟩, ⟨.H, .R, .R, .H, .L⟩, ⟨.H, .H, .R, .H, .L⟩, ⟨.R, .H, .R, .H, .L⟩, ⟨.R, .H, .R, .H, .H⟩, ⟨.L, .H, .R, .H, .H⟩, ⟨.L, .H, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩])
  | .L, .L, .R, .L => (.e2, ⟨.H, .H, .H, .H, .R⟩, [⟨.H, .H, .H, .H, .L⟩, ⟨.R, .H, .H, .H, .L⟩, ⟨.R, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .L, .L, .R, .R => (.e2, ⟨.H, .H, .H, .H, .R⟩, [⟨.L, .H, .H, .H, .R⟩, ⟨.L, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .L, .L, .R, .H => (.e0, ⟨.H, .H, .L, .L, .R⟩, [⟨.L, .H, .L, .L, .R⟩, ⟨.L, .H, .L, .L, .H⟩, ⟨.R, .H, .L, .L, .H⟩, ⟨.R, .H, .H, .L, .H⟩, ⟨.H, .H, .H, .L, .H⟩, ⟨.H, .R, .H, .L, .H⟩, ⟨.H, .R, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩])
  | .L, .L, .H, .L => (.e0, ⟨.H, .H, .L, .L, .H⟩, [⟨.H, .H, .R, .L, .H⟩, ⟨.H, .R, .R, .L, .H⟩, ⟨.H, .R, .R, .H, .H⟩, ⟨.H, .H, .R, .H, .H⟩, ⟨.R, .H, .R, .H, .H⟩, ⟨.R, .H, .R, .H, .L⟩, ⟨.H, .H, .R, .H, .L⟩, ⟨.H, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .L, .L, .H, .R => (.e0, ⟨.H, .H, .L, .L, .H⟩, [⟨.L, .H, .L, .L, .H⟩, ⟨.L, .H, .L, .L, .R⟩, ⟨.H, .H, .L, .L, .R⟩, ⟨.H, .H, .R, .L, .R⟩, ⟨.H, .R, .R, .L, .R⟩, ⟨.H, .R, .R, .H, .R⟩, ⟨.H, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .L, .L, .H, .H => (.e2, ⟨.H, .H, .H, .H, .H⟩, [])
  | .L, .R, .L, .L => (.e2, ⟨.H, .H, .H, .H, .L⟩, [⟨.R, .H, .H, .H, .L⟩, ⟨.R, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .L, .R, .L, .R => (.e2, ⟨.H, .H, .H, .H, .L⟩, [⟨.H, .H, .H, .H, .R⟩, ⟨.L, .H, .H, .H, .R⟩, ⟨.L, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .L, .R, .L, .H => (.e0, ⟨.H, .L, .L, .R, .L⟩, [⟨.H, .L, .L, .H, .L⟩, ⟨.H, .H, .L, .H, .L⟩, ⟨.H, .H, .R, .H, .L⟩, ⟨.R, .H, .R, .H, .L⟩, ⟨.R, .H, .R, .H, .H⟩, ⟨.L, .H, .R, .H, .H⟩, ⟨.L, .H, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩])
  | .L, .R, .R, .L => (.e2, ⟨.H, .H, .H, .H, .R⟩, [⟨.H, .H, .H, .H, .L⟩, ⟨.R, .H, .H, .H, .L⟩, ⟨.R, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .L, .R, .R, .R => (.e2, ⟨.H, .H, .H, .H, .R⟩, [⟨.L, .H, .H, .H, .R⟩, ⟨.L, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .L, .R, .R, .H => (.e0, ⟨.H, .L, .L, .R, .R⟩, [⟨.H, .L, .L, .H, .R⟩, ⟨.H, .H, .L, .H, .R⟩, ⟨.L, .H, .L, .H, .R⟩, ⟨.L, .H, .L, .H, .H⟩, ⟨.R, .H, .L, .H, .H⟩, ⟨.R, .H, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩])
  | .L, .R, .H, .L => (.e0, ⟨.H, .L, .L, .R, .H⟩, [⟨.H, .L, .L, .H, .H⟩, ⟨.H, .H, .L, .H, .H⟩, ⟨.H, .H, .R, .H, .H⟩, ⟨.R, .H, .R, .H, .H⟩, ⟨.R, .H, .R, .H, .L⟩, ⟨.H, .H, .R, .H, .L⟩, ⟨.H, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .L, .R, .H, .R => (.e0, ⟨.H, .L, .L, .R, .H⟩, [⟨.H, .L, .L, .H, .H⟩, ⟨.H, .H, .L, .H, .H⟩, ⟨.L, .H, .L, .H, .H⟩, ⟨.L, .H, .L, .H, .R⟩, ⟨.H, .H, .L, .H, .R⟩, ⟨.H, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .L, .R, .H, .H => (.e2, ⟨.H, .H, .H, .H, .H⟩, [])
  | .L, .H, .L, .L => (.e2, ⟨.H, .H, .H, .H, .L⟩, [⟨.R, .H, .H, .H, .L⟩, ⟨.R, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .L, .H, .L, .R => (.e2, ⟨.H, .H, .H, .H, .L⟩, [⟨.H, .H, .H, .H, .R⟩, ⟨.L, .H, .H, .H, .R⟩, ⟨.L, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .L, .H, .L, .H => (.e1, ⟨.R, .H, .R, .H, .L⟩, [⟨.R, .H, .R, .H, .H⟩, ⟨.L, .H, .R, .H, .H⟩, ⟨.L, .H, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩])
  | .L, .H, .R, .L => (.e2, ⟨.H, .H, .H, .H, .R⟩, [⟨.H, .H, .H, .H, .L⟩, ⟨.R, .H, .H, .H, .L⟩, ⟨.R, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .L, .H, .R, .R => (.e2, ⟨.H, .H, .H, .H, .R⟩, [⟨.L, .H, .H, .H, .R⟩, ⟨.L, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .L, .H, .R, .H => (.e1, ⟨.L, .H, .L, .H, .R⟩, [⟨.L, .H, .L, .H, .H⟩, ⟨.R, .H, .L, .H, .H⟩, ⟨.R, .H, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩])
  | .L, .H, .H, .L => (.e1, ⟨.R, .H, .R, .H, .H⟩, [⟨.R, .H, .R, .H, .L⟩, ⟨.H, .H, .R, .H, .L⟩, ⟨.H, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .L, .H, .H, .R => (.e1, ⟨.L, .H, .L, .H, .H⟩, [⟨.L, .H, .L, .H, .R⟩, ⟨.H, .H, .L, .H, .R⟩, ⟨.H, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .L, .H, .H, .H => (.e2, ⟨.H, .H, .H, .H, .H⟩, [])
  | .R, .L, .L, .L => (.e2, ⟨.H, .H, .H, .H, .L⟩, [⟨.R, .H, .H, .H, .L⟩, ⟨.R, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .R, .L, .L, .R => (.e2, ⟨.H, .H, .H, .H, .L⟩, [⟨.H, .H, .H, .H, .R⟩, ⟨.L, .H, .H, .H, .R⟩, ⟨.L, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .R, .L, .L, .H => (.e0, ⟨.H, .R, .R, .L, .L⟩, [⟨.H, .R, .R, .H, .L⟩, ⟨.H, .H, .R, .H, .L⟩, ⟨.R, .H, .R, .H, .L⟩, ⟨.R, .H, .R, .H, .H⟩, ⟨.L, .H, .R, .H, .H⟩, ⟨.L, .H, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩])
  | .R, .L, .R, .L => (.e2, ⟨.H, .H, .H, .H, .R⟩, [⟨.H, .H, .H, .H, .L⟩, ⟨.R, .H, .H, .H, .L⟩, ⟨.R, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .R, .L, .R, .R => (.e2, ⟨.H, .H, .H, .H, .R⟩, [⟨.L, .H, .H, .H, .R⟩, ⟨.L, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .R, .L, .R, .H => (.e0, ⟨.H, .R, .R, .L, .R⟩, [⟨.H, .R, .R, .H, .R⟩, ⟨.H, .H, .R, .H, .R⟩, ⟨.H, .H, .L, .H, .R⟩, ⟨.L, .H, .L, .H, .R⟩, ⟨.L, .H, .L, .H, .H⟩, ⟨.R, .H, .L, .H, .H⟩, ⟨.R, .H, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩])
  | .R, .L, .H, .L => (.e0, ⟨.H, .R, .R, .L, .H⟩, [⟨.H, .R, .R, .H, .H⟩, ⟨.H, .H, .R, .H, .H⟩, ⟨.R, .H, .R, .H, .H⟩, ⟨.R, .H, .R, .H, .L⟩, ⟨.H, .H, .R, .H, .L⟩, ⟨.H, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .R, .L, .H, .R => (.e0, ⟨.H, .R, .R, .L, .H⟩, [⟨.H, .R, .R, .H, .H⟩, ⟨.H, .H, .R, .H, .H⟩, ⟨.H, .H, .L, .H, .H⟩, ⟨.L, .H, .L, .H, .H⟩, ⟨.L, .H, .L, .H, .R⟩, ⟨.H, .H, .L, .H, .R⟩, ⟨.H, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .R, .L, .H, .H => (.e2, ⟨.H, .H, .H, .H, .H⟩, [])
  | .R, .R, .L, .L => (.e2, ⟨.H, .H, .H, .H, .L⟩, [⟨.R, .H, .H, .H, .L⟩, ⟨.R, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .R, .R, .L, .R => (.e2, ⟨.H, .H, .H, .H, .L⟩, [⟨.H, .H, .H, .H, .R⟩, ⟨.L, .H, .H, .H, .R⟩, ⟨.L, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .R, .R, .L, .H => (.e0, ⟨.H, .H, .R, .R, .L⟩, [⟨.R, .H, .R, .R, .L⟩, ⟨.R, .H, .R, .R, .H⟩, ⟨.L, .H, .R, .R, .H⟩, ⟨.L, .H, .H, .R, .H⟩, ⟨.H, .H, .H, .R, .H⟩, ⟨.H, .L, .H, .R, .H⟩, ⟨.H, .L, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩])
  | .R, .R, .R, .L => (.e2, ⟨.H, .H, .H, .H, .R⟩, [⟨.H, .H, .H, .H, .L⟩, ⟨.R, .H, .H, .H, .L⟩, ⟨.R, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .R, .R, .R, .R => (.e2, ⟨.H, .H, .H, .H, .R⟩, [⟨.L, .H, .H, .H, .R⟩, ⟨.L, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .R, .R, .R, .H => (.e0, ⟨.H, .H, .R, .R, .R⟩, [⟨.H, .H, .L, .R, .R⟩, ⟨.H, .L, .L, .R, .R⟩, ⟨.H, .L, .L, .H, .R⟩, ⟨.H, .H, .L, .H, .R⟩, ⟨.L, .H, .L, .H, .R⟩, ⟨.L, .H, .L, .H, .H⟩, ⟨.R, .H, .L, .H, .H⟩, ⟨.R, .H, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩])
  | .R, .R, .H, .L => (.e0, ⟨.H, .H, .R, .R, .H⟩, [⟨.R, .H, .R, .R, .H⟩, ⟨.R, .H, .R, .R, .L⟩, ⟨.H, .H, .R, .R, .L⟩, ⟨.H, .H, .L, .R, .L⟩, ⟨.H, .L, .L, .R, .L⟩, ⟨.H, .L, .L, .H, .L⟩, ⟨.H, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .R, .R, .H, .R => (.e0, ⟨.H, .H, .R, .R, .H⟩, [⟨.H, .H, .L, .R, .H⟩, ⟨.H, .L, .L, .R, .H⟩, ⟨.H, .L, .L, .H, .H⟩, ⟨.H, .H, .L, .H, .H⟩, ⟨.L, .H, .L, .H, .H⟩, ⟨.L, .H, .L, .H, .R⟩, ⟨.H, .H, .L, .H, .R⟩, ⟨.H, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .R, .R, .H, .H => (.e2, ⟨.H, .H, .H, .H, .H⟩, [])
  | .R, .H, .L, .L => (.e2, ⟨.H, .H, .H, .H, .L⟩, [⟨.R, .H, .H, .H, .L⟩, ⟨.R, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .R, .H, .L, .R => (.e2, ⟨.H, .H, .H, .H, .L⟩, [⟨.H, .H, .H, .H, .R⟩, ⟨.L, .H, .H, .H, .R⟩, ⟨.L, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .R, .H, .L, .H => (.e1, ⟨.R, .H, .R, .H, .L⟩, [⟨.R, .H, .R, .H, .H⟩, ⟨.L, .H, .R, .H, .H⟩, ⟨.L, .H, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩])
  | .R, .H, .R, .L => (.e2, ⟨.H, .H, .H, .H, .R⟩, [⟨.H, .H, .H, .H, .L⟩, ⟨.R, .H, .H, .H, .L⟩, ⟨.R, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .R, .H, .R, .R => (.e2, ⟨.H, .H, .H, .H, .R⟩, [⟨.L, .H, .H, .H, .R⟩, ⟨.L, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .R, .H, .R, .H => (.e1, ⟨.L, .H, .L, .H, .R⟩, [⟨.L, .H, .L, .H, .H⟩, ⟨.R, .H, .L, .H, .H⟩, ⟨.R, .H, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩])
  | .R, .H, .H, .L => (.e1, ⟨.R, .H, .R, .H, .H⟩, [⟨.R, .H, .R, .H, .L⟩, ⟨.H, .H, .R, .H, .L⟩, ⟨.H, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .R, .H, .H, .R => (.e1, ⟨.L, .H, .L, .H, .H⟩, [⟨.L, .H, .L, .H, .R⟩, ⟨.H, .H, .L, .H, .R⟩, ⟨.H, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .R, .H, .H, .H => (.e2, ⟨.H, .H, .H, .H, .H⟩, [])
  | .H, .L, .L, .L => (.e2, ⟨.H, .H, .H, .H, .L⟩, [⟨.R, .H, .H, .H, .L⟩, ⟨.R, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .H, .L, .L, .R => (.e2, ⟨.H, .H, .H, .H, .L⟩, [⟨.H, .H, .H, .H, .R⟩, ⟨.L, .H, .H, .H, .R⟩, ⟨.L, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .H, .L, .L, .H => (.e0, ⟨.H, .R, .H, .L, .L⟩, [⟨.H, .R, .H, .H, .L⟩, ⟨.H, .H, .H, .H, .L⟩, ⟨.L, .H, .H, .H, .L⟩, ⟨.L, .H, .R, .H, .L⟩, ⟨.R, .H, .R, .H, .L⟩, ⟨.R, .H, .R, .H, .H⟩, ⟨.L, .H, .R, .H, .H⟩, ⟨.L, .H, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩])
  | .H, .L, .R, .L => (.e2, ⟨.H, .H, .H, .H, .R⟩, [⟨.H, .H, .H, .H, .L⟩, ⟨.R, .H, .H, .H, .L⟩, ⟨.R, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .H, .L, .R, .R => (.e2, ⟨.H, .H, .H, .H, .R⟩, [⟨.L, .H, .H, .H, .R⟩, ⟨.L, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .H, .L, .R, .H => (.e0, ⟨.H, .R, .H, .L, .R⟩, [⟨.H, .R, .H, .H, .R⟩, ⟨.H, .H, .H, .H, .R⟩, ⟨.R, .H, .H, .H, .R⟩, ⟨.R, .H, .L, .H, .R⟩, ⟨.L, .H, .L, .H, .R⟩, ⟨.L, .H, .L, .H, .H⟩, ⟨.R, .H, .L, .H, .H⟩, ⟨.R, .H, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩])
  | .H, .L, .H, .L => (.e0, ⟨.H, .R, .H, .L, .H⟩, [⟨.H, .R, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩, ⟨.L, .H, .H, .H, .H⟩, ⟨.L, .H, .R, .H, .H⟩, ⟨.R, .H, .R, .H, .H⟩, ⟨.R, .H, .R, .H, .L⟩, ⟨.H, .H, .R, .H, .L⟩, ⟨.H, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .H, .L, .H, .R => (.e0, ⟨.H, .R, .H, .L, .H⟩, [⟨.H, .R, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩, ⟨.R, .H, .H, .H, .H⟩, ⟨.R, .H, .L, .H, .H⟩, ⟨.L, .H, .L, .H, .H⟩, ⟨.L, .H, .L, .H, .R⟩, ⟨.H, .H, .L, .H, .R⟩, ⟨.H, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .H, .L, .H, .H => (.e2, ⟨.H, .H, .H, .H, .H⟩, [])
  | .H, .R, .L, .L => (.e2, ⟨.H, .H, .H, .H, .L⟩, [⟨.R, .H, .H, .H, .L⟩, ⟨.R, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .H, .R, .L, .R => (.e2, ⟨.H, .H, .H, .H, .L⟩, [⟨.H, .H, .H, .H, .R⟩, ⟨.L, .H, .H, .H, .R⟩, ⟨.L, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .H, .R, .L, .H => (.e0, ⟨.H, .L, .H, .R, .L⟩, [⟨.H, .L, .H, .H, .L⟩, ⟨.H, .H, .H, .H, .L⟩, ⟨.L, .H, .H, .H, .L⟩, ⟨.L, .H, .R, .H, .L⟩, ⟨.R, .H, .R, .H, .L⟩, ⟨.R, .H, .R, .H, .H⟩, ⟨.L, .H, .R, .H, .H⟩, ⟨.L, .H, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩])
  | .H, .R, .R, .L => (.e2, ⟨.H, .H, .H, .H, .R⟩, [⟨.H, .H, .H, .H, .L⟩, ⟨.R, .H, .H, .H, .L⟩, ⟨.R, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .H, .R, .R, .R => (.e2, ⟨.H, .H, .H, .H, .R⟩, [⟨.L, .H, .H, .H, .R⟩, ⟨.L, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .H, .R, .R, .H => (.e0, ⟨.H, .L, .H, .R, .R⟩, [⟨.H, .L, .H, .H, .R⟩, ⟨.H, .H, .H, .H, .R⟩, ⟨.R, .H, .H, .H, .R⟩, ⟨.R, .H, .L, .H, .R⟩, ⟨.L, .H, .L, .H, .R⟩, ⟨.L, .H, .L, .H, .H⟩, ⟨.R, .H, .L, .H, .H⟩, ⟨.R, .H, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩])
  | .H, .R, .H, .L => (.e0, ⟨.H, .L, .H, .R, .H⟩, [⟨.H, .L, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩, ⟨.L, .H, .H, .H, .H⟩, ⟨.L, .H, .R, .H, .H⟩, ⟨.R, .H, .R, .H, .H⟩, ⟨.R, .H, .R, .H, .L⟩, ⟨.H, .H, .R, .H, .L⟩, ⟨.H, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .H, .R, .H, .R => (.e0, ⟨.H, .L, .H, .R, .H⟩, [⟨.H, .L, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩, ⟨.R, .H, .H, .H, .H⟩, ⟨.R, .H, .L, .H, .H⟩, ⟨.L, .H, .L, .H, .H⟩, ⟨.L, .H, .L, .H, .R⟩, ⟨.H, .H, .L, .H, .R⟩, ⟨.H, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .H, .R, .H, .H => (.e2, ⟨.H, .H, .H, .H, .H⟩, [])
  | .H, .H, .L, .L => (.e2, ⟨.H, .H, .H, .H, .L⟩, [⟨.R, .H, .H, .H, .L⟩, ⟨.R, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .H, .H, .L, .R => (.e2, ⟨.H, .H, .H, .H, .L⟩, [⟨.H, .H, .H, .H, .R⟩, ⟨.L, .H, .H, .H, .R⟩, ⟨.L, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .H, .H, .L, .H => (.e1, ⟨.R, .H, .R, .H, .L⟩, [⟨.R, .H, .R, .H, .H⟩, ⟨.L, .H, .R, .H, .H⟩, ⟨.L, .H, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩])
  | .H, .H, .R, .L => (.e2, ⟨.H, .H, .H, .H, .R⟩, [⟨.H, .H, .H, .H, .L⟩, ⟨.R, .H, .H, .H, .L⟩, ⟨.R, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .H, .H, .R, .R => (.e2, ⟨.H, .H, .H, .H, .R⟩, [⟨.L, .H, .H, .H, .R⟩, ⟨.L, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .H, .H, .R, .H => (.e1, ⟨.L, .H, .L, .H, .R⟩, [⟨.L, .H, .L, .H, .H⟩, ⟨.R, .H, .L, .H, .H⟩, ⟨.R, .H, .H, .H, .H⟩, ⟨.H, .H, .H, .H, .H⟩])
  | .H, .H, .H, .L => (.e1, ⟨.R, .H, .R, .H, .H⟩, [⟨.R, .H, .R, .H, .L⟩, ⟨.H, .H, .R, .H, .L⟩, ⟨.H, .H, .L, .H, .L⟩, ⟨.L, .H, .L, .H, .L⟩])
  | .H, .H, .H, .R => (.e1, ⟨.L, .H, .L, .H, .H⟩, [⟨.L, .H, .L, .H, .R⟩, ⟨.H, .H, .L, .H, .R⟩, ⟨.H, .H, .R, .H, .R⟩, ⟨.R, .H, .R, .H, .R⟩])
  | .H, .H, .H, .H => (.e2, ⟨.H, .H, .H, .H, .H⟩, [])

/-- The first node of a plan is what the induction hypothesis delivers. -/
def entryOk (r q t : Pos) : Entry → Node → Bool
  | .e0, u => u = ⟨H, u.y, r, q, t⟩
  | .e1, u => u = ⟨u.x, H, u.x, q, t⟩
  | .e2, u => u = ⟨H, u.y, H, u.y, t⟩

/-- What is left of b_{k+3} after the first leg. -/
def cap : Entry → ℕ × ℕ × ℕ
  | .e0 => (3, 2, 4)
  | .e1 => (2, 1, 3)
  | .e2 => (2, 0, 2)

theorem plan_ok : ∀ r q t y : Pos,
    entryOk r q t (plan r q t y).1 (plan r q t y).2.1 = true ∧
    good ⟨y, H, y, H, y⟩ (plan r q t y).2.1 (plan r q t y).2.2 (cap (plan r q t y).1) = true := by
  decide +kernel

theorem F_eq_G0 (k : ℕ) (x y : Pos) (s : ℕ → Pos) :
    F k x y s = G k ⟨x, y, s k, s (k + 1), s (k + 2)⟩ s := by
  funext j; unfold F G; split_ifs <;> simp_all

theorem F_eq_G1 (k : ℕ) (x y : Pos) (s : ℕ → Pos) :
    F (k + 1) x y s = G k ⟨y, x, y, s (k + 1), s (k + 2)⟩ s := by
  funext j; unfold F G; split_ifs <;> first | rfl | (exfalso; omega) | simp_all

theorem F_eq_G2 (k : ℕ) (x y : Pos) (s : ℕ → Pos) :
    F (k + 2) x y s = G k ⟨x, y, x, y, s (k + 2)⟩ s := by
  funext j; unfold F G; split_ifs <;> first | rfl | (exfalso; omega) | simp_all

theorem F_eq_G3 (k : ℕ) (x y : Pos) (s : ℕ → Pos) :
    F (k + 3) x y s = G k ⟨y, x, y, x, y⟩ s := by
  funext j; unfold F G; split_ifs <;> first | rfl | (exfalso; omega)

/-- From any state, the class of the largest disc can be collected at `y` and the other class at
home in at most b_n moves. -/
theorem to_sorted : ∀ (n : ℕ) (s : ℕ → Pos) (y : Pos), Reach n s (F n H y s) (b n)
  | 0, s, y => by
      have : F 0 H y s = s := by funext j; simp [F]
      rw [this]; exact Reach.refl _ _
  | 1, s, y => by
      rw [b_one]
      refine Reach.one 0 (by omega) ?_ (by intro j hj; omega)
      intro j hj; simp [F, hj]
  | 2, s, y => by
      rw [b_two]
      have h1 : Reach 2 s (F 1 H H s) 1 := by
        refine Reach.one 0 (by omega) ?_ (by intro j hj; omega)
        intro j hj; simp [F, hj]
      have h2 : Reach 2 (F 1 H H s) (F 2 H y s) 1 := by
        refine Reach.one 1 (by omega) ?_ ?_
        · intro j hj
          rcases (by omega : j = 0 ∨ 2 ≤ j) with rfl | hj
          · simp [F]
          · simp [F, show ¬ j < 1 by omega, show ¬ j < 2 by omega]
        · intro j hj
          obtain rfl : j = 0 := by omega
          simp [F, Free, sm]
      exact h1.trans h2
  | k + 3, s, y => by
      obtain ⟨h1, h2⟩ := plan_ok (s k) (s (k + 1)) (s (k + 2)) y
      have hg := good_sound h2 k s
      rw [F_eq_G3]
      generalize plan (s k) (s (k + 1)) (s (k + 2)) y = p at *
      obtain ⟨e, u, l⟩ := p
      have i0 := b_step k
      have i1 : b (k + 1) + h3 ((k + 1) / 2) + 1 ≤ b (k + 2) := b_step (k + 1)
      have i2 : b (k + 2) + h3 ((k + 2) / 2) + 1 ≤ b (k + 3) := b_step (k + 2)
      have i3 := b_rec k
      have i4 := h3_succ (k / 2)
      rw [show (k + 2) / 2 = k / 2 + 1 by omega] at i2
      cases e
      · have h := (to_sorted k s u.y).lift (by omega : k ≤ k + 3)
        simp only [entryOk, decide_eq_true_eq] at h1
        rw [F_eq_G0, ← h1] at h
        refine (h.trans hg).mono ?_
        simp only [cap, val]; omega
      · have h := (to_sorted (k + 1) s u.x).lift (by omega : k + 1 ≤ k + 3)
        simp only [entryOk, decide_eq_true_eq] at h1
        rw [F_eq_G1, ← h1] at h
        refine (h.trans hg).mono ?_
        simp only [cap, val]; omega
      · have h := (to_sorted (k + 2) s u.y).lift (by omega : k + 2 ≤ k + 3)
        simp only [entryOk, decide_eq_true_eq] at h1
        rw [F_eq_G2, ← h1] at h
        refine (h.trans hg).mono ?_
        simp only [cap, val]; omega

/-! ### Any state to any state in a_n moves -/

/-- The neutral peg other than `p`. -/
def opp : Pos → Pos
  | L => R
  | R => L
  | H => H

/-- With disc `k+1` not on `opp p`: collect everything below disc `k+2` on `opp p`, except disc
`k+1`, which goes home. -/
theorem to_V (k : ℕ) (s : ℕ → Pos) (p : Pos) (hp : p ≠ H) (hq : s (k + 1) = H ∨ s (k + 1) = p)
    (ih : ∀ s t : ℕ → Pos, (∀ j, k + 1 ≤ j → s j = t j) → Reach (k + 1) s t (a (k + 1))) :
    Reach (k + 3) s (G k ⟨opp p, opp p, opp p, H, s (k + 2)⟩ s) (2 * b k + 2) := by
  have h1 := (ih s (G k ⟨opp p, opp p, opp p, s (k + 1), s (k + 2)⟩ s) (by
    intro j hj; unfold G; split_ifs <;> first | (exfalso; omega) | simp_all)).lift
      (by omega : k + 1 ≤ k + 3)
  have h2 : good ⟨opp p, opp p, opp p, H, s (k + 2)⟩ ⟨opp p, opp p, opp p, s (k + 1), s (k + 2)⟩
      [⟨opp p, opp p, opp p, H, s (k + 2)⟩] (0, 0, 1) = true ∨ s (k + 1) = H := by
    have key : ∀ p q t : Pos, p ≠ H → (q = H ∨ q = p) → good ⟨opp p, opp p, opp p, H, t⟩
        ⟨opp p, opp p, opp p, q, t⟩ [⟨opp p, opp p, opp p, H, t⟩] (0, 0, 1) = true ∨ q = H := by
      decide
    exact key _ _ _ hp hq
  rcases h2 with h2 | h2
  · exact (h1.trans (good_sound h2 k s)).mono (by simp only [a, val]; omega)
  · rw [h2] at h1
    exact h1.mono (by simp only [a]; omega)

/-- With disc `k+1` on `p` or on `opp p`: collect disc `k+1` and the class of disc `k+2` below it on
`opp p`, the other class at home. -/
theorem to_X (k : ℕ) (s : ℕ → Pos) (p : Pos) (hq : s (k + 1) = opp p ∨ s (k + 1) = p) :
    Reach (k + 3) s (G k ⟨opp p, H, opp p, opp p, s (k + 2)⟩ s)
      (b (k + 1) + if s (k + 1) = opp p then 0 else 2 * h3 (k / 2) + 2) := by
  split_ifs with h
  · have := (to_sorted (k + 1) s (opp p)).lift (by omega : k + 1 ≤ k + 3)
    rwa [F_eq_G1, h] at this
  · have h1 := (to_sorted (k + 1) s H).lift (by omega : k + 1 ≤ k + 3)
    rw [F_eq_G1] at h1
    have hq : s (k + 1) = p := by tauto
    have hp : p ≠ H := by rintro rfl; exact h hq
    rw [hq] at h1
    have h2 : ∀ p t : Pos, p ≠ H → good ⟨opp p, H, opp p, opp p, t⟩ ⟨H, H, H, p, t⟩
        [⟨H, H, H, opp p, t⟩, ⟨p, H, H, opp p, t⟩, ⟨p, H, opp p, opp p, t⟩,
          ⟨opp p, H, opp p, opp p, t⟩] (2, 0, 2) = true := by decide
    refine (h1.trans (good_sound (h2 p (s (k + 2)) hp) k s)).mono ?_
    simp only [val]; omega

/-- The same target when disc `k+1` starts at home. -/
theorem home_to_X (k : ℕ) (s : ℕ → Pos) (p : Pos) (hp : p ≠ H) (hq : s (k + 1) = H)
    (ht : s (k + 2) = p ∨ s (k + 2) = H) :
    Reach (k + 3) s (G k ⟨opp p, H, opp p, opp p, s (k + 2)⟩ s)
      (b k + h3 (k / 2) + 2 * h3 ((k + 1) / 2) + 3) := by
  have key : ∀ p r t : Pos, p ≠ H → (t = p ∨ t = H) →
      (r = p ∧ good ⟨opp p, H, opp p, opp p, t⟩ ⟨H, p, p, H, t⟩
        [⟨H, p, p, opp p, t⟩, ⟨H, H, p, opp p, t⟩, ⟨H, H, opp p, opp p, t⟩,
          ⟨opp p, H, opp p, opp p, t⟩] (1, 2, 3) = true) ∨
      (r = opp p ∧ good ⟨opp p, H, opp p, opp p, t⟩ ⟨H, H, opp p, H, t⟩
        [⟨H, H, p, H, t⟩, ⟨H, p, p, H, t⟩, ⟨H, p, p, opp p, t⟩, ⟨H, H, p, opp p, t⟩,
          ⟨H, H, opp p, opp p, t⟩, ⟨opp p, H, opp p, opp p, t⟩] (1, 2, 3) = true) ∨
      (r = H ∧ good ⟨opp p, H, opp p, opp p, t⟩ ⟨H, p, H, H, t⟩
        [⟨H, p, H, opp p, t⟩, ⟨H, H, H, opp p, t⟩, ⟨p, H, H, opp p, t⟩, ⟨p, H, opp p, opp p, t⟩,
          ⟨opp p, H, opp p, opp p, t⟩] (1, 2, 3) = true) := by decide
  have h1 := fun y => (to_sorted k s y).lift (by omega : k ≤ k + 3)
  rcases key p (s k) (s (k + 2)) hp ht with ⟨hr, h⟩ | ⟨hr, h⟩ | ⟨hr, h⟩
  · have := h1 p
    rw [F_eq_G0, hq, hr] at this
    exact (this.trans (good_sound h k s)).mono (by simp only [val]; omega)
  · have := h1 H
    rw [F_eq_G0, hq, hr] at this
    exact (this.trans (good_sound h k s)).mono (by simp only [val]; omega)
  · have := h1 p
    rw [F_eq_G0, hq, hr] at this
    exact (this.trans (good_sound h k s)).mono (by simp only [val]; omega)

theorem G_congr (k : ℕ) (u : Node) {s t : ℕ → Pos} (h : ∀ j, k + 3 ≤ j → s j = t j) :
    G k u s = G k u t := by
  funext j; unfold G; split_ifs <;> first | rfl | (apply h; omega)

/-- The largest disc goes from a neutral peg to its home. -/
theorem neutral_home (k : ℕ) (s t : ℕ → Pos) (p : Pos) (hp : p ≠ H) (hs : s (k + 2) = p)
    (ht : t (k + 2) = H) (hst : ∀ j, k + 3 ≤ j → s j = t j)
    (ih : ∀ s t : ℕ → Pos, (∀ j, k + 1 ≤ j → s j = t j) → Reach (k + 1) s t (a (k + 1))) :
    Reach (k + 3) s t (2 * b (k + 2) + 1) := by
  have i1 := b_step k
  have i2 : b (k + 1) + h3 ((k + 1) / 2) + 1 ≤ b (k + 2) := b_step (k + 1)
  have i3 := b_double k
  have i4 := h3_le k
  have mV : ∀ p : Pos, p ≠ H → good ⟨opp p, opp p, opp p, H, H⟩ ⟨opp p, opp p, opp p, H, p⟩
      [⟨opp p, opp p, opp p, H, H⟩] (0, 0, 1) = true := by decide
  have mX : ∀ p : Pos, p ≠ H → good ⟨opp p, H, opp p, opp p, H⟩ ⟨opp p, H, opp p, opp p, p⟩
      [⟨opp p, H, opp p, opp p, H⟩] (0, 0, 1) = true := by decide
  have viaV : (s (k + 1) = H ∨ s (k + 1) = p) → (t (k + 1) = H ∨ t (k + 1) = p) →
      Reach (k + 3) s t (2 * b (k + 2) + 1) := by
    intro h1 h2
    have g1 := to_V k s p hp h1 ih
    have g2 := to_V k t p hp h2 ih
    rw [hs] at g1
    rw [ht, ← G_congr k _ hst] at g2
    refine ((g1.trans (good_sound (mV p hp) k s)).trans g2.symm).mono ?_
    simp only [val]; omega
  have viaX : ∀ m n, Reach (k + 3) s (G k ⟨opp p, H, opp p, opp p, s (k + 2)⟩ s) m →
      Reach (k + 3) t (G k ⟨opp p, H, opp p, opp p, t (k + 2)⟩ t) n →
      m + 1 + n ≤ 2 * b (k + 2) + 1 → Reach (k + 3) s t (2 * b (k + 2) + 1) := by
    intro m n g1 g2 hmn
    rw [hs] at g1
    rw [ht, ← G_congr k _ hst] at g2
    refine ((g1.trans (good_sound (mX p hp) k s)).trans g2.symm).mono ?_
    simp only [val]; omega
  have tri : ∀ q : Pos, q = H ∨ q = p ∨ q = opp p := by
    have key : ∀ p q : Pos, p ≠ H → q = H ∨ q = p ∨ q = opp p := by decide
    exact fun q => key p q hp
  have hne : p ≠ opp p := by
    have key : ∀ p : Pos, p ≠ H → p ≠ opp p := by decide
    exact key p hp
  rcases tri (s (k + 1)) with h1 | h1 | h1 <;> rcases tri (t (k + 1)) with h2 | h2 | h2
  · exact viaV (.inl h1) (.inl h2)
  · exact viaV (.inl h1) (.inr h2)
  · refine viaX _ _ (home_to_X k s p hp h1 (.inl hs)) (to_X k t p (.inl h2)) ?_
    rw [ite_eq_left h2]; omega
  · exact viaV (.inr h1) (.inl h2)
  · exact viaV (.inr h1) (.inr h2)
  · refine viaX _ _ (to_X k s p (.inr h1)) (to_X k t p (.inl h2)) ?_
    rw [ite_eq_left h2, ite_eq_right (by rw [h1]; exact hne)]; omega
  · refine viaX _ _ (to_X k s p (.inl h1)) (home_to_X k t p hp h2 (.inr ht)) ?_
    rw [ite_eq_left h1]; omega
  · refine viaX _ _ (to_X k s p (.inl h1)) (to_X k t p (.inr h2)) ?_
    rw [ite_eq_left h1, ite_eq_right (by rw [h2]; exact hne)]; omega
  · refine viaX _ _ (to_X k s p (.inl h1)) (to_X k t p (.inl h2)) ?_
    rw [ite_eq_left h1, ite_eq_left h2]; omega

/-- Any two configurations of `n` discs are at most a_n moves apart. -/
theorem reach_all : ∀ (n : ℕ) (s t : ℕ → Pos), (∀ j, n ≤ j → s j = t j) → Reach n s t (a n)
  | 0, s, t, h => by
      have : s = t := funext fun j => h j (by omega)
      rw [this]; exact Reach.refl _ _
  | 1, s, t, h => by
      refine (Reach.one 0 (by omega) (fun j hj => h j (by omega)) (by intro j hj; omega)).mono ?_
      simp [a]
  | 2, s, t, h => by
      obtain ⟨z, hz1, hz2⟩ : ∃ z : Pos, Free false z (s 1) ∧ Free false z (t 1) := by
        generalize s 1 = x
        generalize t 1 = y
        revert x y; decide
      have h1 : Reach 2 s (Function.update s 0 z) 1 :=
        Reach.one 0 (by omega) (fun j hj => by simp [hj]) (by intro j hj; omega)
      have h3 : Reach 2 (Function.update t 0 z) t 1 :=
        Reach.one 0 (by omega) (fun j hj => by simp [hj]) (by intro j hj; omega)
      have h2 : Reach 2 (Function.update s 0 z) (Function.update t 0 z) 1 := by
        refine Reach.one 1 (by omega) ?_ ?_
        · intro j hj
          by_cases h0 : j = 0
          · simp [h0]
          · simpa [h0] using h j (by omega)
        · intro j hj
          obtain rfl : j = 0 := by omega
          simpa [sm] using ⟨hz1, hz2⟩
      refine ((h1.trans h2).trans h3).mono ?_
      simp only [a, b_one]; omega
  | k + 3, s, t, h => by
      by_cases hst : s (k + 2) = t (k + 2)
      · refine ((reach_all (k + 2) s t fun j hj => ?_).lift (by omega)).mono (a_mono_step (k + 2))
        rcases (by omega : j = k + 2 ∨ k + 3 ≤ j) with rfl | hj
        · exact hst
        · exact h j hj
      have ih := reach_all (k + 1)
      show Reach (k + 3) s t (2 * b (k + 2) + 1)
      by_cases h1 : s (k + 2) = H
      · exact (neutral_home k t s _ (fun h2 => hst (h1.trans h2.symm)) rfl h1
          (fun j hj => (h j hj).symm) ih).symm
      by_cases h2 : t (k + 2) = H
      · exact neutral_home k s t _ h1 rfl h2 h ih
      have g1 := (to_sorted (k + 2) s H).lift (by omega : k + 2 ≤ k + 3)
      have g2 := (to_sorted (k + 2) t H).lift (by omega : k + 2 ≤ k + 3)
      rw [F_eq_G2] at g1 g2
      rw [← G_congr k _ h] at g2
      have m : ∀ x y : Pos, x ≠ H → y ≠ H → x ≠ y →
          good ⟨H, H, H, H, y⟩ ⟨H, H, H, H, x⟩ [⟨H, H, H, H, y⟩] (0, 0, 1) = true := by decide
      refine ((g1.trans (good_sound (m _ _ h1 h2 hst) k s)).trans g2.symm).mono ?_
      simp only [val]; omega

/-! ### Transfer to the state graph -/

/-- The peg of disc index `i` at a position. -/
def dec (i : ℕ) : Pos → Peg
  | L => .N1
  | R => .N2
  | H => if Even (i + 1) then .E else .O

/-- The position of a peg. -/
def enc : Peg → Pos
  | .N1 => L
  | .N2 => R
  | _ => H

theorem dec_eq_iff (i j : ℕ) (x y : Pos) : dec i x = dec j y → ¬ Free (sm j i) x y := by
  intro h hF
  apply hF
  cases x <;> cases y
  case H.H =>
    refine ⟨rfl, Or.inr ?_⟩
    simp only [dec] at h
    simp only [sm, beq_iff_eq]
    by_cases h1 : Even (i + 1) <;> by_cases h2 : Even (j + 1) <;> simp [h1, h2] at h <;>
      simp only [Nat.even_iff] at h1 h2 <;> omega
  all_goals first
    | exact ⟨rfl, Or.inl (by decide)⟩
    | (exfalso; simp only [dec] at h; first | (exact absurd h (by decide)) | (split_ifs at h))

theorem dec_ok (i : ℕ) (x : Pos) :
    (Even (i + 1) → dec i x ≠ Peg.O) ∧ (Odd (i + 1) → dec i x ≠ Peg.E) := by
  cases x
  · simp [dec]
  · simp [dec]
  · by_cases h : Even (i + 1)
    · simp [dec, h]
    · simp [dec, h]

/-- The state of a position function. -/
def toState (n : ℕ) (s : ℕ → Pos) : State n := ⟨fun i => dec i (s i), fun i => dec_ok i (s i)⟩

/-- The position function of a state. -/
def ofState {n : ℕ} (s : State n) : ℕ → Pos := fun i => if h : i < n then enc (s.1 ⟨i, h⟩) else L

theorem toState_ofState {n : ℕ} (s : State n) : toState n (ofState s) = s := by
  apply Subtype.ext
  funext i
  have h := s.2 i
  simp only [toState, ofState, i.isLt, dite_eq_left, Fin.eta]
  generalize s.1 i = p at *
  cases p <;> simp_all [enc, dec]

theorem Step.adj {n : ℕ} {s t : ℕ → Pos} (h : Step n s t) :
    (graph n).Adj (toState n s) (toState n t) := by
  obtain ⟨i, hi, h1, h2, h3⟩ := h
  refine ⟨⟨i, hi⟩, ?_, ?_, ?_⟩
  · intro h
    refine dec_eq_iff _ _ _ _ h ?_
    unfold Free; tauto
  · intro k hk
    have : k.val ≠ i := fun h => hk (Fin.ext h)
    simp only [toState, h2 _ this]
  · intro k hk
    exact ⟨fun h => dec_eq_iff _ _ _ _ h (h3 k hk).1, fun h => dec_eq_iff _ _ _ _ h (h3 k hk).2⟩

theorem Reach.walk {n : ℕ} {s t : ℕ → Pos} {k : ℕ} (h : Reach n s t k) :
    ∃ w : (graph n).Walk (toState n s) (toState n t), w.length ≤ k := by
  induction h with
  | refl s k => exact ⟨.nil, Nat.zero_le _⟩
  | cons hs _ ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨.cons hs.adj w, by simpa using hw⟩

theorem walk_le (n : ℕ) (s t : State n) : ∃ w : (graph n).Walk s t, w.length ≤ a n := by
  have h := (reach_all n (ofState s) (ofState t) (by
    intro j hj; simp [ofState, show ¬ j < n by omega])).walk
  rwa [toState_ofState, toState_ofState] at h

/-! ### Results -/

instance (n : ℕ) : Nonempty (State n) := ⟨tower1 n⟩

theorem graph_connected (n : ℕ) : (graph n).Connected :=
  ⟨fun s t => ⟨(walk_le n s t).choose⟩⟩

/-- Any two feasible states are at distance at most a_n. -/
theorem dist_le_a (n : ℕ) (s t : State n) : (graph n).dist s t ≤ a n := by
  obtain ⟨w, hw⟩ := walk_le n s t
  exact (SimpleGraph.dist_le w).trans hw

theorem ediam_le_a (n : ℕ) : (graph n).ediam ≤ a n := by
  refine SimpleGraph.ediam_le_of_edist_le fun s t => ?_
  obtain ⟨w, hw⟩ := walk_le n s t
  exact (SimpleGraph.edist_le w).trans (by exact_mod_cast hw)

theorem ediam_ne_top (n : ℕ) : (graph n).ediam ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (ediam_le_a n)

/-- **Upper half of the conjecture, unconditional:** diam(H̃_4^n) ≤ a_n. -/
theorem diam_le_a (n : ℕ) : (graph n).diam ≤ a n :=
  ENat.toNat_le_of_le_natCast (ediam_le_a n)

theorem A_le_diam (n : ℕ) : A n ≤ (graph n).diam :=
  SimpleGraph.dist_le_diam (ediam_ne_top n)

/-- The conjecture, as stated in the paper. -/
def DiameterConjecture : Prop := ∀ n : ℕ, 1 ≤ n → (graph n).diam = A n ∧ A n = a n

/-- The conjecture is equivalent to the optimality of the paper's algorithm for objective (a). -/
theorem conjecture_iff : DiameterConjecture ↔ ∀ n : ℕ, 1 ≤ n → A n = a n :=
  ⟨fun h n hn => (h n hn).2, fun h n hn =>
    ⟨le_antisymm ((diam_le_a n).trans (h n hn).ge) (A_le_diam n), h n hn⟩⟩

/-- The conjecture, given A_n = a_n (part of the paper's Conjecture 2). -/
theorem conjecture_of_optimality (h : ∀ n : ℕ, 1 ≤ n → A n = a n) : DiameterConjecture :=
  conjecture_iff.2 h

end HanoiParityDiameter

#print axioms HanoiParityDiameter.dist_le_a
#print axioms HanoiParityDiameter.diam_le_a
#print axioms HanoiParityDiameter.conjecture_iff
#print axioms HanoiParityDiameter.conjecture_of_optimality
