-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
Bridge between Conj/HanoiParityDiameter.lean (the paper's state graph as a `SimpleGraph`) and the list model
of github.com/12fn/mehiri-parity-hanoi (F. Norris, Apache-2.0, commit 7dbba48d), whose `Mehiri.Conjecture2`
contains A_n = a_n. Only `Mehiri.Defs` is imported here; the optimality statement enters as a hypothesis.
-/
import Mehiri.Defs
import Conj.HanoiParityDiameter

namespace HanoiParityDiameter

/-- The same peg in the other model. -/
def cv : Peg → Mehiri.Peg
  | .N1 => .N1
  | .E => .E
  | .O => .O
  | .N2 => .N2

theorem cv_inj {p q : Peg} (h : cv p = cv q) : p = q := by
  cases p <;> cases q <;> first | rfl | (exact absurd h (by decide))

/-- The list of the pegs of discs `n-1, …, 0`. -/
def toL (f : ℕ → Mehiri.Peg) : ℕ → List Mehiri.Peg
  | 0 => []
  | n + 1 => f n :: toL f n

theorem toL_length (f : ℕ → Mehiri.Peg) : ∀ n, (toL f n).length = n
  | 0 => rfl
  | n + 1 => by simp [toL, toL_length f n]

theorem mem_toL {f : ℕ → Mehiri.Peg} {p : Mehiri.Peg} : ∀ {n}, p ∈ toL f n → ∃ j < n, f j = p
  | 0, h => by simp [toL] at h
  | n + 1, h => by
      rcases List.mem_cons.1 h with h | h
      · exact ⟨n, by omega, h.symm⟩
      · obtain ⟨j, hj, e⟩ := mem_toL h
        exact ⟨j, by omega, e⟩

theorem toL_congr {f g : ℕ → Mehiri.Peg} : ∀ n, (∀ j < n, f j = g j) → toL f n = toL g n
  | 0, _ => rfl
  | n + 1, h => by
      simp only [toL]
      rw [h n (by omega), toL_congr n fun j hj => h j (by omega)]

theorem step_toL {f g : ℕ → Mehiri.Peg} {i : ℕ} (h1 : f i ≠ g i) (h2 : ∀ j, j ≠ i → f j = g j)
    (h3 : ∀ j < i, f j ≠ f i ∧ f j ≠ g i) (hf : Mehiri.allowed (i + 1) (f i))
    (hg : Mehiri.allowed (i + 1) (g i)) :
    ∀ n, i < n → Mehiri.Step Mehiri.allowed (toL f n) (toL g n)
  | n + 1, hn => by
      simp only [toL]
      by_cases hi : i = n
      · subst hi
        rw [← toL_congr (f := f) (g := g) i fun j hj => h2 j hj.ne]
        refine .head ⟨h1, by rwa [toL_length], by rwa [toL_length], ?_, ?_⟩
        · intro hm; obtain ⟨j, hj, e⟩ := mem_toL hm; exact (h3 j hj).1 e
        · intro hm; obtain ⟨j, hj, e⟩ := mem_toL hm; exact (h3 j hj).2 e
      · rw [h2 n (Ne.symm hi)]
        exact .tail _ (step_toL h1 h2 h3 hf hg n (by omega))

/-- The pegs of a state in the other model. -/
def pegs {n : ℕ} (s : State n) : ℕ → Mehiri.Peg :=
  fun i => if h : i < n then cv (s.1 ⟨i, h⟩) else .N1

theorem allowed_pegs {n : ℕ} (s : State n) (i : Fin n) :
    Mehiri.allowed (i.val + 1) (cv (s.1 i)) := by
  have h := s.2 i
  generalize s.1 i = p at h
  cases p
  · trivial
  · have : ¬ Odd (i.val + 1) := fun h' => h.2 h' rfl
    exact Nat.even_iff.1 (Nat.not_odd_iff_even.1 this)
  · have : ¬ Even (i.val + 1) := fun h' => h.1 h' rfl
    exact Nat.odd_iff.1 (Nat.not_even_iff_odd.1 this)
  · trivial

theorem adj_step {n : ℕ} {s t : State n} (h : (graph n).Adj s t) :
    Mehiri.Step Mehiri.allowed (toL (pegs s) n) (toL (pegs t) n) := by
  obtain ⟨d, h1, h2, h3⟩ := h
  have es : pegs s d = cv (s.1 d) := by simp [pegs]
  have et : pegs t d = cv (t.1 d) := by simp [pegs]
  refine step_toL (i := d.val) ?_ ?_ ?_ ?_ ?_ n d.isLt
  · rw [es, et]; exact fun h => h1 (cv_inj h)
  · intro j hj
    by_cases hn : j < n
    · simp only [pegs, hn, dif_pos]
      rw [h2 ⟨j, hn⟩ fun h => hj (congrArg Fin.val h)]
    · simp [pegs, hn]
  · intro j hj
    have hn : j < n := hj.trans d.isLt
    have ej : pegs s j = cv (s.1 ⟨j, hn⟩) := by simp [pegs, hn]
    rw [es, et, ej]
    have := h3 ⟨j, hn⟩ hj
    exact ⟨fun h => this.1 (cv_inj h), fun h => this.2 (cv_inj h)⟩
  · rw [es]; exact allowed_pegs s d
  · rw [et]; exact allowed_pegs t d

theorem walk_reach {n : ℕ} {s t : State n} (w : (graph n).Walk s t) :
    Mehiri.Reach Mehiri.allowed (toL (pegs s) n) (toL (pegs t) n) w.length := by
  induction w with
  | nil => exact ⟨.nil _, rfl⟩
  | cons h _ ih =>
      obtain ⟨π, hπ⟩ := ih
      exact ⟨.cons (adj_step h) π, by simp [Mehiri.Path.length, hπ]⟩

theorem toL_mk (f : ℕ → Mehiri.Peg) (g : ℕ → Mehiri.Peg) :
    ∀ n, (∀ j < n, f j = g (j + 1)) → toL f n = Mehiri.mk g n
  | 0, _ => rfl
  | n + 1, h => by
      simp only [toL, Mehiri.mk]
      rw [h n (by omega), toL_mk f g n fun j hj => h j (by omega)]

theorem mehiri_A_le (n : ℕ) : Mehiri.A n ≤ A n := by
  obtain ⟨w, hw⟩ := (graph_connected n).exists_walk_length_eq_dist (tower1 n) (tower2 n)
  have h := walk_reach w
  rw [hw, toL_mk (pegs (tower1 n)) (fun _ => .N1) n (by intro j hj; simp [pegs, hj, tower1, cv]),
    toL_mk (pegs (tower2 n)) (fun _ => .N2) n (by intro j hj; simp [pegs, hj, tower2, cv])] at h
  exact Nat.sInf_le h

theorem h3_eq (k : ℕ) : Mehiri.h3 k = h3 k := rfl

theorem seqs_eq : ∀ n, Mehiri.b n = b n ∧ Mehiri.c n = c n ∧ Mehiri.d n = d n
  | 0 => by simp [Mehiri.b, Mehiri.c, Mehiri.d, b, c, d]
  | 1 => by simp [Mehiri.b, Mehiri.c, Mehiri.d, b, c, d]
  | n + 2 => by
      obtain ⟨b0, c0, d0⟩ := seqs_eq n
      obtain ⟨b1, c1, d1⟩ := seqs_eq (n + 1)
      have e1 : (n + 2 - 1) / 2 = (n + 1) / 2 := by omega
      have e2 : (n + 2 - 2) / 2 = n / 2 := by omega
      rw [Mehiri.b.eq_3, Mehiri.c.eq_3, Mehiri.d.eq_3, b.eq_3, c.eq_3, d.eq_3, b0, b1, c1, d1]
      simp only [h3_eq, e1, e2, Nat.even_iff, and_self]

theorem a_eq (n : ℕ) : Mehiri.a n = a n := by
  cases n with
  | zero => rfl
  | succ n => simp only [Mehiri.a, a, (seqs_eq n).1]

/-- The diameter conjecture follows from the other model's Conjecture 2. -/
theorem conjecture_of_mehiri (h : Mehiri.Conjecture2) : DiameterConjecture := by
  refine conjecture_of_optimality fun n _ => le_antisymm ?_ ?_
  · exact (A_le_diam n).trans (diam_le_a n)
  · rw [← a_eq, ← (h n).1]; exact mehiri_A_le n

end HanoiParityDiameter

#print axioms HanoiParityDiameter.conjecture_of_mehiri
