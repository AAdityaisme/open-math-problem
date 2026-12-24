/-
  Generic "Tower of Hanoi with per-disc peg restrictions".

  A state of `n` discs is a list of pegs of length `n`, **largest disc first**:
  `x = [peg of disc n, peg of disc n-1, …, peg of disc 1]`.  So in `p :: t` the head `p` is the peg
  of the disc with label `t.length + 1`, and `t` describes the smaller discs.  Every list is a state
  (on each peg the discs are stacked in increasing order, as in the paper).

  `al L p` says that disc `L` may be on peg `p`.

  The move rule (classical rule + restriction): a disc may move from peg `p` to peg `q ≠ p` iff it
  is the top disc of `p` (no smaller disc on `p`), `q` carries no smaller disc, and both `p` and `q`
  are allowed for it.  Larger discs never matter.  This is `Step`: either the largest disc moves
  (`head`) under the condition on the smaller discs `t`, or a smaller disc moves (`tail`).
-/
import Mathlib

namespace Mehiri

section Generic
variable {P : Type} (al : ℕ → P → Prop)

/-- The disc with label `t.length + 1`, on peg `p` above the smaller discs `t`, may move to `q`. -/
def HeadLegal (p q : P) (t : List P) : Prop :=
  p ≠ q ∧ al (t.length + 1) p ∧ al (t.length + 1) q ∧ p ∉ t ∧ q ∉ t

/-- One legal move. -/
inductive Step : List P → List P → Prop
  | head {p q : P} {t : List P} : HeadLegal al p q t → Step (p :: t) (q :: t)
  | tail (p : P) {t t' : List P} : Step t t' → Step (p :: t) (p :: t')

/-- A legal move sequence (as the list of visited states). -/
inductive Path : List P → List P → Type
  | nil (x : List P) : Path x x
  | cons {x y z : List P} : Step al x y → Path y z → Path x z

variable {al}

namespace Path

/-- Number of moves. -/
def length : {x y : List P} → Path al x y → ℕ
  | _, _, nil _ => 0
  | _, _, cons _ π => π.length + 1

def append : {x y z : List P} → Path al x y → Path al y z → Path al x z
  | _, _, _, nil _, σ => σ
  | _, _, _, cons h π, σ => cons h (π.append σ)

theorem length_append : ∀ {x y z : List P} (π : Path al x y) (σ : Path al y z),
    (π.append σ).length = π.length + σ.length
  | _, _, _, nil _, σ => by simp [append, length]
  | _, _, _, cons h π, σ => by
      simp only [append, length, length_append π σ]; omega

end Path

/-- The move of the largest disc made by one step from `x` to `y`, if any: `[(from, to)]`. -/
def topMove [DecidableEq P] : List P → List P → List (P × P)
  | p :: _, q :: _ => if p = q then [] else [(p, q)]
  | _, _ => []

/-- The successive moves `(from, to)` of the largest disc along a path. -/
def Path.topMoves [DecidableEq P] : {x y : List P} → Path al x y → List (P × P)
  | _, _, .nil _ => []
  | x, _, @Path.cons _ _ _ y _ _ π => topMove x y ++ π.topMoves

/-- `Reach x y k`: there is a legal move sequence of exactly `k` moves from `x` to `y`. -/
def Reach (al : ℕ → P → Prop) (x y : List P) (k : ℕ) : Prop := ∃ π : Path al x y, π.length = k

/-- The distance: least number of moves (`sInf ∅ = 0`; we always prove reachability). -/
noncomputable def dist (al : ℕ → P → Prop) (x y : List P) : ℕ := sInf {k | Reach al x y k}

theorem Reach.refl (x : List P) : Reach al x x 0 := ⟨.nil x, rfl⟩

theorem Reach.trans {x y z : List P} {a b : ℕ} (h₁ : Reach al x y a) (h₂ : Reach al y z b) :
    Reach al x z (a + b) := by
  obtain ⟨π, rfl⟩ := h₁; obtain ⟨σ, rfl⟩ := h₂
  exact ⟨π.append σ, Path.length_append π σ⟩

theorem Reach.step {x y z : List P} {k : ℕ} (h : Step al x y) (h₂ : Reach al y z k) :
    Reach al x z (k + 1) := by
  obtain ⟨π, rfl⟩ := h₂; exact ⟨.cons h π, rfl⟩

theorem Reach.single {x y : List P} (h : Step al x y) : Reach al x y 1 := Reach.step h (Reach.refl y)

theorem Reach.eq_of_zero {x y : List P} (h : Reach al x y 0) : x = y := by
  obtain ⟨π, hπ⟩ := h
  cases π with
  | nil => rfl
  | cons _ _ => simp [Path.length] at hπ

theorem Reach.cases_succ {x z : List P} {k : ℕ} (h : Reach al x z (k + 1)) :
    ∃ y, Step al x y ∧ Reach al y z k := by
  obtain ⟨π, hπ⟩ := h
  cases π with
  | nil => simp [Path.length] at hπ
  | cons hs π => exact ⟨_, hs, π, by simp [Path.length] at hπ; omega⟩

theorem Reach.ne_zero {x y : List P} {k : ℕ} (h : Reach al x y k) (hne : x ≠ y) : 1 ≤ k := by
  rcases k with _ | k
  · exact absurd h.eq_of_zero hne
  · omega

/-- Larger discs are irrelevant: a path of the smaller discs lifts. -/
theorem Path.lift [DecidableEq P] (p : P) : ∀ {x y : List P} (π : Path al x y),
    ∃ σ : Path al (p :: x) (p :: y), σ.length = π.length ∧ σ.topMoves = []
  | _, _, .nil x => ⟨.nil _, rfl, rfl⟩
  | _, _, .cons h π => by
      obtain ⟨σ, h1, h2⟩ := Path.lift p π
      exact ⟨.cons (Step.tail p h) σ, by simp [Path.length, h1],
        by simp [Path.topMoves, topMove, h2]⟩

theorem Reach.lift (p : P) {x y : List P} {k : ℕ} (h : Reach al x y k) :
    Reach al (p :: x) (p :: y) k := by
  obtain ⟨π, rfl⟩ := h
  induction π with
  | nil => exact Reach.refl _
  | cons hs _ ih => exact Reach.step (Step.tail p hs) ih

theorem Step.length_eq {x y : List P} (h : Step al x y) : y.length = x.length := by
  induction h with
  | head _ => rfl
  | tail p _ ih => simp [ih]

theorem Reach.length_eq {x y : List P} {k : ℕ} (h : Reach al x y k) : y.length = x.length := by
  obtain ⟨π, -⟩ := h
  induction π with
  | nil => rfl
  | cons hs _ ih => rw [ih, hs.length_eq]

theorem HeadLegal.symm {p q : P} {t : List P} (h : HeadLegal al p q t) : HeadLegal al q p t :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩

theorem Step.symm {x y : List P} (h : Step al x y) : Step al y x := by
  induction h with
  | head hl => exact Step.head hl.symm
  | tail p _ ih => exact Step.tail p ih

theorem Reach.symm {x y : List P} {k : ℕ} (h : Reach al x y k) : Reach al y x k := by
  obtain ⟨π, rfl⟩ := h
  induction π with
  | nil => exact Reach.refl _
  | cons hs π ih =>
      simpa [Path.length] using ih.trans (Reach.single hs.symm)

theorem dist_le {x y : List P} {k : ℕ} (h : Reach al x y k) : dist al x y ≤ k :=
  Nat.sInf_le h

theorem reach_dist {x y : List P} {k : ℕ} (h : Reach al x y k) : Reach al x y (dist al x y) :=
  Nat.sInf_mem (show ({j | Reach al x y j} : Set ℕ).Nonempty from ⟨k, h⟩)

/-- A lower bound valid for every path is a lower bound for the distance. -/
theorem le_dist {x y : List P} {k L : ℕ} (h : Reach al x y k)
    (hL : ∀ j, Reach al x y j → L ≤ j) : L ≤ dist al x y :=
  hL _ (reach_dist h)

theorem dist_symm {x y : List P} : dist al x y = dist al y x := by
  unfold dist; congr 1; ext k; exact ⟨Reach.symm, Reach.symm⟩

theorem dist_triangle {x y z : List P} {a b : ℕ} (h₁ : Reach al x y a) (h₂ : Reach al y z b) :
    dist al x z ≤ dist al x y + dist al y z :=
  dist_le ((reach_dist h₁).trans (reach_dist h₂))

/-! ### Inversion of a step on `p :: t` -/

theorem Step.cons_inv {p r : P} {x w : List P} (h : Step al (p :: x) (r :: w)) :
    (HeadLegal al p r x ∧ w = x) ∨ (p = r ∧ Step al x w) := by
  cases h with
  | head hl => exact Or.inl ⟨hl, rfl⟩
  | tail _ hs => exact Or.inr ⟨rfl, hs⟩

theorem Step.nil_inv {y : List P} (h : Step al [] y) : False := by cases h

theorem Step.cons_left {p : P} {x y : List P} (h : Step al (p :: x) y) :
    ∃ r w, y = r :: w := by
  cases h with
  | head _ => exact ⟨_, _, rfl⟩
  | tail _ _ => exact ⟨_, _, rfl⟩

/-! ### Decomposition according to the moves of the largest disc -/

/-- `Itin x p y q k t`: a path of `k` moves from `p :: x` to `q :: y` in which the largest disc
moves `t` times, described by the segments of smaller-disc moves between its moves. -/
inductive Itin (al : ℕ → P → Prop) : List P → P → List P → P → ℕ → ℕ → Prop
  | stay {x y : List P} {p : P} {k : ℕ} : Reach al x y k → Itin al x p y p k 0
  | move {x z y : List P} {p r q : P} {k₁ k₂ t : ℕ} :
      Reach al x z k₁ → HeadLegal al p r z → Itin al z r y q k₂ t →
      Itin al x p y q (k₁ + 1 + k₂) (t + 1)

theorem Itin.prepend {x x' y : List P} {p q : P} {k t : ℕ} (hs : Step al x x')
    (h : Itin al x' p y q k t) : Itin al x p y q (k + 1) t := by
  cases h with
  | stay hr => exact Itin.stay (Reach.step hs hr)
  | move hr hl hi =>
      have := Itin.move (Reach.step hs hr) hl hi
      convert this using 1; omega

theorem path_itin [DecidableEq P] {u v : List P} (π : Path al u v) : ∀ (p q : P) (x y : List P),
    u = p :: x → v = q :: y → Itin al x p y q π.length π.topMoves.length := by
  induction π with
  | nil w =>
      intro p q x y hu hv
      subst hu; cases hv
      exact Itin.stay (Reach.refl _)
  | @cons u w v hs π ih =>
      intro p q x y hu hv
      subst hu
      obtain ⟨r, w', rfl⟩ := hs.cons_left
      have ih' := ih r q w' y rfl hv
      rcases hs.cons_inv with ⟨hl, rfl⟩ | ⟨rfl, hs'⟩
      · have hpr : p ≠ r := hl.1
        have := Itin.move (Reach.refl _) hl ih'
        simp only [Path.length, Path.topMoves, topMove, hpr, if_false, List.length_append,
          List.length_singleton]
        convert this using 1 <;> omega
      · have := Itin.prepend hs' ih'
        simpa [Path.length, Path.topMoves, topMove] using this

theorem Itin.toReach {x y : List P} {p q : P} {k t : ℕ} (h : Itin al x p y q k t) :
    Reach al (p :: x) (q :: y) k := by
  induction h with
  | stay hr => exact hr.lift _
  | move hr hl _ ih =>
      have := (hr.lift _).trans (Reach.step (Step.head hl) ih)
      convert this using 1; omega

/-- Deleting the moves of the largest disc (the case `S = {1, …, m}` of Lemma 2.3). -/
theorem Itin.delete {x y : List P} {p q : P} {k t : ℕ} (h : Itin al x p y q k t) :
    Reach al x y (k - t) ∧ t ≤ k ∧ (p ≠ q → 1 ≤ t) := by
  induction h with
  | stay hr => simpa using hr
  | move hr hl _ ih =>
      obtain ⟨h1, h2, -⟩ := ih
      refine ⟨?_, by omega, fun _ => by omega⟩
      have := hr.trans h1
      convert this using 1; omega

/-- Normal forms: the largest disc does not move, moves once, or moves twice through the third
allowed peg. -/
inductive Norm (al : ℕ → P → Prop) : List P → P → List P → P → ℕ → ℕ → Prop
  | stay {x y : List P} {p : P} {k : ℕ} : Reach al x y k → Norm al x p y p k 0
  | dir {x y z : List P} {p q : P} {k₁ k₂ : ℕ} : HeadLegal al p q z →
      Reach al x z k₁ → Reach al z y k₂ → Norm al x p y q (k₁ + 1 + k₂) 1
  | det {x y z₁ z₂ : List P} {p q : P} {k₁ k₂ k₃ : ℕ} (r : P) : HeadLegal al p r z₁ →
      HeadLegal al r q z₂ → p ≠ q → Reach al x z₁ k₁ → Reach al z₁ z₂ k₂ → Reach al z₂ y k₃ →
      Norm al x p y q (k₁ + k₂ + k₃ + 2) 2

theorem Norm.toReach {x y : List P} {p q : P} {k t : ℕ} (h : Norm al x p y q k t) :
    Reach al (p :: x) (q :: y) k := by
  cases h with
  | stay hr => exact hr.lift _
  | dir hl h1 h2 =>
      have := (h1.lift _).trans (Reach.step (Step.head hl) (h2.lift _))
      convert this using 1; omega
  | det _ hl1 hl2 _ h1 h2 h3 =>
      have := (h1.lift _).trans (Reach.step (Step.head hl1)
        ((h2.lift _).trans (Reach.step (Step.head hl2) (h3.lift _))))
      convert this using 1; omega

/-- Every disc has at most three allowed pegs. -/
def AtMostThree (al : ℕ → P → Prop) : Prop :=
  ∀ (L : ℕ) (a b c d : P), al L a → al L b → al L c → al L d →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False

/-- Loop removal (Proposition 3.1 of proof.md): any itinerary can be replaced by a normal form;
exactly the moves of the largest disc that are removed are saved. -/
theorem Itin.normalize (h3 : AtMostThree al) {x y : List P} {p q : P} {k t : ℕ}
    (h : Itin al x p y q k t) : ∃ k' t', Norm al x p y q k' t' ∧ k' + t = k + t' ∧ t' ≤ t := by
  induction h with
  | stay hr => exact ⟨_, 0, Norm.stay hr, rfl, le_rfl⟩
  | @move x z y p r q k₁ k₂ t hr hl hi ih =>
    obtain ⟨k₂', t', hn, he, htt⟩ := ih
    have hlz : z.length = x.length := hr.length_eq
    cases hn with
    | stay hr2 => exact ⟨_, 1, Norm.dir hl hr hr2, by omega, by omega⟩
    | dir hl2 ha hb =>
      by_cases hpq : p = q
      · subst hpq
        exact ⟨_, 0, Norm.stay ((hr.trans ha).trans hb), by omega, by omega⟩
      · exact ⟨_, 2, Norm.det r hl hl2 hpq hr ha hb, by omega, by omega⟩
    | det s hl2 hl3 hrq ha hb hc =>
      by_cases hpq : p = q
      · subst hpq
        exact ⟨_, 0, Norm.stay (((hr.trans ha).trans hb).trans hc), by omega, by omega⟩
      by_cases hps : p = s
      · subst hps
        exact ⟨_, 1, Norm.dir hl3 ((hr.trans ha).trans hb) hc, by omega, by omega⟩
      exfalso
      have e1 := ha.length_eq
      have e2 := hb.length_eq
      have alp := hl.2.1
      have alr := hl.2.2.1
      have als : al (z.length + 1) s := by have := hl2.2.2.1; rwa [e1] at this
      have alq : al (z.length + 1) q := by have := hl3.2.2.1; rwa [e2, e1] at this
      exact h3 _ p r s q alp alr als alq hl.1 hps hpq hl2.1 hrq hl3.1

theorem Norm.cases_ne {x y : List P} {p q : P} {k t : ℕ} (h : Norm al x p y q k t) (hpq : p ≠ q) :
    (∃ z k₁ k₂, HeadLegal al p q z ∧ Reach al x z k₁ ∧ Reach al z y k₂ ∧ k = k₁ + 1 + k₂) ∨
    (∃ r z₁ z₂ k₁ k₂ k₃, HeadLegal al p r z₁ ∧ HeadLegal al r q z₂ ∧ Reach al x z₁ k₁ ∧
      Reach al z₁ z₂ k₂ ∧ Reach al z₂ y k₃ ∧ k = k₁ + k₂ + k₃ + 2) := by
  cases h with
  | stay _ => exact absurd rfl hpq
  | dir hl h1 h2 => exact Or.inl ⟨_, _, _, hl, h1, h2, rfl⟩
  | det r hl1 hl2 _ h1 h2 h3 => exact Or.inr ⟨r, _, _, _, _, _, hl1, hl2, h1, h2, h3, rfl⟩

theorem Norm.two_inv {x y : List P} {p q : P} {k : ℕ} (h : Norm al x p y q k 2) :
    ∃ r z₁ z₂ k₁ k₂ k₃, HeadLegal al p r z₁ ∧ HeadLegal al r q z₂ ∧ Reach al x z₁ k₁ ∧
      Reach al z₁ z₂ k₂ ∧ Reach al z₂ y k₃ ∧ k = k₁ + k₂ + k₃ + 2 := by
  cases h with
  | det r hl1 hl2 _ h1 h2 h3 => exact ⟨r, _, _, _, _, _, hl1, hl2, h1, h2, h3, rfl⟩

theorem reach_norm [DecidableEq P] (h3 : AtMostThree al) {x y : List P} {p q : P} {k : ℕ}
    (h : Reach al (p :: x) (q :: y) k) : ∃ k' t, k' ≤ k ∧ Norm al x p y q k' t := by
  obtain ⟨π, rfl⟩ := h
  obtain ⟨k', t', hn, he, ht⟩ := (path_itin π p q x y rfl rfl).normalize h3
  exact ⟨k', t', by omega, hn⟩

/-- Deleting the moves of the largest disc from any path. -/
theorem reach_cons_delete [DecidableEq P] {x y : List P} {p q : P} {k : ℕ}
    (h : Reach al (p :: x) (q :: y) k) :
    ∃ j, Reach al x y j ∧ j + (if p = q then 0 else 1) ≤ k := by
  obtain ⟨π, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := (path_itin π p q x y rfl rfl).delete
  refine ⟨_, h1, ?_⟩
  split_ifs with hpq
  · omega
  · have := h3 hpq; omega

theorem topMoves_eq [DecidableEq P] {u v : List P} (π : Path al u v) : ∀ (p q : P) (x y : List P),
    u = p :: x → v = q :: y →
    (π.topMoves = [] → p = q) ∧ (∀ e, π.topMoves = [e] → e = (p, q)) := by
  induction π with
  | nil w =>
      intro p q x y hu hv
      subst hu; cases hv
      exact ⟨fun _ => rfl, fun e h => by simp [Path.topMoves] at h⟩
  | @cons u w v hs π ih =>
      intro p q x y hu hv
      subst hu
      obtain ⟨r, w', rfl⟩ := hs.cons_left
      obtain ⟨ih1, ih2⟩ := ih r q w' y rfl hv
      by_cases hpr : p = r
      · subst hpr
        simp only [Path.topMoves, topMove, if_true, List.nil_append]
        exact ⟨ih1, ih2⟩
      · simp only [Path.topMoves, topMove, hpr, if_false, List.singleton_append]
        refine ⟨fun h => by simp at h, fun e h => ?_⟩
        simp only [List.cons.injEq] at h
        rw [← h.1, ih1 h.2]

/-- **Proposition 3.1 of proof.md** (the largest disc on a geodesic): along a shortest path from
`p :: x` to `q :: y`, the largest disc moves at most twice, and not at all if `p = q`. -/
theorem geodesic_top_moves [DecidableEq P] (h3 : AtMostThree al) {x y : List P} {p q : P}
    (π : Path al (p :: x) (q :: y)) (hopt : π.length = dist al (p :: x) (q :: y)) :
    π.topMoves.length ≤ 2 ∧ (p = q → π.topMoves = []) := by
  obtain ⟨k', t', hn, he, ht⟩ := (path_itin π p q x y rfl rfl).normalize h3
  have hd := dist_le hn.toReach
  have htt : π.topMoves.length = t' := by omega
  cases hn with
  | stay _ => exact ⟨by omega, fun _ => List.eq_nil_of_length_eq_zero htt⟩
  | dir hl _ _ => exact ⟨by omega, fun h => absurd h hl.1⟩
  | det _ _ _ hpq _ _ _ => exact ⟨by omega, fun h => absurd h hpq⟩

/-- If no shortest path of the two-move form exists, every shortest path moves the largest disc
exactly once, from `p` to `q` (Corollary 3.5 of proof.md). -/
theorem geodesic_single [DecidableEq P] (h3 : AtMostThree al) {x y : List P} {p q : P}
    (hpq : p ≠ q) (hdet : ∀ K, Norm al x p y q K 2 → dist al (p :: x) (q :: y) < K)
    (π : Path al (p :: x) (q :: y)) (hopt : π.length = dist al (p :: x) (q :: y)) :
    π.topMoves = [(p, q)] := by
  obtain ⟨k', t', hn, he, ht⟩ := (path_itin π p q x y rfl rfl).normalize h3
  have hd := dist_le hn.toReach
  have htt : π.topMoves.length = t' := by omega
  have hk : k' = π.length := by omega
  obtain ⟨-, h2⟩ := topMoves_eq π p q x y rfl rfl
  cases hn with
  | stay _ => exact absurd rfl hpq
  | dir _ _ _ =>
      obtain ⟨e, he⟩ := List.length_eq_one_iff.mp htt
      rw [he, h2 e he]
  | det r hl1 hl2 hpq' h1 h2' h3' =>
      have := hdet _ (Norm.det r hl1 hl2 hpq' h1 h2' h3')
      omega

/-! ### Valid states (every disc on an allowed peg) -/

def Valid (al : ℕ → P → Prop) : List P → Prop
  | [] => True
  | p :: t => al (t.length + 1) p ∧ Valid al t

theorem Step.valid {x y : List P} (h : Step al x y) (hv : Valid al x) : Valid al y := by
  induction h with
  | head hl => exact ⟨hl.2.2.1, hv.2⟩
  | tail p hs ih => exact ⟨by rw [hs.length_eq]; exact hv.1, ih hv.2⟩

theorem Reach.valid {x y : List P} {k : ℕ} (h : Reach al x y k) (hv : Valid al x) : Valid al y := by
  obtain ⟨π, -⟩ := h
  induction π with
  | nil => exact hv
  | cons hs _ ih => exact ih (hs.valid hv)

/-! ### Peg maps (automorphisms) -/

theorem Step.map {Q : Type} {al' : ℕ → Q → Prop} (f : P → Q) (hf : Function.Injective f)
    (hal : ∀ L p, al L p → al' L (f p)) {x y : List P} (h : Step al x y) :
    Step al' (x.map f) (y.map f) := by
  induction h with
  | @head p q t hl =>
      refine Step.head ⟨fun e => hl.1 (hf e), ?_, ?_, ?_, ?_⟩
      · simpa using hal _ _ hl.2.1
      · simpa using hal _ _ hl.2.2.1
      · simpa [List.mem_map, hf.eq_iff] using hl.2.2.2.1
      · simpa [List.mem_map, hf.eq_iff] using hl.2.2.2.2
  | tail p _ ih => exact Step.tail (f p) ih

theorem Reach.map {Q : Type} {al' : ℕ → Q → Prop} (f : P → Q) (hf : Function.Injective f)
    (hal : ∀ L p, al L p → al' L (f p)) {x y : List P} {k : ℕ} (h : Reach al x y k) :
    Reach al' (x.map f) (y.map f) k := by
  obtain ⟨π, rfl⟩ := h
  induction π with
  | nil => exact Reach.refl _
  | cons hs _ ih => exact Reach.step (hs.map f hf hal) ih

end Generic

/-! ## The classical three-peg puzzle (pegs `0, 1, 2`, no restriction) -/

/-- No restriction: the classical three-peg Tower of Hanoi. -/
def al3 : ℕ → Fin 3 → Prop := fun _ _ => True

/-- Classical three-peg distance. -/
noncomputable abbrev d3 (u v : List (Fin 3)) : ℕ := dist al3 u v

/-! ## Class projection (Lemma 2.3 with `S` a parity class, and (2.1)) -/

section Proj
variable {P : Type} (cl : ℕ → Prop) [DecidablePred cl] (φ : P → Fin 3)

/-- Keep the discs whose label satisfies `cl`, and read their pegs through `φ`. -/
def proj : List P → List (Fin 3)
  | [] => []
  | p :: t => if cl (t.length + 1) then φ p :: proj t else proj t

variable {cl φ} {al : ℕ → P → Prop}

theorem mem_proj {a : Fin 3} : ∀ {t : List P}, Valid al t → a ∈ proj cl φ t →
    ∃ L r, cl L ∧ al L r ∧ r ∈ t ∧ φ r = a
  | [], _, h => by simp [proj] at h
  | p :: t, hv, h => by
      unfold proj at h
      split_ifs at h with hc
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨_, p, hc, hv.1, List.mem_cons_self .., rfl⟩
        · obtain ⟨L, r, h1, h2, h3, h4⟩ := mem_proj hv.2 h
          exact ⟨L, r, h1, h2, List.mem_cons_of_mem _ h3, h4⟩
      · obtain ⟨L, r, h1, h2, h3, h4⟩ := mem_proj hv.2 h
        exact ⟨L, r, h1, h2, List.mem_cons_of_mem _ h3, h4⟩

/-- `φ` is injective on the pegs allowed for the discs of the class. -/
def ClassInj (cl : ℕ → Prop) (φ : P → Fin 3) (al : ℕ → P → Prop) : Prop :=
  ∀ L L' a b, cl L → cl L' → al L a → al L' b → φ a = φ b → a = b

theorem proj_length_congr {t t' : List P} (h : t'.length = t.length) (p : P) :
    proj cl φ (p :: t') = (if cl (t.length + 1) then φ p :: proj cl φ t' else proj cl φ t') := by
  simp [proj, h]

/-- One move changes the projection to at most one class, by a legal three-peg move. -/
theorem Step.proj2 (hi : ClassInj cl φ al) (hi' : ClassInj (fun L => ¬ cl L) φ al)
    {x y : List P} (h : Step al x y) (hv : Valid al x) :
    (Step al3 (proj cl φ x) (proj cl φ y) ∧ proj (fun L => ¬ cl L) φ x = proj (fun L => ¬ cl L) φ y) ∨
    (proj cl φ x = proj cl φ y ∧ Step al3 (proj (fun L => ¬ cl L) φ x) (proj (fun L => ¬ cl L) φ y)) := by
  induction h with
  | @head p q t hl =>
      have key : ∀ (c : ℕ → Prop) [DecidablePred c], ClassInj c φ al → c (t.length + 1) →
          HeadLegal al3 (φ p) (φ q) (proj c φ t) := by
        intro c _ hc hct
        refine ⟨fun e => hl.1 (hc _ _ _ _ hct hct hl.2.1 hl.2.2.1 e), trivial, trivial, ?_, ?_⟩
        · intro hm
          obtain ⟨L, r, h1, h2, h3, h4⟩ := mem_proj hv.2 hm
          exact hl.2.2.2.1 (hc _ _ _ _ hct h1 hl.2.1 h2 h4.symm ▸ h3)
        · intro hm
          obtain ⟨L, r, h1, h2, h3, h4⟩ := mem_proj hv.2 hm
          exact hl.2.2.2.2 (hc _ _ _ _ hct h1 hl.2.2.1 h2 h4.symm ▸ h3)
      by_cases hc : cl (t.length + 1)
      · left
        refine ⟨?_, by simp [proj, hc]⟩
        simp only [proj, hc, if_true]
        exact Step.head (key cl hi hc)
      · right
        refine ⟨by simp [proj, hc], ?_⟩
        simp only [proj, hc, if_false, not_false_eq_true, if_true]
        exact Step.head (key _ hi' hc)
  | @tail p t t' hs ih =>
      have hl : t'.length = t.length := hs.length_eq
      rw [proj_length_congr hl, proj_length_congr hl]
      simp only [proj]
      rcases ih hv.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hc : cl (t.length + 1)
        · left; simp only [hc, if_true, not_true_eq_false, if_false]; exact ⟨Step.tail _ h1, h2⟩
        · left; simp only [hc, if_false, not_false_eq_true, if_true]; exact ⟨h1, by rw [h2]⟩
      · by_cases hc : cl (t.length + 1)
        · right; simp only [hc, if_true, not_true_eq_false, if_false]; exact ⟨by rw [h1], h2⟩
        · right; simp only [hc, if_false, not_false_eq_true, if_true]; exact ⟨h1, Step.tail _ h2⟩

/-- Class projection of a path ((2.1) of proof.md): the moves split into moves of the two classes,
each forming a legal three-peg path of the projected states. -/
theorem Reach.proj2 (hi : ClassInj cl φ al) (hi' : ClassInj (fun L => ¬ cl L) φ al)
    {x y : List P} {k : ℕ} (h : Reach al x y k) (hv : Valid al x) :
    ∃ k₁ k₂, k₁ + k₂ = k ∧ Reach al3 (proj cl φ x) (proj cl φ y) k₁ ∧
      Reach al3 (proj (fun L => ¬ cl L) φ x) (proj (fun L => ¬ cl L) φ y) k₂ := by
  obtain ⟨π, rfl⟩ := h
  induction π with
  | nil => exact ⟨0, 0, rfl, Reach.refl _, Reach.refl _⟩
  | cons hs π ih =>
      obtain ⟨k₁, k₂, he, h1, h2⟩ := ih (hs.valid hv)
      rcases hs.proj2 hi hi' hv with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · exact ⟨k₁ + 1, k₂, by simp [Path.length]; omega, Reach.step s1 h1, by rw [s2]; exact h2⟩
      · exact ⟨k₁, k₂ + 1, by simp [Path.length]; omega, by rw [s1]; exact h1, Reach.step s2 h2⟩

end Proj

end Mehiri
