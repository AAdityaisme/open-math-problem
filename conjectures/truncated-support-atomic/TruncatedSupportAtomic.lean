-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
Atomic weights in Truncated Support (Dargad, Larsson, arXiv 2607.27989, Conjecture "Atomic Weight of TS").
Part 1: finite partizan games, their ordered group of values, nimbers and multiples of up.
Part 2: equivalence under far star, exactly as defined in the paper, and a sufficient test for it.
Part 3: the game TS and the theorems.
-/

namespace TruncatedSupport

/-- A finite partizan game: finitely many Left options and finitely many Right options. -/
inductive PG : Type
  | mk (m n : ℕ) (L : Fin m → PG) (R : Fin n → PG) : PG

namespace PG

/-- `x` is a Left option of `g`. -/
def IsL (x : PG) : PG → Prop
  | mk _ _ L _ => ∃ i, L i = x

/-- `x` is a Right option of `g`. -/
def IsR (x : PG) : PG → Prop
  | mk _ _ _ R => ∃ j, R j = x

/-- Height of the game tree. -/
def birthday : PG → ℕ
  | mk _ _ L R =>
    max (Finset.univ.sup fun i => birthday (L i) + 1) (Finset.univ.sup fun j => birthday (R j) + 1)

/-- `wins g true`: Left wins `g` moving first; `wins g false`: Right wins `g` moving first
(normal play: a player who cannot move loses). -/
def wins : PG → Bool → Prop
  | mk _ _ L R, p =>
    match p with
    | true => ∃ i, ¬ wins (L i) false
    | false => ∃ j, ¬ wins (R j) true

/-- The outcome class: who wins when Left starts, who wins when Right starts. -/
def outcome (g : PG) : Prop × Prop := (wins g true, wins g false)

/-- Disjunctive sum, with the left summand's options already summed. -/
def addAux (m n : ℕ) (aL : Fin m → PG → PG) (aR : Fin n → PG → PG) : PG → PG
  | mk m' n' L' R' =>
    mk (m + m') (n + n')
      (Fin.addCases (fun i => aL i (mk m' n' L' R')) (fun i => addAux m n aL aR (L' i)))
      (Fin.addCases (fun j => aR j (mk m' n' L' R')) (fun j => addAux m n aL aR (R' j)))

/-- Disjunctive sum. -/
def add : PG → PG → PG
  | mk m n L R => addAux m n (fun i => add (L i)) (fun j => add (R j))

/-- The negative of a game. -/
def neg : PG → PG
  | mk m n L R => mk n m (fun j => neg (R j)) (fun i => neg (L i))

/-- The game with no options. -/
def zero : PG := mk 0 0 Fin.elim0 Fin.elim0

/-- The nimber `*n`. -/
def star (n : ℕ) : PG := mk n n (fun i => star i) (fun i => star i)
termination_by n
decreasing_by all_goals exact i.2

/-- `up = {0 | *}`. -/
def up : PG := mk 1 1 (fun _ => zero) (fun _ => star 1)

/-- `down = {* | 0}`. -/
def down : PG := mk 1 1 (fun _ => star 1) (fun _ => zero)

/-- The disjunctive sum of `k` copies of `g`. -/
def copies (g : PG) : ℕ → PG
  | 0 => zero
  | k + 1 => add (copies g k) g

/-- `w · up` for an integer `w`: `w` copies of up, or `|w|` copies of down. -/
def mulUp : ℤ → PG
  | Int.ofNat k => copies up k
  | Int.negSucc k => copies down (k + 1)

/-- Equivalence under far star: for every game `X`, adding a nimber `*N` of birthday larger than that
of the games it is added to gives `G + X` and `H + X` the same outcome. -/
def FarEq (G H : PG) : Prop :=
  ∀ X : PG, ∀ N : ℕ, birthday (add G X) < birthday (star N) → birthday (add H X) < birthday (star N) →
    outcome (add (add G X) (star N)) = outcome (add (add H X) (star N))

/-- `G` has integer atomic weight `w`. -/
def HasAtomicWeight (G : PG) (w : ℤ) : Prop := FarEq G (mulUp w)

/-! ### Options and induction -/

theorem ind {P : PG → Prop}
    (h : ∀ g, (∀ x, IsL x g → P x) → (∀ x, IsR x g → P x) → P g) : ∀ g, P g
  | mk m n L R => h _ (by rintro x ⟨i, rfl⟩; exact ind h (L i)) (by rintro x ⟨i, rfl⟩; exact ind h (R i))

theorem birthday_L {x g : PG} (h : IsL x g) : birthday x < birthday g := by
  cases g with | mk m n L R =>
  obtain ⟨i, rfl⟩ := h
  have := Finset.le_sup (f := fun i => birthday (L i) + 1) (Finset.mem_univ i)
  simp only [birthday]; exact lt_max_of_lt_left (by simpa using this)

theorem birthday_R {x g : PG} (h : IsR x g) : birthday x < birthday g := by
  cases g with | mk m n L R =>
  obtain ⟨i, rfl⟩ := h
  have := Finset.le_sup (f := fun i => birthday (R i) + 1) (Finset.mem_univ i)
  simp only [birthday]; exact lt_max_of_lt_right (by simpa using this)

theorem birthday_le {g : PG} {k : ℕ} (h1 : ∀ x, IsL x g → birthday x < k)
    (h2 : ∀ x, IsR x g → birthday x < k) : birthday g ≤ k := by
  cases g with | mk m n L R =>
  simp only [birthday]
  exact max_le (Finset.sup_le fun i _ => h1 _ ⟨i, rfl⟩) (Finset.sup_le fun i _ => h2 _ ⟨i, rfl⟩)

theorem wins_true {g : PG} : wins g true ↔ ∃ x, IsL x g ∧ ¬ wins x false := by
  cases g; simp [wins, IsL]

theorem wins_false {g : PG} : wins g false ↔ ∃ x, IsR x g ∧ ¬ wins x true := by
  cases g; simp [wins, IsR]

theorem isL_add {x g h : PG} :
    IsL x (add g h) ↔ (∃ y, IsL y g ∧ x = add y h) ∨ (∃ y, IsL y h ∧ x = add g y) := by
  cases g with | mk m n L R =>
  cases h with | mk m' n' L' R' =>
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => left; exact ⟨L i, ⟨i, rfl⟩, by rw [← hi]; simp⟩
    | right i => right; exact ⟨L' i, ⟨i, rfl⟩, by rw [← hi]; simp [add]⟩
  · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · exact ⟨Fin.castAdd _ i, by simp⟩
    · exact ⟨Fin.natAdd _ i, by simp [add]⟩

theorem isR_add {x g h : PG} :
    IsR x (add g h) ↔ (∃ y, IsR y g ∧ x = add y h) ∨ (∃ y, IsR y h ∧ x = add g y) := by
  cases g with | mk m n L R =>
  cases h with | mk m' n' L' R' =>
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => left; exact ⟨R i, ⟨i, rfl⟩, by rw [← hi]; simp⟩
    | right i => right; exact ⟨R' i, ⟨i, rfl⟩, by rw [← hi]; simp [add]⟩
  · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · exact ⟨Fin.castAdd _ i, by simp⟩
    · exact ⟨Fin.natAdd _ i, by simp [add]⟩

theorem isL_neg {x g : PG} : IsL x (neg g) ↔ ∃ y, IsR y g ∧ x = neg y := by
  cases g; simp [neg, IsL, IsR, eq_comm]

theorem isR_neg {x g : PG} : IsR x (neg g) ↔ ∃ y, IsL y g ∧ x = neg y := by
  cases g; simp [neg, IsL, IsR, eq_comm]

theorem not_isL_zero {x : PG} : ¬ IsL x zero := by rintro ⟨i, _⟩; exact i.elim0
theorem not_isR_zero {x : PG} : ¬ IsR x zero := by rintro ⟨i, _⟩; exact i.elim0

theorem isL_star {x : PG} {n : ℕ} : IsL x (star n) ↔ ∃ i < n, x = star i := by
  rw [star]
  exact ⟨by rintro ⟨i, rfl⟩; exact ⟨i, i.2, rfl⟩, by rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩⟩

theorem isR_star {x : PG} {n : ℕ} : IsR x (star n) ↔ ∃ i < n, x = star i := by
  rw [star]
  exact ⟨by rintro ⟨i, rfl⟩; exact ⟨i, i.2, rfl⟩, by rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩⟩

theorem isL_up {x : PG} : IsL x up ↔ x = zero := by simp [up, IsL, eq_comm]
theorem isR_up {x : PG} : IsR x up ↔ x = star 1 := by simp [up, IsR, eq_comm]
theorem isL_down {x : PG} : IsL x down ↔ x = star 1 := by simp [down, IsL, eq_comm]
theorem isR_down {x : PG} : IsR x down ↔ x = zero := by simp [down, IsR, eq_comm]

theorem birthday_star (n : ℕ) : birthday (star n) = n := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  apply le_antisymm
  · apply birthday_le <;> intro x hx
    · obtain ⟨i, hi, rfl⟩ := isL_star.1 hx; rw [ih i hi]; exact hi
    · obtain ⟨i, hi, rfl⟩ := isR_star.1 hx; rw [ih i hi]; exact hi
  · rcases n with _ | n
    · exact Nat.zero_le _
    · have := birthday_L (isL_star.2 ⟨n, Nat.lt_succ_self n, rfl⟩)
      rw [ih n (Nat.lt_succ_self n)] at this; exact this

/-! ### Conway's order and the group of values -/

/-- Conway's order. -/
def le (g h : PG) : Prop :=
  (∀ x, (hx : IsL x g) → ¬ le h x) ∧ (∀ y, (hy : IsR y h) → ¬ le y g)
termination_by birthday g + birthday h
decreasing_by
  · have := birthday_L hx; omega
  · have := birthday_R hy; omega

theorem le_def {g h : PG} : le g h ↔ (∀ x, IsL x g → ¬ le h x) ∧ (∀ y, IsR y h → ¬ le y g) := by
  rw [le]

theorem not_le_def {g h : PG} : ¬ le g h ↔ (∃ x, IsL x g ∧ le h x) ∨ (∃ y, IsR y h ∧ le y g) := by
  rw [le_def, not_and_or]; push Not; exact Iff.rfl

theorem le_refl (g : PG) : le g g := by
  induction g using ind with | _ g h1 h2 =>
  rw [le_def]
  exact ⟨fun x hx h => (le_def.1 h).1 x hx (h1 x hx), fun y hy h => (le_def.1 h).2 y hy (h2 y hy)⟩

theorem not_le_L {x g : PG} (h : IsL x g) : ¬ le g x := (le_def.1 (le_refl g)).1 x h
theorem not_le_R {x g : PG} (h : IsR x g) : ¬ le x g := (le_def.1 (le_refl g)).2 x h

theorem le_trans' (n : ℕ) : ∀ x y z : PG, birthday x + birthday y + birthday z = n →
    le x y → le y z → le x z := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro x y z hn hxy hyz
  rw [le_def]
  refine ⟨fun x' hx' h => ?_, fun z' hz' h => ?_⟩
  · have hb := birthday_L hx'
    exact (le_def.1 hxy).1 x' hx' (ih _ (by omega) y z x' rfl hyz h)
  · have hb := birthday_R hz'
    exact (le_def.1 hyz).2 z' hz' (ih _ (by omega) z' x y rfl h hxy)

theorem le_trans {x y z : PG} (h1 : le x y) (h2 : le y z) : le x z := le_trans' _ x y z rfl h1 h2

theorem add_comm_le (x y : PG) : le (add x y) (add y x) := by
  induction x using ind generalizing y with | _ x hx1 hx2 =>
  induction y using ind with | _ y hy1 hy2 =>
  rw [le_def]
  constructor
  · intro z hz h
    rcases isL_add.1 hz with ⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩
    · exact (le_def.1 h).1 _ (isL_add.2 (.inr ⟨x', hx', rfl⟩)) (hx1 x' hx' y)
    · exact (le_def.1 h).1 _ (isL_add.2 (.inl ⟨y', hy', rfl⟩)) (hy1 y' hy')
  · intro z hz h
    rcases isR_add.1 hz with ⟨y', hy', rfl⟩ | ⟨x', hx', rfl⟩
    · exact (le_def.1 h).2 _ (isR_add.2 (.inr ⟨y', hy', rfl⟩)) (hy2 y' hy')
    · exact (le_def.1 h).2 _ (isR_add.2 (.inl ⟨x', hx', rfl⟩)) (hx2 x' hx' y)

theorem add_assoc_le (x y z : PG) :
    le (add (add x y) z) (add x (add y z)) ∧ le (add x (add y z)) (add (add x y) z) := by
  induction x using ind generalizing y z with | _ x hx1 hx2 =>
  induction y using ind generalizing z with | _ y hy1 hy2 =>
  induction z using ind with | _ z hz1 hz2 =>
  have L1 : ∀ x', IsL x' x → IsL (add x' (add y z)) (add x (add y z)) :=
    fun x' h => isL_add.2 (.inl ⟨x', h, rfl⟩)
  have L2 : ∀ y', IsL y' y → IsL (add x (add y' z)) (add x (add y z)) :=
    fun y' h => isL_add.2 (.inr ⟨_, isL_add.2 (.inl ⟨y', h, rfl⟩), rfl⟩)
  have L3 : ∀ z', IsL z' z → IsL (add x (add y z')) (add x (add y z)) :=
    fun z' h => isL_add.2 (.inr ⟨_, isL_add.2 (.inr ⟨z', h, rfl⟩), rfl⟩)
  have M1 : ∀ x', IsL x' x → IsL (add (add x' y) z) (add (add x y) z) :=
    fun x' h => isL_add.2 (.inl ⟨_, isL_add.2 (.inl ⟨x', h, rfl⟩), rfl⟩)
  have M2 : ∀ y', IsL y' y → IsL (add (add x y') z) (add (add x y) z) :=
    fun y' h => isL_add.2 (.inl ⟨_, isL_add.2 (.inr ⟨y', h, rfl⟩), rfl⟩)
  have M3 : ∀ z', IsL z' z → IsL (add (add x y) z') (add (add x y) z) :=
    fun z' h => isL_add.2 (.inr ⟨z', h, rfl⟩)
  have L1' : ∀ x', IsR x' x → IsR (add x' (add y z)) (add x (add y z)) :=
    fun x' h => isR_add.2 (.inl ⟨x', h, rfl⟩)
  have L2' : ∀ y', IsR y' y → IsR (add x (add y' z)) (add x (add y z)) :=
    fun y' h => isR_add.2 (.inr ⟨_, isR_add.2 (.inl ⟨y', h, rfl⟩), rfl⟩)
  have L3' : ∀ z', IsR z' z → IsR (add x (add y z')) (add x (add y z)) :=
    fun z' h => isR_add.2 (.inr ⟨_, isR_add.2 (.inr ⟨z', h, rfl⟩), rfl⟩)
  have M1' : ∀ x', IsR x' x → IsR (add (add x' y) z) (add (add x y) z) :=
    fun x' h => isR_add.2 (.inl ⟨_, isR_add.2 (.inl ⟨x', h, rfl⟩), rfl⟩)
  have M2' : ∀ y', IsR y' y → IsR (add (add x y') z) (add (add x y) z) :=
    fun y' h => isR_add.2 (.inl ⟨_, isR_add.2 (.inr ⟨y', h, rfl⟩), rfl⟩)
  have M3' : ∀ z', IsR z' z → IsR (add (add x y) z') (add (add x y) z) :=
    fun z' h => isR_add.2 (.inr ⟨z', h, rfl⟩)
  constructor <;> rw [le_def] <;> constructor
  · intro w hw h
    rcases isL_add.1 hw with ⟨v, hv, rfl⟩ | ⟨z', hz', rfl⟩
    · rcases isL_add.1 hv with ⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩
      · exact not_le_L (L1 x' hx') (le_trans h (hx1 x' hx' y z).1)
      · exact not_le_L (L2 y' hy') (le_trans h (hy1 y' hy' z).1)
    · exact not_le_L (L3 z' hz') (le_trans h (hz1 z' hz').1)
  · intro w hw h
    rcases isR_add.1 hw with ⟨x', hx', rfl⟩ | ⟨v, hv, rfl⟩
    · exact not_le_R (M1' x' hx') (le_trans (hx2 x' hx' y z).1 h)
    · rcases isR_add.1 hv with ⟨y', hy', rfl⟩ | ⟨z', hz', rfl⟩
      · exact not_le_R (M2' y' hy') (le_trans (hy2 y' hy' z).1 h)
      · exact not_le_R (M3' z' hz') (le_trans (hz2 z' hz').1 h)
  · intro w hw h
    rcases isL_add.1 hw with ⟨x', hx', rfl⟩ | ⟨v, hv, rfl⟩
    · exact not_le_L (M1 x' hx') (le_trans h (hx1 x' hx' y z).2)
    · rcases isL_add.1 hv with ⟨y', hy', rfl⟩ | ⟨z', hz', rfl⟩
      · exact not_le_L (M2 y' hy') (le_trans h (hy1 y' hy' z).2)
      · exact not_le_L (M3 z' hz') (le_trans h (hz1 z' hz').2)
  · intro w hw h
    rcases isR_add.1 hw with ⟨v, hv, rfl⟩ | ⟨z', hz', rfl⟩
    · rcases isR_add.1 hv with ⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩
      · exact not_le_R (L1' x' hx') (le_trans (hx2 x' hx' y z).2 h)
      · exact not_le_R (L2' y' hy') (le_trans (hy2 y' hy' z).2 h)
    · exact not_le_R (L3' z' hz') (le_trans (hz2 z' hz').2 h)

theorem add_zero_le (x : PG) : le (add x zero) x ∧ le x (add x zero) := by
  induction x using ind with | _ x h1 h2 =>
  constructor <;> rw [le_def] <;> constructor
  · intro w hw h
    rcases isL_add.1 hw with ⟨x', hx', rfl⟩ | ⟨z, hz, _⟩
    · exact not_le_L hx' (le_trans h (h1 x' hx').1)
    · exact not_isL_zero hz
  · intro w hw h
    exact not_le_R (isR_add.2 (.inl ⟨w, hw, rfl⟩)) (le_trans (h2 w hw).1 h)
  · intro w hw h
    exact not_le_L (isL_add.2 (.inl ⟨w, hw, rfl⟩)) (le_trans h (h1 w hw).2)
  · intro w hw h
    rcases isR_add.1 hw with ⟨x', hx', rfl⟩ | ⟨z, hz, _⟩
    · exact not_le_R hx' (le_trans (h2 x' hx').2 h)
    · exact not_isR_zero hz

theorem add_le_add_right' (n : ℕ) : ∀ x y z : PG, birthday x + birthday y + birthday z = n →
    le x y → le (add x z) (add y z) := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro x y z hn hxy
  rw [le_def]
  constructor
  · intro w hw h
    rcases isL_add.1 hw with ⟨x', hx', rfl⟩ | ⟨z', hz', rfl⟩
    · have b1 := birthday_L hx'
      rcases not_le_def.1 ((le_def.1 hxy).1 x' hx') with ⟨y', hy', hh⟩ | ⟨v, hv, hh⟩
      · have b2 := birthday_L hy'
        exact (le_def.1 h).1 _ (isL_add.2 (.inl ⟨y', hy', rfl⟩)) (ih _ (by omega) x' y' z rfl hh)
      · have b2 := birthday_R hv
        exact (le_def.1 h).2 _ (isR_add.2 (.inl ⟨v, hv, rfl⟩)) (ih _ (by omega) v y z rfl hh)
    · have b1 := birthday_L hz'
      exact (le_def.1 h).1 _ (isL_add.2 (.inr ⟨z', hz', rfl⟩)) (ih _ (by omega) x y z' rfl hxy)
  · intro w hw h
    rcases isR_add.1 hw with ⟨y', hy', rfl⟩ | ⟨z', hz', rfl⟩
    · have b1 := birthday_R hy'
      rcases not_le_def.1 ((le_def.1 hxy).2 y' hy') with ⟨v, hv, hh⟩ | ⟨x', hx', hh⟩
      · have b2 := birthday_L hv
        exact (le_def.1 h).1 _ (isL_add.2 (.inl ⟨v, hv, rfl⟩)) (ih _ (by omega) x v z rfl hh)
      · have b2 := birthday_R hx'
        exact (le_def.1 h).2 _ (isR_add.2 (.inl ⟨x', hx', rfl⟩)) (ih _ (by omega) x' y' z rfl hh)
    · have b1 := birthday_R hz'
      exact (le_def.1 h).2 _ (isR_add.2 (.inr ⟨z', hz', rfl⟩)) (ih _ (by omega) x y z' rfl hxy)

theorem neg_le_neg' (n : ℕ) : ∀ x y : PG, birthday x + birthday y = n → le x y →
    le (neg y) (neg x) := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro x y hn hxy
  rw [le_def]
  constructor
  · intro w hw h
    obtain ⟨y', hy', rfl⟩ := isL_neg.1 hw
    have b1 := birthday_R hy'
    rcases not_le_def.1 ((le_def.1 hxy).2 y' hy') with ⟨v, hv, hh⟩ | ⟨x', hx', hh⟩
    · have b2 := birthday_L hv
      exact (le_def.1 h).2 _ (isR_neg.2 ⟨v, hv, rfl⟩) (ih _ (by omega) x v rfl hh)
    · have b2 := birthday_R hx'
      exact (le_def.1 h).1 _ (isL_neg.2 ⟨x', hx', rfl⟩) (ih _ (by omega) x' y' rfl hh)
  · intro w hw h
    obtain ⟨x', hx', rfl⟩ := isR_neg.1 hw
    have b1 := birthday_L hx'
    rcases not_le_def.1 ((le_def.1 hxy).1 x' hx') with ⟨y', hy', hh⟩ | ⟨v, hv, hh⟩
    · have b2 := birthday_L hy'
      exact (le_def.1 h).2 _ (isR_neg.2 ⟨y', hy', rfl⟩) (ih _ (by omega) x' y' rfl hh)
    · have b2 := birthday_R hv
      exact (le_def.1 h).1 _ (isL_neg.2 ⟨v, hv, rfl⟩) (ih _ (by omega) v y rfl hh)

theorem neg_add_le (x : PG) : le (add (neg x) x) zero ∧ le zero (add (neg x) x) := by
  induction x using ind with | _ x h1 h2 =>
  constructor <;> rw [le_def]
  · refine ⟨fun w hw h => ?_, fun w hw => absurd hw not_isR_zero⟩
    rcases isL_add.1 hw with ⟨v, hv, rfl⟩ | ⟨x', hx', rfl⟩
    · obtain ⟨x', hx', rfl⟩ := isL_neg.1 hv
      exact (le_def.1 h).2 _ (isR_add.2 (.inr ⟨x', hx', rfl⟩)) (h2 x' hx').1
    · exact (le_def.1 h).2 _ (isR_add.2 (.inl ⟨_, isR_neg.2 ⟨x', hx', rfl⟩, rfl⟩)) (h1 x' hx').1
  · refine ⟨fun w hw => absurd hw not_isL_zero, fun w hw h => ?_⟩
    rcases isR_add.1 hw with ⟨v, hv, rfl⟩ | ⟨x', hx', rfl⟩
    · obtain ⟨x', hx', rfl⟩ := isR_neg.1 hv
      exact (le_def.1 h).1 _ (isL_add.2 (.inr ⟨x', hx', rfl⟩)) (h1 x' hx').2
    · exact (le_def.1 h).1 _ (isL_add.2 (.inl ⟨_, isL_neg.2 ⟨x', hx', rfl⟩, rfl⟩)) (h2 x' hx').2

theorem le_zero_iff {g : PG} : le g zero ↔ ∀ x, IsL x g → ¬ le zero x := by
  rw [le_def]; exact ⟨fun h => h.1, fun h => ⟨h, fun y hy => absurd hy not_isR_zero⟩⟩

theorem zero_le_iff {g : PG} : le zero g ↔ ∀ x, IsR x g → ¬ le x zero := by
  rw [le_def]; exact ⟨fun h => h.2, fun h => ⟨fun y hy => absurd hy not_isL_zero, h⟩⟩

theorem wins_iff (g : PG) : (wins g true ↔ ¬ le g zero) ∧ (wins g false ↔ ¬ le zero g) := by
  induction g using ind with | _ g h1 h2 =>
  rw [wins_true, wins_false, le_zero_iff, zero_le_iff]
  push Not
  constructor
  · exact exists_congr fun x => and_congr_right fun hx => by rw [(h1 x hx).2, not_not]
  · exact exists_congr fun x => and_congr_right fun hx => by rw [(h2 x hx).1, not_not]

instance setoid : Setoid PG where
  r g h := le g h ∧ le h g
  iseqv := ⟨fun g => ⟨le_refl g, le_refl g⟩, fun h => ⟨h.2, h.1⟩,
    fun h1 h2 => ⟨le_trans h1.1 h2.1, le_trans h2.2 h1.2⟩⟩

end PG

open PG

/-- Values of finite games. -/
def Val : Type := Quotient PG.setoid

/-- The value of a game. -/
def val (g : PG) : Val := Quotient.mk _ g

theorem add_le_add_left_PG {x y : PG} (z : PG) (h : le x y) : le (add z x) (add z y) :=
  le_trans (add_comm_le _ _) (le_trans (add_le_add_right' _ x y z rfl h) (add_comm_le _ _))

instance : PartialOrder Val where
  le := Quotient.lift₂ PG.le (fun _ _ _ _ h1 h2 => propext
    ⟨fun h => le_trans h1.2 (le_trans h h2.1), fun h => le_trans h1.1 (le_trans h h2.2)⟩)
  le_refl := by rintro ⟨g⟩; exact PG.le_refl g
  le_trans := by rintro ⟨g⟩ ⟨h⟩ ⟨k⟩; exact PG.le_trans
  le_antisymm := by rintro ⟨g⟩ ⟨h⟩ h1 h2; exact Quotient.sound ⟨h1, h2⟩

instance : Zero Val := ⟨val zero⟩
instance : Neg Val :=
  ⟨Quotient.map PG.neg fun _ _ h => ⟨neg_le_neg' _ _ _ rfl h.2, neg_le_neg' _ _ _ rfl h.1⟩⟩
instance : Add Val := ⟨Quotient.map₂ PG.add fun _ _ h1 _ _ h2 =>
  ⟨le_trans (add_le_add_right' _ _ _ _ rfl h1.1) (add_le_add_left_PG _ h2.1),
   le_trans (add_le_add_right' _ _ _ _ rfl h1.2) (add_le_add_left_PG _ h2.2)⟩⟩

instance : AddCommGroup Val where
  add_assoc := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact Quotient.sound (add_assoc_le x y z)
  add_comm := by rintro ⟨x⟩ ⟨y⟩; exact Quotient.sound ⟨add_comm_le x y, add_comm_le y x⟩
  add_zero := by rintro ⟨x⟩; exact Quotient.sound (add_zero_le x)
  zero_add := by
    rintro ⟨x⟩
    exact Quotient.sound ⟨le_trans (add_comm_le _ _) (add_zero_le x).1,
      le_trans (add_zero_le x).2 (add_comm_le _ _)⟩
  neg_add_cancel := by rintro ⟨x⟩; exact Quotient.sound (neg_add_le x)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : IsOrderedAddMonoid Val where
  add_le_add_left := by
    rintro ⟨x⟩ ⟨y⟩ h ⟨z⟩
    exact add_le_add_right' _ x y z rfl h

theorem val_add (g h : PG) : val (add g h) = val g + val h := rfl
theorem val_neg (g : PG) : val (neg g) = - val g := rfl
theorem val_zero : val zero = 0 := rfl

theorem not_le_of_isL {x g : PG} (h : IsL x g) : ¬ val g ≤ val x := not_le_L h
theorem not_le_of_isR {x g : PG} (h : IsR x g) : ¬ val x ≤ val g := not_le_R h

theorem nonneg_iff {g : PG} : 0 ≤ val g ↔ ∀ x, IsR x g → ¬ val x ≤ 0 := zero_le_iff
theorem nonpos_iff {g : PG} : val g ≤ 0 ↔ ∀ x, IsL x g → ¬ 0 ≤ val x := le_zero_iff

theorem outcome_eq_iff {g h : PG} :
    outcome g = outcome h ↔ ((val g ≤ 0 ↔ val h ≤ 0) ∧ (0 ≤ val g ↔ 0 ≤ val h)) := by
  unfold outcome
  rw [Prod.mk.injEq, propext (wins_iff g).1, propext (wins_iff g).2, propext (wins_iff h).1,
    propext (wins_iff h).2]
  simp only [eq_iff_iff, not_iff_not]
  exact Iff.rfl

/-! ### Part 2: nimbers, multiples of up, and far star -/

/-- The value of `*n`. -/
abbrev s (n : ℕ) : Val := val (star n)
/-- The value of up. -/
abbrev u : Val := val up

theorem lf_opt {x g : PG} {v : Val} (h : IsL x g) (h0 : 0 ≤ val x + v) : ¬ val g + v ≤ 0 :=
  fun h1 => not_le_of_isL h (le_of_add_le_add_right (h1.trans h0))

theorem rf_opt {x g : PG} {v : Val} (h : IsR x g) (h0 : val x + v ≤ 0) : ¬ 0 ≤ val g + v :=
  fun h1 => not_le_of_isR h (le_of_add_le_add_right (h0.trans h1))

theorem lf_star {i j : ℕ} {v : Val} (h : i < j) (h0 : 0 ≤ v + s i) : ¬ v + s j ≤ 0 := by
  rw [add_comm]; rw [add_comm] at h0; exact lf_opt (isL_star.2 ⟨i, h, rfl⟩) h0

theorem rf_star {i j : ℕ} {v : Val} (h : i < j) (h0 : v + s i ≤ 0) : ¬ 0 ≤ v + s j := by
  rw [add_comm]; rw [add_comm] at h0; exact rf_opt (isR_star.2 ⟨i, h, rfl⟩) h0

theorem s_zero : s 0 = 0 := by
  apply le_antisymm
  · refine nonpos_iff.2 fun x hx => ?_
    obtain ⟨i, hi, _⟩ := isL_star.1 hx; omega
  · refine nonneg_iff.2 fun x hx => ?_
    obtain ⟨i, hi, _⟩ := isR_star.1 hx; omega

theorem not_s_nonpos {n : ℕ} (h : 1 ≤ n) : ¬ s n ≤ 0 := by
  have := lf_star (v := 0) (i := 0) (j := n) h (by rw [s_zero, add_zero])
  rwa [zero_add] at this

theorem not_s_nonneg {n : ℕ} (h : 1 ≤ n) : ¬ 0 ≤ s n := by
  have := rf_star (v := 0) (i := 0) (j := n) h (by rw [s_zero, add_zero])
  rwa [zero_add] at this

theorem s_three (n : ℕ) : ∀ a b c : ℕ, a + b + c = n → a ^^^ b ^^^ c = 0 → s a + s b + s c = 0 := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro a b c hn h0
  have key : ∀ a' b' c', a' + b' + c' < n → a' ^^^ b' ^^^ c' ≠ 0 →
      ¬ 0 ≤ s a' + s b' + s c' ∧ ¬ s a' + s b' + s c' ≤ 0 := by
    intro a' b' c' hlt hne
    rcases Nat.xor_trichotomy hne with h | h | h
    · have e := ih _ (by omega) (b' ^^^ c') b' c' rfl (by simp)
      have e1 : s a' + s b' + s c' = (s b' + s c') + s a' := by abel
      have e2 : (s b' + s c') + s (b' ^^^ c') = 0 := by rw [← e]; abel
      rw [e1]; exact ⟨rf_star h e2.le, lf_star h e2.ge⟩
    · have e := ih _ (by omega) a' (c' ^^^ a') c' rfl (by simp [Nat.xor_comm c'])
      have e1 : s a' + s b' + s c' = (s a' + s c') + s b' := by abel
      have e2 : (s a' + s c') + s (c' ^^^ a') = 0 := by rw [← e]; abel
      rw [e1]; exact ⟨rf_star h e2.le, lf_star h e2.ge⟩
    · have e := ih _ (by omega) a' b' (a' ^^^ b') rfl (by simp)
      exact ⟨rf_star h e.le, lf_star h e.ge⟩
  have ne1 : ∀ i, i ≠ a → i ^^^ b ^^^ c ≠ 0 := by
    intro i hi h
    exact hi (Nat.xor_left_inj.1 (Nat.xor_left_inj.1 (h.trans h0.symm)))
  have ne2 : ∀ i, i ≠ b → a ^^^ i ^^^ c ≠ 0 := by
    intro i hi h
    exact hi (Nat.xor_right_inj.1 (Nat.xor_left_inj.1 (h.trans h0.symm)))
  have ne3 : ∀ i, i ≠ c → a ^^^ b ^^^ i ≠ 0 := by
    intro i hi h
    exact hi (Nat.xor_right_inj.1 (h.trans h0.symm))
  apply le_antisymm
  · refine (nonpos_iff (g := add (add (star a) (star b)) (star c))).2 fun x hx => ?_
    rcases isL_add.1 hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · rcases isL_add.1 hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := isL_star.1 hz
        exact (key i b c (by omega) (ne1 i (by omega))).1
      · obtain ⟨i, hi, rfl⟩ := isL_star.1 hz
        exact (key a i c (by omega) (ne2 i (by omega))).1
    · obtain ⟨i, hi, rfl⟩ := isL_star.1 hy
      exact (key a b i (by omega) (ne3 i (by omega))).1
  · refine (nonneg_iff (g := add (add (star a) (star b)) (star c))).2 fun x hx => ?_
    rcases isR_add.1 hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · rcases isR_add.1 hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := isR_star.1 hz
        exact (key i b c (by omega) (ne1 i (by omega))).2
      · obtain ⟨i, hi, rfl⟩ := isR_star.1 hz
        exact (key a i c (by omega) (ne2 i (by omega))).2
    · obtain ⟨i, hi, rfl⟩ := isR_star.1 hy
      exact (key a b i (by omega) (ne3 i (by omega))).2

theorem s_self (a : ℕ) : s a + s a = 0 := by
  have := s_three _ a a 0 rfl (by simp)
  rwa [s_zero, add_zero] at this

theorem s_neg (a : ℕ) : - s a = s a := neg_eq_of_add_eq_zero_left (s_self a)

theorem s_add (a b : ℕ) : s a + s b = s (a ^^^ b) := by
  have := s_three _ a b (a ^^^ b) rfl (by simp)
  rw [add_eq_zero_iff_eq_neg, s_neg] at this; exact this

theorem u_nonneg : 0 ≤ u := by
  refine nonneg_iff.2 fun x hx => ?_
  rw [isR_up.1 hx]; exact not_s_nonpos le_rfl

theorem not_u_nonpos : ¬ u ≤ 0 := fun h => not_le_of_isL (isL_up.2 rfl) h

theorem u_s_nonneg {j : ℕ} (hj : j ≠ 1) : 0 ≤ u + s j := by
  refine (nonneg_iff (g := add up (star j))).2 fun x hx => ?_
  rcases isR_add.1 hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · rw [isR_up.1 hy, val_add, s_add]
    apply not_s_nonpos
    have : (1 ^^^ j) ≠ 0 := fun h => hj (Nat.xor_eq_zero_iff.1 h).symm
    omega
  · obtain ⟨i, hi, rfl⟩ := isR_star.1 hy
    rw [val_add]
    intro h
    change u + s i ≤ 0 at h
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [s_zero, add_zero] at h; exact not_u_nonpos h
    · exact not_s_nonpos hi0 (le_trans (le_add_of_nonneg_left u_nonneg) h)

theorem val_down : val down = - u := by
  rw [eq_neg_iff_add_eq_zero]
  apply le_antisymm
  · refine (nonpos_iff (g := add down up)).2 fun x hx => ?_
    rcases isL_add.1 hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [isL_down.1 hy, val_add, add_comm]
      exact rf_opt (isR_up.2 rfl) (s_self 1).le
    · rw [isL_up.1 hy, val_add]
      exact rf_opt (isR_down.2 rfl) (by rw [val_zero, add_zero])
  · refine (nonneg_iff (g := add down up)).2 fun x hx => ?_
    rcases isR_add.1 hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [isR_down.1 hy, val_add, val_zero, zero_add]; exact not_u_nonpos
    · rw [isR_up.1 hy, val_add]
      exact lf_opt (isL_down.2 rfl) (s_self 1).ge

theorem val_copies (g : PG) (k : ℕ) : val (copies g k) = k • val g := by
  induction k with
  | zero => rw [zero_smul]; rfl
  | succ k ih => rw [copies, val_add, ih, succ_nsmul]

theorem val_mulUp (w : ℤ) : val (mulUp w) = w • u := by
  cases w with
  | ofNat k => rw [mulUp, val_copies]; simp
  | negSucc k => rw [mulUp, val_copies, val_down, negSucc_zsmul, smul_neg]

theorem isL_ups {x : PG} {k : ℕ} (h : IsL x (copies up k)) : 1 ≤ k ∧ val x = (k - 1) • u := by
  induction k generalizing x with
  | zero => exact absurd h not_isL_zero
  | succ k ih =>
    refine ⟨by omega, ?_⟩
    rcases isL_add.1 h with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨h1, h2⟩ := ih hy
      rw [val_add, h2, ← succ_nsmul]; congr 1; omega
    · rw [isL_up.1 hy, val_add, val_copies, val_zero, add_zero]; rfl

theorem isR_ups {x : PG} {k : ℕ} (h : IsR x (copies up k)) : 1 ≤ k ∧ val x = (k - 1) • u + s 1 := by
  induction k generalizing x with
  | zero => exact absurd h not_isR_zero
  | succ k ih =>
    refine ⟨by omega, ?_⟩
    rcases isR_add.1 h with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨h1, h2⟩ := ih hy
      rw [val_add, h2]
      have : (k + 1 - 1) • u = (k - 1) • u + u := by rw [← succ_nsmul]; congr 1; omega
      rw [this]; abel
    · rw [isR_up.1 hy, val_add, val_copies]; rfl

theorem nonneg_crit {g : PG} {k N : ℕ}
    (h1 : ∀ x, IsR x g → ¬ val x + (k • u + s N) ≤ 0)
    (h2 : 1 ≤ k → ¬ val g + ((k - 1) • u + s (1 ^^^ N)) ≤ 0)
    (h3 : ∀ i < N, ¬ val g + (k • u + s i) ≤ 0) : 0 ≤ val g + (k • u + s N) := by
  rw [← val_copies up k]
  refine (nonneg_iff (g := add g (add (copies up k) (star N)))).2 fun x hx => ?_
  rcases isR_add.1 hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · rw [val_add, val_add, val_copies]; exact h1 y hy
  · rcases isR_add.1 hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · obtain ⟨hk, e⟩ := isR_ups hz
      rw [val_add, val_add, e, add_assoc ((k - 1) • u), s_add]; exact h2 hk
    · obtain ⟨i, hi, rfl⟩ := isR_star.1 hz
      rw [val_add, val_add, val_copies]; exact h3 i hi

theorem nonpos_crit {g : PG} {k N : ℕ}
    (h1 : ∀ x, IsL x g → ¬ 0 ≤ val x + (k • u + s N))
    (h2 : 1 ≤ k → ¬ 0 ≤ val g + ((k - 1) • u + s N))
    (h3 : ∀ i < N, ¬ 0 ≤ val g + (k • u + s i)) : val g + (k • u + s N) ≤ 0 := by
  rw [← val_copies up k]
  refine (nonpos_iff (g := add g (add (copies up k) (star N)))).2 fun x hx => ?_
  rcases isL_add.1 hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · rw [val_add, val_add, val_copies]; exact h1 y hy
  · rcases isL_add.1 hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · obtain ⟨hk, e⟩ := isL_ups hz
      rw [val_add, val_add, e]; exact h2 hk
    · obtain ⟨i, hi, rfl⟩ := isL_star.1 hz
      rw [val_add, val_add, val_copies]; exact h3 i hi

/-- Right's reply up → * in `v + k·up + *N`. -/
theorem rf_up {v : Val} {k N : ℕ} (hk : 1 ≤ k) (h : v + ((k - 1) • u + s (1 ^^^ N)) ≤ 0) :
    ¬ 0 ≤ v + (k • u + s N) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : v + ((j + 1) • u + s N) = u + (v + j • u + s N) := by rw [succ_nsmul]; abel
  rw [e]
  refine rf_opt (isR_up.2 rfl) (le_of_eq_of_le ?_ h)
  rw [← s_add, Nat.add_sub_cancel]; abel

theorem nonneg_star {g : PG} {N : ℕ} (h1 : ∀ x, IsR x g → ¬ val x + s N ≤ 0)
    (h3 : ∀ i < N, ¬ val g + s i ≤ 0) : 0 ≤ val g + s N := by
  have := nonneg_crit (g := g) (k := 0) (N := N) (by simpa using h1) (by omega) (by simpa using h3)
  simpa using this

theorem nonpos_star {g : PG} {N : ℕ} (h1 : ∀ x, IsL x g → ¬ 0 ≤ val x + s N)
    (h3 : ∀ i < N, ¬ 0 ≤ val g + s i) : val g + s N ≤ 0 := by
  have := nonpos_crit (g := g) (k := 0) (N := N) (by simpa using h1) (by omega) (by simpa using h3)
  simpa using this

/-- Left's winning first moves in `g + *N`. -/
theorem lf_star_cases {g : PG} {N : ℕ} (h : ¬ val g + s N ≤ 0) :
    (∃ x, IsL x g ∧ 0 ≤ val x + s N) ∨ ∃ i < N, 0 ≤ val g + s i := by
  by_contra hc
  push Not at hc
  exact h (nonpos_star hc.1 hc.2)

theorem nonneg_star_R {g x : PG} {N : ℕ} (h : 0 ≤ val g + s N) (hx : IsR x g) : ¬ val x + s N ≤ 0 :=
  fun h1 => rf_opt hx h1 h

theorem nonneg_star_i {v : Val} {N i : ℕ} (h : 0 ≤ v + s N) (hi : i < N) : ¬ v + s i ≤ 0 :=
  fun h1 => rf_star hi h1 h

/-- All nimbers of birthday above that of `X` act alike on `X`. -/
theorem far (n : ℕ) : ∀ X : PG, birthday X = n → ∀ N N', birthday X < N → birthday X < N' →
    0 ≤ val X + s N → 0 ≤ val X + s N' := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro X hX N N' hN hN' h
  apply nonneg_star
  · intro y hy
    have by' := birthday_R hy
    rcases lf_star_cases (nonneg_star_R h hy) with ⟨z, hz, h0⟩ | ⟨i, hi, h0⟩
    · have bz := birthday_L hz
      exact lf_opt hz (ih _ (by omega) z rfl N N' (by omega) (by omega) h0)
    · rcases lt_or_ge i N' with hi' | hi'
      · exact lf_star hi' h0
      · exact lf_star hN' (ih _ (by omega) y rfl i (birthday X) (by omega) by' h0)
  · intro i hi
    rcases lt_trichotomy i N with h1 | rfl | h1
    · exact nonneg_star_i h h1
    · intro h0
      have e : val X = s i := by
        have := le_antisymm h0 h
        rw [add_eq_zero_iff_eq_neg, s_neg] at this; exact this
      have hlf : ¬ val X + s (i - 1) ≤ 0 := by
        rw [e, add_comm]
        intro h2
        have : s (i - 1) + s i ≤ 0 := h2
        rw [s_add] at this
        refine not_s_nonpos ?_ this
        have : (i - 1) ^^^ i ≠ 0 := fun h => by have := Nat.xor_eq_zero_iff.1 h; omega
        omega
      rcases lf_star_cases hlf with ⟨z, hz, h2⟩ | ⟨k, hk, h2⟩
      · have bz := birthday_L hz
        have h3 := ih _ (by omega) z rfl (i - 1) i (by omega) (by omega) h2
        refine not_le_of_isL hz ?_
        rw [e, ← s_neg, neg_le_iff_add_nonneg]; exact h3
      · rw [e, s_add] at h2
        refine not_s_nonneg ?_ h2
        have : i ^^^ k ≠ 0 := fun h => by have := Nat.xor_eq_zero_iff.1 h; omega
        omega
    · exact lf_star h1 h

theorem xor_le_add (n : ℕ) : ∀ a b : ℕ, a + b = n → a ^^^ b ≤ a + b := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro a b hn
  by_contra hlt
  push Not at hlt
  have hne : a ^^^ b ^^^ (a + b) ≠ 0 := fun h => by have := Nat.xor_eq_zero_iff.1 h; omega
  rcases Nat.xor_trichotomy hne with h | h | h
  · have := ih _ (by omega) (b ^^^ (a + b)) b rfl
    have e : b ^^^ (a + b) ^^^ b = a + b := by rw [Nat.xor_comm b, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    omega
  · have := ih _ (by omega) a ((a + b) ^^^ a) rfl
    have e : a ^^^ ((a + b) ^^^ a) = a + b := by rw [Nat.xor_comm (a + b), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    omega
  · omega

theorem le_xor_add (a b : ℕ) : a ≤ (a ^^^ b) + b := by
  have h : (a ^^^ b) ^^^ b = a := by simp
  have := xor_le_add _ (a ^^^ b) b rfl
  omega

/-- `Y + ☆ ≥ 0`. -/
def Pos (Y : PG) : Prop := ∀ N, birthday Y < N → 0 ≤ val Y + s N

theorem Pos.sum {Y Z : PG} (hY : Pos Y) (hZ : Pos Z) (t : ℕ) : 0 ≤ val Y + val Z + s t := by
  have h1 := hY (birthday Y + birthday Z + 1 + t) (by omega)
  have h2 := hZ ((birthday Y + birthday Z + 1 + t) ^^^ t)
    (by have := le_xor_add (birthday Y + birthday Z + 1 + t) t; omega)
  have e : s t = s (birthday Y + birthday Z + 1 + t) + s ((birthday Y + birthday Z + 1 + t) ^^^ t) := by
    rw [s_add, ← Nat.xor_assoc]; simp
  rw [e]
  refine le_of_le_of_eq (add_nonneg h1 h2) ?_
  abel

theorem lf_down {v : Val} {K : ℕ} (h : 0 ≤ v + s (1 ^^^ K)) : ¬ v + (- u + s K) ≤ 0 := by
  have e : v + (- u + s K) = val down + (v + s K) := by rw [val_down]; abel
  rw [e]
  refine lf_opt (isL_down.2 rfl) (le_of_le_of_eq h ?_)
  rw [← s_add]; abel

theorem combine (n : ℕ) : ∀ Y Z : PG, birthday Y + birthday Z = n → Pos Y → Pos Z →
    ∀ K, birthday Y + birthday Z + 2 < K → 0 ≤ val Y + val Z + (- u + s K) := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro Y Z hn hY hZ K hK
  have side : ∀ Y Z : PG, birthday Y + birthday Z = n → Pos Y → Pos Z →
      birthday Y + birthday Z + 2 < K → ∀ y, IsR y Y → ¬ val y + val Z + (- u + s K) ≤ 0 := by
    intro Y Z hn hY hZ hK y hy
    have b1 := birthday_R hy
    rcases lf_star_cases (nonneg_star_R (hY (birthday Y + 1) (by omega)) hy) with ⟨z, hz, h0⟩ | ⟨i, hi, h0⟩
    · have b2 := birthday_L hz
      have := ih _ (by omega) z Z rfl (fun N hN => far _ z rfl _ N (by omega) hN h0) hZ K (by omega)
      rw [add_assoc] at this ⊢
      exact lf_opt hz this
    · apply lf_down
      have h2 := hZ (i ^^^ (1 ^^^ K)) (by
        have h1 := le_xor_add K (1 ^^^ i)
        have h3 := xor_le_add _ 1 i rfl
        have e : i ^^^ (1 ^^^ K) = K ^^^ (1 ^^^ i) := by
          rw [Nat.xor_comm K, Nat.xor_comm 1 i, Nat.xor_assoc]
        omega)
      refine le_of_le_of_eq (add_nonneg h0 h2) ?_
      rw [← s_add i, ← add_assoc, ← add_assoc]
      have := s_self i
      calc val y + s i + val Z + s i + s (1 ^^^ K) = val y + val Z + s (1 ^^^ K) + (s i + s i) := by abel
        _ = _ := by rw [this, add_zero]
  have e : val Y + val Z + (- u + s K) = val (add (add Y Z) (add down (star K))) := by
    simp only [val_add, val_down]
  rw [e]
  refine nonneg_iff.2 fun x hx => ?_
  rcases isR_add.1 hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · rcases isR_add.1 hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · simp only [val_add, val_down]; exact side Y Z hn hY hZ hK z hz
    · simp only [val_add, val_down]; rw [add_comm (val Y)]
      exact side Z Y (by omega) hZ hY (by omega) z hz
  · rcases isR_add.1 hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · rw [isR_down.1 hz]
      simp only [val_add, val_zero, zero_add]
      exact lf_star (i := 0) (by omega) (hY.sum hZ 0)
    · obtain ⟨i, hi, rfl⟩ := isR_star.1 hz
      simp only [val_add, val_down]
      exact lf_down (hY.sum hZ _)

theorem birthday_neg (g : PG) : birthday (neg g) = birthday g := by
  induction g using ind with | _ g h1 h2 =>
  apply le_antisymm <;> apply birthday_le <;> intro x hx
  · obtain ⟨y, hy, rfl⟩ := isL_neg.1 hx; rw [h2 y hy]; exact birthday_R hy
  · obtain ⟨y, hy, rfl⟩ := isR_neg.1 hx; rw [h1 y hy]; exact birthday_L hy
  · rw [← h1 x hx]; exact birthday_R (isR_neg.2 ⟨x, hx, rfl⟩)
  · rw [← h2 x hx]; exact birthday_L (isL_neg.2 ⟨x, hx, rfl⟩)

/-- Adding a game `D` with `D + up + ☆ ≥ 0` keeps "Left wins moving second against far star". -/
theorem transfer {A B D : PG} (hD : Pos D) (e : val B = val A + val D - u) {N : ℕ}
    (hA : birthday A < N) (hB : birthday B < N) (h : 0 ≤ val A + s N) : 0 ≤ val B + s N := by
  have hA' : Pos A := fun M hM => far _ A rfl N M hA hM h
  have := combine _ A D rfl hA' hD (birthday A + birthday D + birthday B + 3) (by omega)
  refine far _ B rfl (birthday A + birthday D + birthday B + 3) N (by omega) hB ?_
  rw [e]; refine le_of_le_of_eq this ?_; abel

/-- Theorem 9.30 of Lessons in Play, the direction needed here: `down☆ ≤ G - H ≤ up☆` gives
equivalence under far star. -/
theorem farEq_of_bounds {G H : PG} (h1 : ∀ N, 2 ≤ N → 0 ≤ val G - val H + (u + s N))
    (h2 : ∀ N, 2 ≤ N → val G - val H + (- u + s N) ≤ 0) : FarEq G H := by
  have pos_of : ∀ D : PG, (∀ N, 2 ≤ N → 0 ≤ val D + s N) → Pos D := fun D h N hN =>
    far _ D rfl (birthday D + 2) N (by omega) hN (h _ (by omega))
  have hD1 : Pos (add (add G (neg H)) up) := pos_of _ fun N hN => by
    refine le_of_le_of_eq (h1 N hN) ?_
    simp only [val_add, val_neg]; abel
  have hD2 : Pos (add (add H (neg G)) up) := pos_of _ fun N hN => by
    have := neg_nonneg.2 (h2 N hN)
    refine le_of_le_of_eq this ?_
    simp only [val_add, val_neg]
    rw [neg_add, neg_add, s_neg]; abel
  intro X N hG hH
  rw [birthday_star] at hG hH
  have flip : ∀ A : PG, val A + s N ≤ 0 ↔ 0 ≤ val (neg A) + s N := fun A => by
    rw [val_neg, ← neg_nonneg, neg_add, s_neg]
  rw [outcome_eq_iff, val_add _ (star N), val_add _ (star N), flip, flip]
  refine ⟨⟨transfer hD1 ?_ ?_ ?_, transfer hD2 ?_ ?_ ?_⟩, ⟨transfer hD2 ?_ hG hH, transfer hD1 ?_ hH hG⟩⟩
  all_goals first
    | rwa [birthday_neg]
    | (simp only [val_add, val_neg]; abel)

theorem zsmul_u_s_nonneg {z : ℤ} (hz : 1 ≤ z) {N : ℕ} (hN : 2 ≤ N) : 0 ≤ z • u + s N := by
  have e : z • u + s N = (z - 1) • u + (u + s N) := by rw [sub_smul, one_smul]; abel
  rw [e]
  exact add_nonneg (zsmul_nonneg u_nonneg (by omega)) (u_s_nonneg (by omega))

/-- Integer atomic weights are unique. -/
theorem atomicWeight_unique {G : PG} {w w' : ℤ} (h : HasAtomicWeight G w)
    (h' : HasAtomicWeight G w') : w = w' := by
  have key : ∀ w w' : ℤ, HasAtomicWeight G w → HasAtomicWeight G w' → ¬ w < w' := by
    intro w w' h h' hlt
    let X := mulUp (-w)
    let N := birthday (add G X) + birthday (add (mulUp w) X) + birthday (add (mulUp w') X) + 2
    have e1 := h X N (by rw [birthday_star]; omega) (by rw [birthday_star]; omega)
    have e2 := h' X N (by rw [birthday_star]; omega) (by rw [birthday_star]; omega)
    have e3 := (outcome_eq_iff.1 (e1.symm.trans e2)).2
    simp only [val_add, val_mulUp, X] at e3
    have a1 : w • u + -w • u + s N = s N := by rw [neg_smul, add_neg_cancel, zero_add]
    have a2 : w' • u + -w • u + s N = (w' - w) • u + s N := by rw [sub_smul, neg_smul, sub_eq_add_neg]
    rw [a1, a2] at e3
    exact not_s_nonneg (by omega) (e3.2 (zsmul_u_s_nonneg (by omega) (by omega)))
  have := key w w' h h'
  have := key w' w h' h
  omega

/-! ### Part 3: Truncated Support -/

/-- The game `TS_t(n; a, b)` for `a < b`, played on one heap of `n` tokens: Left removes `1, …, a`
tokens, Right removes `t+1, …, b` tokens, never more than the heap holds. -/
def ts (a b t n : ℕ) : PG :=
  mk (min a n) (min b n - t) (fun i => ts a b t (n - (i + 1))) (fun j => ts a b t (n - (t + 1 + j)))
termination_by n
decreasing_by
  · have := i.2; omega
  · have := j.2; omega

theorem isL_ts {a b t n : ℕ} {x : PG} :
    IsL x (ts a b t n) ↔ ∃ i, 1 ≤ i ∧ i ≤ a ∧ i ≤ n ∧ x = ts a b t (n - i) := by
  rw [ts]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i + 1, by omega, by have := i.2; omega, by have := i.2; omega, rfl⟩
  · rintro ⟨i, h1, h2, h3, rfl⟩
    exact ⟨⟨i - 1, by omega⟩, by simp only [Nat.sub_add_cancel h1]⟩

theorem isR_ts {a b t n : ℕ} {x : PG} :
    IsR x (ts a b t n) ↔ ∃ j, t + 1 ≤ j ∧ j ≤ b ∧ j ≤ n ∧ x = ts a b t (n - j) := by
  rw [ts]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨t + 1 + j, by omega, by have := j.2; omega, by have := j.2; omega, rfl⟩
  · rintro ⟨j, h1, h2, h3, rfl⟩
    exact ⟨⟨j - (t + 1), by omega⟩, by simp only [Nat.add_sub_cancel' h1]⟩

section
variable {a t c : ℕ}

/-- The value of the heap `n` when `b = a + t + c`. -/
abbrev g (a t c n : ℕ) : Val := val (ts a (a + t + c) t n)

theorem lfh {n m i : ℕ} {v : Val} (h1 : 1 ≤ i) (h2 : i ≤ a) (h3 : m + i = n)
    (h : 0 ≤ g a t c m + v) : ¬ g a t c n + v ≤ 0 :=
  lf_opt (isL_ts.2 ⟨i, h1, h2, by omega, by rw [← h3, Nat.add_sub_cancel]⟩) h

theorem rfh {n m j : ℕ} {v : Val} (h1 : t + 1 ≤ j) (h2 : j ≤ a + t + c) (h3 : m + j = n)
    (h : g a t c m + v ≤ 0) : ¬ 0 ≤ g a t c n + v :=
  rf_opt (isR_ts.2 ⟨j, h1, h2, by omega, by rw [← h3, Nat.add_sub_cancel]⟩) h

theorem lfh0 {n m i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ a) (h3 : m + i = n)
    (h : 0 ≤ g a t c m) : ¬ g a t c n ≤ 0 := by
  have := lfh (v := 0) (t := t) (c := c) h1 h2 h3 (by rwa [add_zero]); rwa [add_zero] at this

theorem rfh0 {n m j : ℕ} (h1 : t + 1 ≤ j) (h2 : j ≤ a + t + c) (h3 : m + j = n)
    (h : g a t c m ≤ 0) : ¬ 0 ≤ g a t c n := by
  have := rfh (v := 0) (a := a) (t := t) (c := c) h1 h2 h3 (by rwa [add_zero]); rwa [add_zero] at this

theorem forall_R {n : ℕ} {P : PG → Prop}
    (h : ∀ m j, t + 1 ≤ j → j ≤ a + t + c → m + j = n → P (ts a (a + t + c) t m)) :
    ∀ x, IsR x (ts a (a + t + c) t n) → P x := by
  intro x hx
  obtain ⟨j, h1, h2, h3, rfl⟩ := isR_ts.1 hx
  exact h _ j h1 h2 (by omega)

theorem forall_L {n : ℕ} {P : PG → Prop}
    (h : ∀ m i, 1 ≤ i → i ≤ a → m + i = n → P (ts a (a + t + c) t m)) :
    ∀ x, IsL x (ts a (a + t + c) t n) → P x := by
  intro x hx
  obtain ⟨j, h1, h2, h3, rfl⟩ := isL_ts.1 hx
  exact h _ j h1 h2 (by omega)

/-- `X = q(a+t+1)` and `Y = qc` for a block index `q` with `qc ≤ t`. -/
def Blk (a t c X Y : ℕ) : Prop := ∃ q, X = q * (a + t + 1) ∧ Y = q * c ∧ Y ≤ t

theorem Blk.prev {X Y : ℕ} (h : Blk a t c X Y) :
    (X = 0 ∧ Y = 0) ∨ ∃ X' Y', Blk a t c X' Y' ∧ X = X' + (a + t + 1) ∧ Y = Y' + c := by
  obtain ⟨q, h1, h2, h3⟩ := h
  rcases q with _ | q
  · left; simp [h1, h2]
  · right
    rw [Nat.succ_mul] at h1 h2
    exact ⟨_, _, ⟨q, rfl, rfl, by omega⟩, h1, h2⟩

/-- The outcome table of the paper (Theorem "outcomes of TS"), block by block. -/
theorem out (ha : 1 ≤ a) (hc : 1 ≤ c) (n : ℕ) : ∀ X Y, Blk a t c X Y →
    (n = X + Y → 0 ≤ g a t c n ∧ g a t c n ≤ 0) ∧
    (X + Y < n → n ≤ X + t → 0 ≤ g a t c n ∧ ¬ g a t c n ≤ 0) ∧
    (X + t < n → n ≤ X + a + t → ¬ 0 ≤ g a t c n ∧ ¬ g a t c n ≤ 0) ∧
    (X + a + t < n → (n ≤ X + Y + a + t + c ∨ t < Y + c) → ¬ 0 ≤ g a t c n ∧ g a t c n ≤ 0) := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro X Y hB
  have hYt : Y ≤ t := hB.choose_spec.2.2
  refine ⟨fun h => ⟨nonneg_iff.2 (forall_R fun m j h1 h2 h3 => ?_), nonpos_iff.2 (forall_L fun m i h1 h2 h3 => ?_)⟩,
    fun h h' => ⟨nonneg_iff.2 (forall_R fun m j h1 h2 h3 => ?_), ?_⟩, fun h h' => ⟨?_, ?_⟩,
    fun h h' => ⟨?_, nonpos_iff.2 (forall_L fun m i h1 h2 h3 => ?_)⟩⟩
  · rcases hB.prev with h0 | ⟨X', Y', hB', e1, e2⟩
    · omega
    · have := ih m (by omega) X' Y' hB'
      rcases le_or_gt m (X' + t) with h4 | h4
      · exact (this.2.1 (by omega) h4).2
      · exact (this.2.2.1 h4 (by omega)).2
  · rcases hB.prev with h0 | ⟨X', Y', hB', e1, e2⟩
    · omega
    · have := ih m (by omega) X' Y' hB'
      rcases le_or_gt m (X' + a + t) with h4 | h4
      · exact (this.2.2.1 (by omega) h4).1
      · exact (this.2.2.2 h4 (by omega)).1
  · rcases hB.prev with h0 | ⟨X', Y', hB', e1, e2⟩
    · omega
    · have := ih m (by omega) X' Y' hB'
      rcases le_or_gt m (X' + t) with h4 | h4
      · exact (this.2.1 (by omega) h4).2
      · exact (this.2.2.1 h4 (by omega)).2
  · have := ih (n - 1) (by omega) X Y hB
    refine lfh0 (m := n - 1) (i := 1) le_rfl ha (by omega) ?_
    rcases Nat.lt_or_ge (X + Y) (n - 1) with h4 | h4
    · exact (this.2.1 h4 (by omega)).1
    · exact (this.1 (by omega)).1
  · refine rfh0 (m := X) (j := n - X) (by omega) (by omega) (by omega) ?_
    rcases hB.prev with h0 | ⟨X', Y', hB', e1, e2⟩
    · exact ((ih X (by omega) X Y hB).1 (by omega)).2
    · exact ((ih X (by omega) X' Y' hB').2.2.2 (by omega) (by omega)).2
  · have := ih (X + t) (by omega) X Y hB
    refine lfh0 (m := X + t) (i := n - (X + t)) (by omega) (by omega) (by omega) ?_
    rcases Nat.lt_or_ge Y t with h4 | h4
    · exact (this.2.1 (by omega) le_rfl).1
    · exact (this.1 (by omega)).1
  · have hX : g a t c X ≤ 0 := by
      rcases hB.prev with h0 | ⟨X', Y', hB', e1, e2⟩
      · exact ((ih X (by omega) X Y hB).1 (by omega)).2
      · exact ((ih X (by omega) X' Y' hB').2.2.2 (by omega) (by omega)).2
    rcases le_or_gt n (X + (a + t + c)) with h4 | h4
    · exact rfh0 (m := X) (j := n - X) (by omega) (by omega) (by omega) hX
    · rcases le_or_gt n (X + Y + a + t + c) with h5 | h5
      · rcases hB.prev with h0 | ⟨X', Y', hB', e1, e2⟩
        · omega
        · refine rfh0 (m := n - (a + t + c)) (j := a + t + c) (by omega) le_rfl (by omega) ?_
          rcases Nat.lt_or_ge (n - (a + t + c)) (X + Y) with h6 | h6
          · exact ((ih _ (by omega) X' Y' hB').2.2.2 (by omega) (by omega)).2
          · exact ((ih _ (by omega) X Y hB).1 (by omega)).2
      · rcases le_or_gt n (X + a + t + (a + t + c)) with h6 | h6
        · exact rfh0 (m := X + a + t + 1) (j := n - (X + a + t + 1)) (by omega) (by omega) (by omega)
            ((ih _ (by omega) X Y hB).2.2.2 (by omega) (by omega)).2
        · exact rfh0 (m := n - (a + t + c)) (j := a + t + c) (by omega) le_rfl (by omega)
            ((ih _ (by omega) X Y hB).2.2.2 (by omega) (by omega)).2
  · have := ih m (by omega) X Y hB
    rcases le_or_gt m (X + a + t) with h4 | h4
    · exact (this.2.2.1 (by omega) h4).1
    · exact (this.2.2.2 h4 (by omega)).1

theorem st0 {v : Val} {j : ℕ} (h : 0 ≤ v) (hj : 1 ≤ j) : ¬ v + s j ≤ 0 :=
  lf_star (i := 0) hj (by rwa [s_zero, add_zero])

/-- Heaps before the N-segment of a block absorb every nimber. -/
theorem posL (ha : 1 ≤ a) (hc : 1 ≤ c) (n : ℕ) : ∀ X Y, Blk a t c X Y → X + Y < n → n ≤ X + t →
    ∀ j, 0 ≤ g a t c n + s j := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro X Y hB h1 h2 j
  have hn := (out ha hc n X Y hB).2.1 h1 h2
  refine nonneg_star (forall_R fun m i h3 h4 h5 => ?_) fun i hi => ?_
  · rcases hB.prev with h0 | ⟨X', Y', hB', e1, e2⟩
    · omega
    · have hYt : Y ≤ t := hB.choose_spec.2.2
      rcases le_or_gt m (X' + t) with h6 | h6
      · have := (out ha hc m X' Y' hB').2.1 (by omega) h6
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · rw [s_zero, add_zero]; exact this.2
        · exact st0 this.1 hj
      · exact lfh (m := X' + t) (i := m - (X' + t)) (by omega) (by omega) (by omega)
          (ih _ (by omega) X' Y' hB' (by omega) le_rfl j)
  · rcases Nat.eq_zero_or_pos i with rfl | hi'
    · rw [s_zero, add_zero]; exact hn.2
    · exact st0 hn.1 hi'

/-- The last heap of the N-segment, when the L-segment of its block is not empty. -/
theorem posE (ha : 1 ≤ a) (hc : 1 ≤ c) (n : ℕ) : ∀ X Y, Blk a t c X Y → Y < t → n = X + a + t →
    ∀ j, 1 ≤ j → 0 ≤ g a t c n + s j := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro X Y hB hY hn j hj
  refine nonneg_star (forall_R fun m i h3 h4 h5 => ?_) fun i hi => ?_
  · have hm := out ha hc m X Y hB
    rcases lt_trichotomy m (X + Y) with h6 | h6 | h6
    · rcases hB.prev with h0 | ⟨X', Y', hB', e1, e2⟩
      · omega
      · have hm := out ha hc m X' Y' hB'
        rcases le_or_gt m (X' + t) with h7 | h7
        · exact st0 (hm.2.1 (by omega) h7).1 hj
        · rcases le_or_gt m (X' + a + t) with h8 | h8
          · exact lfh (m := X' + t) (i := m - (X' + t)) (by omega) (by omega) (by omega)
              (posL ha hc _ X' Y' hB' (by omega) le_rfl j)
          · exact lfh (m := X' + a + t) (i := m - (X' + a + t)) (by omega) (by omega) (by omega)
              (ih _ (by omega) X' Y' hB' (by omega) rfl j hj)
    · exact st0 (hm.1 h6).1 hj
    · rcases le_or_gt m (X + t) with h7 | h7
      · exact st0 (hm.2.1 h6 h7).1 hj
      · exact lfh (m := X + t) (i := m - (X + t)) (by omega) (by omega) (by omega)
          (posL ha hc _ X Y hB (by omega) le_rfl j)
  · exact lfh (m := X + t) (i := a) ha le_rfl (by omega) (posL ha hc _ X Y hB (by omega) le_rfl i)

/-- Moves of Right from the N-segment of a block with empty L-segment into earlier heaps. -/
theorem emptyR (ha : 1 ≤ a) (hc : 1 ≤ c) {X Y m j : ℕ} (hB : Blk a t c X Y) (hY : Y = t)
    (hm : m ≤ X + Y) (hm' : m < X + a) (hlo : X < m + a + c) (hj : 1 ≤ j) : ¬ g a t c m + s j ≤ 0 := by
  rcases Nat.lt_or_ge m (X + Y) with h6 | h6
  · rcases hB.prev with h0 | ⟨X', Y', hB', e1, e2⟩
    · omega
    · have hm := out ha hc m X' Y' hB'
      rcases le_or_gt m (X' + t) with h7 | h7
      · exact st0 (hm.2.1 (by omega) h7).1 hj
      · rcases le_or_gt m (X' + a + t) with h8 | h8
        · exact lfh (m := X' + t) (i := m - (X' + t)) (by omega) (by omega) (by omega)
            (posL ha hc _ X' Y' hB' (by omega) le_rfl j)
        · exact lfh (m := X' + a + t) (i := m - (X' + a + t)) (by omega) (by omega) (by omega)
            (posE ha hc _ X' Y' hB' (by omega) rfl j hj)
  · exact st0 ((out ha hc m X Y hB).1 (by omega)).1 hj

theorem emptyA (ha : 1 ≤ a) (hc : 1 ≤ c) {X Y : ℕ} (hB : Blk a t c X Y) (hY : Y = t) :
    0 ≤ g a t c (X + t + 1) + s 1 := by
  refine nonneg_star (forall_R fun m i h3 h4 h5 => ?_) fun i hi => ?_
  · exact emptyR ha hc hB hY (by omega) (by omega) (by omega) le_rfl
  · obtain rfl : i = 0 := by omega
    rw [s_zero, add_zero]
    exact lfh0 (m := X + t) (i := 1) le_rfl ha rfl ((out ha hc _ X Y hB).1 (by omega)).1

theorem emptyB (ha : 2 ≤ a) (ht : 1 ≤ t) (hc : 1 ≤ c) {X Y : ℕ} (hB : Blk a t c X Y) (hY : Y = t) :
    ∀ j, 1 ≤ j → 0 ≤ g a t c (X + t + 2) + s j := by
  intro j
  induction j using Nat.strong_induction_on with | _ j ih =>
  intro hj
  refine nonneg_star (forall_R fun m i h3 h4 h5 => ?_) fun i hi => ?_
  · exact emptyR (by omega) hc hB hY (by omega) (by omega) (by omega) hj
  · rcases Nat.eq_zero_or_pos i with rfl | hi'
    · rw [s_zero, add_zero]
      exact lfh0 (m := X + t) (i := 2) (by omega) ha rfl ((out (by omega) hc _ X Y hB).1 (by omega)).1
    · rcases Nat.lt_or_ge i 2 with h | h
      · obtain rfl : i = 1 := by omega
        exact lfh (m := X + t + 1) (i := 1) le_rfl (by omega) rfl (emptyA (by omega) hc hB hY)
      · exact lf_star (i := 1) (by omega) (ih 1 (by omega) le_rfl)

theorem emptyC (ha : 2 ≤ a) (ht : 1 ≤ t) (hc : 1 ≤ c) {X Y : ℕ} (hB : Blk a t c X Y) (hY : Y = t) :
    ∀ j, 2 ≤ j → 0 ≤ g a t c (X + a + t) + s j := by
  intro j hj
  rcases Nat.lt_or_ge 2 a with ha2 | ha2
  swap
  · have : X + a + t = X + t + 2 := by omega
    rw [this]; exact emptyB ha ht hc hB hY j (by omega)
  refine nonneg_star (forall_R fun m i h3 h4 h5 => ?_) fun i hi => ?_
  · rcases le_or_gt m (X + Y) with h6 | h6
    · exact emptyR (by omega) hc hB hY h6 (by omega) (by omega) (by omega)
    · rcases Nat.lt_or_ge m (X + t + 3) with h7 | h7
      · rcases Nat.lt_or_ge m (X + t + 2) with h8 | h8
        · obtain rfl : m = X + t + 1 := by omega
          exact lf_star (i := 1) (by omega) (emptyA (by omega) hc hB hY)
        · obtain rfl : m = X + t + 2 := by omega
          exact lf_star (i := 1) (by omega) (emptyB ha ht hc hB hY 1 le_rfl)
      · exact lfh (m := X + t + 2) (i := m - (X + t + 2)) (by omega) (by omega) (by omega)
          (emptyB ha ht hc hB hY j (by omega))
  · rcases Nat.eq_zero_or_pos i with rfl | hi'
    · rw [s_zero, add_zero]
      exact lfh0 (m := X + t) (i := a) (by omega) le_rfl (by omega)
        ((out (by omega) hc _ X Y hB).1 (by omega)).1
    · exact lfh (m := X + t + 2) (i := a - 2) (by omega) (by omega) (by omega)
        (emptyB ha ht hc hB hY i hi')

end

section
variable {a t c : ℕ}

theorem two_le_xor {N : ℕ} (h : 2 ≤ N) : 2 ≤ 1 ^^^ N := by
  have h1 := le_xor_add N 1
  rw [Nat.xor_comm] at h1
  have h2 : 1 ^^^ N ≠ 1 := fun h => by
    have : 1 ^^^ (1 ^^^ N) = 1 ^^^ 1 := by rw [h]
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this; omega
  omega

theorem ups_s_nonneg {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) : 0 ≤ k • u + s N := by
  have := zsmul_u_s_nonneg (z := k) (by exact_mod_cast hk) hN
  rwa [natCast_zsmul] at this

/-- Left can hold the balance: the lower bound for the atomic weight. `e = 0` is the conjectured
value and `e = 1` is one less. -/
theorem lower (ha : 1 ≤ a) (hc : 1 ≤ c) (n : ℕ) : ∀ X Y e, Blk a t c X Y →
    (∀ N, 2 ≤ N → 0 ≤ g a t c (X + a + t) + (e • u + s N)) →
    X + a + t < n → (n ≤ X + Y + a + t + c ∨ t < Y + c) →
    ∀ k N, 2 ≤ N → n + e * a ≤ X + a + t + k * a → 0 ≤ g a t c n + (k • u + s N) := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro X Y e hB hbase hn hreg k N hN hk
  have hYt : Y ≤ t := hB.choose_spec.2.2
  have hek : e < k := by
    by_contra h
    have := Nat.mul_le_mul_right a (Nat.le_of_not_lt h)
    omega
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.succ_mul] at hk
  have base' : ∀ j M, e ≤ j → 2 ≤ M → 0 ≤ g a t c (X + a + t) + (j • u + s M) := by
    intro j M hj hM
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    have : g a t c (X + a + t) + ((e + d) • u + s M) =
        g a t c (X + a + t) + (e • u + s M) + d • u := by rw [add_smul]; abel
    rw [this]; exact add_nonneg (hbase M hM) (nsmul_nonneg u_nonneg d)
  have hup : ¬ g a t c n + (k • u + s (1 ^^^ N)) ≤ 0 := by
    have hM := two_le_xor hN
    rcases Nat.lt_or_ge (X + a + t + a) n with h | h
    · exact lfh (m := n - a) (i := a) ha le_rfl (by omega)
        (ih _ (by omega) X Y e hB hbase (by omega) (by omega) k _ hM (by omega))
    · exact lfh (m := X + a + t) (i := n - (X + a + t)) (by omega) (by omega) (by omega)
        (base' k _ (by omega) hM)
  refine nonneg_crit (forall_R fun m j h1 h2 h3 => ?_) (fun _ => hup) fun i hi => ?_
  · have hK : 0 ≤ (k + 1) • u + s N := ups_s_nonneg (by omega) hN
    have hz : 0 ≤ g a t c m → ¬ g a t c m + ((k + 1) • u + s N) ≤ 0 := fun h => by
      rw [← add_assoc]
      exact st0 (add_nonneg h (nsmul_nonneg u_nonneg _)) (by omega)
    have hm := out ha hc m X Y hB
    rcases Nat.lt_or_ge (X + a + t) m with h4 | h4
    · rcases Nat.lt_or_ge (X + a + t + a) m with h | h
      · exact lfh (m := m - a) (i := a) ha le_rfl (by omega)
          (ih _ (by omega) X Y e hB hbase (by omega) (by omega) (k + 1) _ hN
            (by rw [Nat.succ_mul]; omega))
      · exact lfh (m := X + a + t) (i := m - (X + a + t)) (by omega) (by omega) (by omega)
          (base' _ _ (by omega) hN)
    rcases Nat.lt_or_ge (X + t) m with h5 | h5
    · refine lfh (m := X + t) (i := m - (X + t)) (by omega) (by omega) (by omega) (add_nonneg ?_ hK)
      have hm := out ha hc (X + t) X Y hB
      rcases Nat.lt_or_ge Y t with h6 | h6
      · exact (hm.2.1 (by omega) le_rfl).1
      · exact (hm.1 (by omega)).1
    rcases lt_trichotomy m (X + Y) with h6 | h6 | h6
    · rcases hB.prev with h0 | ⟨X', Y', hB', e1, e2⟩
      · omega
      · have hm := out ha hc m X' Y' hB'
        have hE : ∀ M, 2 ≤ M → 0 ≤ g a t c (X' + a + t) + (0 • u + s M) := fun M hM => by
          rw [zero_smul, zero_add]; exact posE ha hc _ X' Y' hB' (by omega) rfl M (by omega)
        rcases Nat.lt_or_ge (X' + a + t) m with h7 | h7
        · rcases Nat.lt_or_ge (X' + a + t + a) m with h | h
          · exact lfh (m := m - a) (i := a) ha le_rfl (by omega)
              (ih _ (by omega) X' Y' 0 hB' hE (by omega) (by omega) (k + 1) _ hN
                (by rw [Nat.succ_mul]; omega))
          · refine lfh (m := X' + a + t) (i := m - (X' + a + t)) (by omega) (by omega) (by omega) ?_
            have e3 : g a t c (X' + a + t) + ((k + 1) • u + s N) =
              g a t c (X' + a + t) + (0 • u + s N) + (k + 1) • u := by rw [zero_smul]; abel
            rw [e3]; exact add_nonneg (hE N hN) (nsmul_nonneg u_nonneg _)
        rcases Nat.lt_or_ge (X' + t) m with h8 | h8
        · exact lfh (m := X' + t) (i := m - (X' + t)) (by omega) (by omega) (by omega)
            (add_nonneg ((out ha hc (X' + t) X' Y' hB').2.1 (by omega) le_rfl).1 hK)
        · exact hz (hm.2.1 (by omega) h8).1
    · exact hz (hm.1 h6).1
    · exact hz (hm.2.1 h6 h5).1
  · intro h
    refine hup (le_trans ?_ h)
    have h9 : i ^^^ (1 ^^^ N) ≠ 1 := fun h9 => by
      have : i ^^^ (1 ^^^ N) ^^^ (1 ^^^ N) = 1 ^^^ (1 ^^^ N) := by rw [h9]
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, ← Nat.xor_assoc, Nat.xor_self,
        Nat.zero_xor] at this
      omega
    have h0 := u_s_nonneg h9
    rw [← s_add] at h0
    have h13 := add_le_add_left h0 (g a t c n + (k • u + s (1 ^^^ N)))
    have h14 : u + (s i + s (1 ^^^ N)) + (g a t c n + (k • u + s (1 ^^^ N))) =
        g a t c n + ((k + 1) • u + s i) := by
      have := s_self (1 ^^^ N)
      rw [succ_nsmul]
      calc _ = g a t c n + (k • u + u + s i) + (s (1 ^^^ N) + s (1 ^^^ N)) := by abel
        _ = _ := by rw [this, add_zero]
    rw [zero_add, h14] at h13; exact h13

theorem r0 {v : Val} (h : ¬ 0 ≤ v ∧ v ≤ 0) (i : ℕ) : ¬ 0 ≤ v + s i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [s_zero, add_zero]; exact h.1
  · exact rf_star (i := 0) hi (by rw [s_zero, add_zero]; exact h.2)

/-- With two tempi in hand Right wins against every nimber. -/
theorem upper2 (ha : 1 ≤ a) (hc : 1 ≤ c) {X Y e : ℕ} (hB : Blk a t c X Y) (hY : t < Y + c)
    (he : e ≤ 1) (k : ℕ) : ∀ n i, X + a + t + 1 + (k + 2) * a ≤ n + e * a →
    g a t c n + (k • u + s i) ≤ 0 := by
  have hea : e * a ≤ a := by nlinarith
  induction k using Nat.strong_induction_on with | _ k ih =>
  intro n i hn
  rw [Nat.add_mul] at hn
  have hR := fun m h => (out ha hc m X Y hB).2.2.2 h (.inr hY)
  rcases k with _ | k
  · refine nonpos_crit (forall_L fun m j h1 h2 h3 => ?_) (by omega) fun i' hi' => ?_
    · rw [zero_smul, zero_add]; exact r0 (hR m (by omega)) i
    · rw [zero_smul, zero_add]; exact r0 (hR n (by omega)) i'
  · rw [Nat.succ_mul] at hn
    refine nonpos_crit (forall_L fun m j h1 h2 h3 => ?_) (fun _ => ?_) fun i' hi' => ?_
    · exact rf_up (by omega) (ih k (by omega) m _ (by rw [Nat.add_mul]; omega))
    · rw [Nat.add_sub_cancel]
      rcases k with _ | k
      · rw [zero_smul, zero_add]; exact r0 (hR n (by omega)) i
      · rw [Nat.succ_mul] at hn
        exact rf_up (by omega) (ih k (by omega) n _ (by rw [Nat.add_mul]; omega))
    · exact rf_up (by omega) (ih k (by omega) n _ (by rw [Nat.add_mul]; omega))

/-- The upper bound for the atomic weight when it is negative. -/
theorem upper (ha : 1 ≤ a) (hc : 1 ≤ c) {X Y e : ℕ} (hB : Blk a t c X Y) (hY : t < Y + c)
    (he : e = 0 ∨ e = 1 ∧ a = 1 ∧ ∀ N, 2 ≤ N → ¬ 0 ≤ g a t c (X + a + t) + s N) (k : ℕ) :
    ∀ n N, 2 ≤ N → X + a + t + 1 + (k + 1) * a ≤ n + e * a → g a t c n + (k • u + s N) ≤ 0 := by
  have he1 : e ≤ 1 := by omega
  have hea : e * a ≤ a := by nlinarith
  have hR := fun m h => (out ha hc m X Y hB).2.2.2 h (.inr hY)
  induction k with
  | zero =>
    intro n N hN hn
    rw [zero_add, one_mul] at hn
    refine nonpos_crit (forall_L fun m j h1 h2 h3 => ?_) (by omega) fun i hi => ?_
    · rw [zero_smul, zero_add]
      rcases Nat.lt_or_ge (X + a + t) m with h | h
      · exact r0 (hR m h) N
      · rcases he with rfl | ⟨rfl, rfl, h4⟩
        · omega
        · obtain rfl : m = X + 1 + t := by omega
          exact h4 N hN
    · rw [zero_smul, zero_add]; exact r0 (hR n (by omega)) i
  | succ k ih =>
    intro n N hN hn
    have hn' := hn
    rw [Nat.succ_mul] at hn
    have h2 := upper2 ha hc hB hY he1
    refine nonpos_crit (forall_L fun m j h1 h2 h3 => ?_) (fun _ => ?_) fun i' hi' => ?_
    · exact rf_up (by omega) (ih m _ (two_le_xor hN) (by omega))
    · rw [Nat.add_sub_cancel]
      rcases k with _ | k
      · rw [zero_smul, zero_add]; exact r0 (hR n (by omega)) N
      · exact rf_up (by omega) (h2 k n _ (by
          have : (k + 1 + 1) * a = (k + 2) * a := rfl
          omega))
    · exact rf_up (by omega) (h2 k n _ (by
        have : (k + 1 + 1) * a = (k + 2) * a := rfl
        omega))

theorem nonpos_down {g : PG} {N : ℕ}
    (h1 : ∀ x, IsL x g → ¬ 0 ≤ val x + (- u + s N))
    (h2 : ¬ 0 ≤ val g + s (1 ^^^ N))
    (h3 : ∀ i < N, ¬ 0 ≤ val g + (- u + s i)) : val g + (- u + s N) ≤ 0 := by
  rw [← val_down]
  refine (nonpos_iff (g := add g (add down (star N)))).2 fun x hx => ?_
  rcases isL_add.1 hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · rw [val_add, val_add, val_down]; exact h1 y hy
  · rcases isL_add.1 hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · rw [isL_down.1 hz, val_add, val_add, s_add]; exact h2
    · obtain ⟨i, hi, rfl⟩ := isL_star.1 hz
      rw [val_add, val_add, val_down]; exact h3 i hi

/-- The upper bound for the atomic weight when it is zero. -/
theorem upper_down (ha : 1 ≤ a) (hc : 1 ≤ c) {X Y : ℕ} (hB : Blk a t c X Y) (hY : t < Y + c)
    {n N : ℕ} (hN : 2 ≤ N) (hn : X + a + t < n) : g a t c n + (- u + s N) ≤ 0 := by
  have hR := fun m h => (out ha hc m X Y hB).2.2.2 h (.inr hY)
  have hDs : - u + s N ≤ 0 := by
    have := neg_nonpos.2 (u_s_nonneg (j := N) (by omega))
    rwa [neg_add, s_neg] at this
  have star0 : ∀ m i, X + a + t < m → 1 ≤ i → ¬ 0 ≤ g a t c m + (- u + s i) := fun m i hm hi => by
    rw [← add_assoc]
    refine rf_star (i := 0) hi ?_
    rw [s_zero, add_zero]
    exact add_nonpos (hR m hm).2 (neg_nonpos.2 u_nonneg)
  refine nonpos_down (forall_L fun m j h1 h2 h3 => ?_) (r0 (hR n hn) _) fun i hi => ?_
  · rcases Nat.lt_or_ge (X + a + t) m with h | h
    · exact star0 m N h (by omega)
    · refine rfh (m := X) (j := m - X) (by omega) (by omega) (by omega) (add_nonpos ?_ hDs)
      rcases hB.prev with h0 | ⟨X', Y', hB', e1, e2⟩
      · exact ((out ha hc X X Y hB).1 (by omega)).2
      · exact ((out ha hc X X' Y' hB').2.2.2 (by omega) (by omega)).2
  · rcases Nat.eq_zero_or_pos i with rfl | hi'
    · rw [s_zero, add_zero]
      intro h
      exact (hR n hn).1 (le_trans h (add_le_of_nonpos_right (neg_nonpos.2 u_nonneg)))
    · exact star0 n i hn hi'

theorem weight (ha : 1 ≤ a) (hc : 1 ≤ c) {X Y e : ℕ} (hB : Blk a t c X Y) (hY : t < Y + c)
    (hlo : ∀ N, 2 ≤ N → 0 ≤ g a t c (X + a + t) + (e • u + s N))
    (he : e = 0 ∨ e = 1 ∧ a = 1 ∧ ∀ N, 2 ≤ N → ¬ 0 ≤ g a t c (X + a + t) + s N)
    {n : ℕ} (hn : X + a + t < n) :
    HasAtomicWeight (ts a (a + t + c) t n) (-(((n - (X + a + t + 1)) / a + e : ℕ) : ℤ)) := by
  set w := (n - (X + a + t + 1)) / a with hw
  have d1 : w * a ≤ n - (X + a + t + 1) := Nat.div_mul_le_self _ _
  have d2 : n - (X + a + t + 1) < w * a + a := by
    have h1 := Nat.div_add_mod (n - (X + a + t + 1)) a
    have h2 := Nat.mod_lt (n - (X + a + t + 1)) ha
    rw [← hw, Nat.mul_comm] at h1; omega
  refine farEq_of_bounds (fun N hN => ?_) fun N hN => ?_
  · have := lower ha hc n X Y e hB hlo hn (.inr hY) (w + e + 1) N hN (by
      rw [Nat.add_mul, Nat.add_mul]; omega)
    rw [val_mulUp, neg_smul, natCast_zsmul, sub_neg_eq_add]
    refine le_of_le_of_eq this ?_
    rw [succ_nsmul]; abel
  · rw [val_mulUp, neg_smul, natCast_zsmul, sub_neg_eq_add]
    rcases h : w + e with _ | k
    · rw [zero_smul, add_zero]; exact upper_down ha hc hB hY hN hn
    · have := upper ha hc hB hY he k n N hN (by
        rw [← h, Nat.add_mul]; omega)
      refine le_of_eq_of_le ?_ this
      rw [succ_nsmul]; abel

end

/-- `R = ⌊(b-a)/(b-a-t)⌋ (a+t+1)`, the heap size from which Right wins every heap. -/
def R (a b t : ℕ) : ℕ := (b - a) / (b - a - t) * (a + t + 1)

/-- The conjecture as printed (arXiv 2607.27989, "Atomic Weight of TS"): for positive integers
`a < b` and `1 ≤ t < b - a`, every heap `n ≥ R` has atomic weight `-⌊(n - R)/a⌋`. -/
def AtomicWeightConjecture : Prop :=
  ∀ a b t n : ℕ, 1 ≤ a → a < b → 1 ≤ t → t < b - a → R a b t ≤ n →
    HasAtomicWeight (ts a b t n) (-(((n - R a b t) / a : ℕ) : ℤ))

theorem params {a b t : ℕ} (ht : t < b - a) :
    ∃ c X Y, 1 ≤ c ∧ b = a + t + c ∧ b - a - t = c ∧ Blk a t c X Y ∧ t < Y + c ∧
      R a b t = X + a + t + 1 ∧ (Y = t ↔ (b - a - t) ∣ (b - a)) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + t + c := ⟨b - a - t, by omega⟩
  have hc : 1 ≤ c := by omega
  have e1 : a + t + c - a - t = c := by omega
  have e2 : a + t + c - a = t + c := by omega
  refine ⟨c, t / c * (a + t + 1), t / c * c, hc, rfl, e1, ⟨t / c, rfl, rfl, Nat.div_mul_le_self _ _⟩,
    ?_, ?_, ?_⟩
  · have h1 := Nat.div_add_mod t c
    have h2 := Nat.mod_lt t hc
    rw [Nat.mul_comm] at h1; omega
  · rw [R, e1, e2, Nat.add_div_right _ hc, Nat.succ_mul]; omega
  · rw [e1, e2, Nat.dvd_add_left (dvd_refl c)]
    exact ⟨fun h => ⟨t / c, by rw [Nat.mul_comm]; exact h.symm⟩, fun h => Nat.div_mul_cancel h⟩

/-- The conjectured formula is right unless `a = 1` and `(b - 1 - t) ∣ (b - 1)`. -/
theorem atomicWeight_ts {a b t n : ℕ} (ha : 1 ≤ a) (ht : 1 ≤ t) (htb : t < b - a)
    (hn : R a b t ≤ n) (h : ¬ (a = 1 ∧ (b - a - t) ∣ (b - a))) :
    HasAtomicWeight (ts a b t n) (-(((n - R a b t) / a : ℕ) : ℤ)) := by
  obtain ⟨c, X, Y, hc, rfl, -, hB, hY, hR, hiff⟩ := params htb
  rw [hR] at hn ⊢
  have hYt : Y ≤ t := hB.choose_spec.2.2
  refine weight (e := 0) ha hc hB hY (fun N hN => ?_) (.inl rfl) (by omega)
  rw [zero_smul, zero_add]
  rcases Nat.lt_or_ge Y t with h1 | h1
  · exact posE ha hc _ X Y hB h1 rfl N (by omega)
  · have hYt' : Y = t := by omega
    have : a ≠ 1 := fun h2 => h ⟨h2, hiff.1 hYt'⟩
    exact emptyC (by omega) ht hc hB hYt' N hN

/-- In the exceptional case the atomic weight is one less than conjectured. -/
theorem atomicWeight_ts_exceptional {b t n : ℕ} (htb : t < b - 1)
    (hn : R 1 b t ≤ n) (h : (b - 1 - t) ∣ (b - 1)) :
    HasAtomicWeight (ts 1 b t n) (-(((n - R 1 b t : ℕ) : ℤ) + 1)) := by
  obtain ⟨c, X, Y, hc, rfl, -, hB, hY, hR, hiff⟩ := params htb
  rw [hR] at hn ⊢
  have hYt : Y = t := hiff.2 h
  have e : X + 1 + t = X + t + 1 := by omega
  have h1 := emptyA le_rfl hc hB hYt
  have hP := (out le_rfl hc (X + t) X Y hB).1 (by omega)
  have hP0 : g 1 t c (X + t) = 0 := le_antisymm hP.2 hP.1
  have h2 : g 1 t c (X + t + 1) + s 1 ≤ 0 := by
    refine nonpos_star (forall_L fun m i h1 h2 h3 => ?_) fun i hi => ?_
    · obtain rfl : m = X + t := by omega
      change ¬ 0 ≤ g 1 t c (X + t) + s 1
      rw [hP0, zero_add]; exact not_s_nonneg le_rfl
    · obtain rfl : i = 0 := by omega
      rw [s_zero, add_zero]
      exact ((out le_rfl hc (X + t + 1) X Y hB).2.2.1 (by omega) (by omega)).1
  have := weight (e := 1) le_rfl hc hB hY (fun N hN => ?_)
    (.inr ⟨rfl, rfl, fun N hN => ?_⟩) (n := n) (by omega)
  · rw [Nat.div_one] at this; push_cast at this ⊢; exact this
  · rw [e, one_smul]
    refine le_of_le_of_eq (add_nonneg h1 (u_s_nonneg (j := 1 ^^^ N)
      (by have := two_le_xor hN; omega))) ?_
    rw [← s_add]
    have := s_self 1
    calc _ = g 1 t c (X + t + 1) + (u + s N) + (s 1 + s 1) := by abel
      _ = _ := by rw [this, add_zero]
  · rw [e]; exact rf_star (i := 1) (by omega) h2

/-- Exactly when the conjectured formula holds. -/
theorem formula_iff {a b t n : ℕ} (ha : 1 ≤ a) (ht : 1 ≤ t) (htb : t < b - a) (hn : R a b t ≤ n) :
    HasAtomicWeight (ts a b t n) (-(((n - R a b t) / a : ℕ) : ℤ)) ↔
      ¬ (a = 1 ∧ (b - a - t) ∣ (b - a)) := by
  refine ⟨?_, atomicWeight_ts ha ht htb hn⟩
  rintro h ⟨rfl, hd⟩
  have := atomicWeight_unique h (atomicWeight_ts_exceptional htb hn hd)
  rw [Nat.div_one] at this; omega

/-- The conjectured formula holds for every `a ≥ 2`. -/
theorem conjecture_of_two_le {a b t n : ℕ} (ha : 2 ≤ a) (ht : 1 ≤ t) (htb : t < b - a)
    (hn : R a b t ≤ n) : HasAtomicWeight (ts a b t n) (-(((n - R a b t) / a : ℕ) : ℤ)) :=
  atomicWeight_ts (by omega) ht htb hn (by omega)

/-- The smallest counterexample: one heap of 6, Left removes 1, Right removes 2 or 3. The conjecture
gives 0 and the atomic weight is -1. -/
theorem counterexample : R 1 3 1 = 6 ∧ HasAtomicWeight (ts 1 3 1 6) (-1) ∧
    ¬ HasAtomicWeight (ts 1 3 1 6) 0 := by
  have hR : R 1 3 1 = 6 := by decide
  have h := atomicWeight_ts_exceptional (b := 3) (t := 1) (n := 6) (by omega) (by omega) (by decide)
  rw [hR] at h
  have h' : HasAtomicWeight (ts 1 3 1 6) (-1) := by simpa using h
  exact ⟨hR, h', fun h0 => by have := atomicWeight_unique h0 h'; omega⟩

/-- The conjecture as printed is false. -/
theorem not_conjecture : ¬ AtomicWeightConjecture := fun h => by
  have := h 1 3 1 6 le_rfl (by omega) le_rfl (by omega) (by decide)
  rw [counterexample.1] at this
  exact counterexample.2.2 (by simpa using this)

end TruncatedSupport


#print axioms TruncatedSupport.formula_iff
#print axioms TruncatedSupport.conjecture_of_two_le
#print axioms TruncatedSupport.atomicWeight_ts_exceptional
#print axioms TruncatedSupport.counterexample
#print axioms TruncatedSupport.not_conjecture
#print axioms TruncatedSupport.atomicWeight_unique
