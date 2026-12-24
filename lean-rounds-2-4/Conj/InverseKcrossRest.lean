-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Conj.InverseKcrossOdd

/-!
# Inverse Treblecross: single-piece boards and gap laws

Liang and Li, *A Weak Solution of Inverse Treblecross* (arXiv:2604.16759v2), Section 5. For the game
`sg 3` of `Conj.InverseKcrossOdd` this file proves

* `conj_cover`: conjecture `conj:cover`, the list of single-piece boards of value at most `1`;
* `splitting_rule`: `G([u X (5i+4) X v]) = G([u X 2]) ⊕ G([2 X v]) ⊕ (i mod 2)` for all `i`, `u`, `v`;
* `absorb_eight`, `absorb_seven`: `G([8 X u]) = G([2 X u])`, `G([X 7 X u]) = G([2 X u]) ⊕ 1`;
* `ten_five_false`: the fourth observed rule, `G([10 u]) = G([5 u]) ⊕ 1`, is false;
* `preperiod_partial`: conjecture `conj:preperiod` for `a mod 10 ∉ {1, 4, 6, 9}` only.

Boards are lists of `Bool` (`true` = piece); `g_eq_sg` identifies the value `g` used in the proofs
with `sg 3`. `Laws` collects the gap laws, proved together by induction on the number of empty cells.
-/

namespace InverseKcrossRest

/-- A strip of cells; `true` is an occupied cell. -/
abbrev Board := List Bool

/-- `n` empty cells. -/
abbrev e (n : ℕ) : Board := List.replicate n false

/-- Length of the initial run of pieces. -/
def lead : Board → ℕ
  | true :: t => lead t + 1
  | _ => 0

/-- Length of the final run of pieces. -/
def trail (p : Board) : ℕ := lead p.reverse

/-- Moves inside the block `P` when `l` stands to its left and `r` to its right. -/
def OptIn (l r P P' : Board) : Prop :=
  ∃ p q, P = p ++ false :: q ∧ trail (l ++ p) + lead (q ++ r) ≤ 1 ∧ P' = p ++ true :: q

/-- One legal move of Inverse Treblecross. -/
abbrev Opt (L L' : Board) : Prop := OptIn [] [] L L'

/-- Number of empty cells. -/
abbrev bl (L : Board) : ℕ := L.count false

theorem OptIn.bl {l r P P' : Board} (h : OptIn l r P P') : bl P = bl P' + 1 := by
  obtain ⟨p, q, rfl, -, rfl⟩ := h
  simp [InverseKcrossRest.bl]; omega

theorem OptIn.len {l r P P' : Board} (h : OptIn l r P P') : P'.length = P.length := by
  obtain ⟨p, q, rfl, -, rfl⟩ := h
  simp

/-- Sprague–Grundy value. -/
noncomputable def g (L : Board) : ℕ :=
  sInf {n | ∀ L', (h : Opt L L') → g L' ≠ n}
termination_by bl L
decreasing_by have := h.bl; omega

theorem g_eq (L : Board) : g L = sInf {n | ∀ L', Opt L L' → g L' ≠ n} := by
  rw [g]

theorem g_le_bl (L : Board) : g L ≤ bl L := by
  induction hn : bl L using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    rw [g_eq]
    refine Nat.sInf_le fun L' h e => ?_
    have h1 := h.bl
    have := ih (bl L') (by omega) L' rfl
    omega

theorem g_ne {L L' : Board} (h : Opt L L') : g L' ≠ g L := by
  have : g L ∈ {n | ∀ L', Opt L L' → g L' ≠ n} := by
    rw [g_eq]
    refine Nat.sInf_mem ⟨bl L + 1, fun L' h e => ?_⟩
    have := h.bl
    have := g_le_bl L'
    omega
  exact this L' h

theorem g_lt {L : Board} {n : ℕ} (h : n < g L) : ∃ L', Opt L L' ∧ g L' = n := by
  rw [g_eq] at h
  have := Nat.notMem_of_lt_sInf h
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at this
  obtain ⟨L', h1, h2⟩ := this
  exact ⟨L', h1, h2⟩

theorem g_of {L : Board} {n : ℕ} (h1 : ∀ L', Opt L L' → g L' ≠ n)
    (h2 : ∀ m < n, ∃ L', Opt L L' ∧ g L' = m) : g L = n := by
  rcases lt_trichotomy (g L) n with h | h | h
  · obtain ⟨L', h3, h4⟩ := h2 _ h
    exact absurd h4 (g_ne h3)
  · exact h
  · obtain ⟨L', h3, h4⟩ := g_lt h
    exact absurd h4 (h1 _ h3)

/-- Criterion for `g A = g B ⊕ g C ⊕ t`, `t ≤ 1`. -/
theorem crit {A B C : Board} {t : ℕ} (ht : t ≤ 1)
    (hA : ∀ A', Opt A A' → g A' ≠ g B ^^^ g C ^^^ t)
    (hB : ∀ B', Opt B B' → g A ≠ g B' ^^^ g C ^^^ t)
    (hC : ∀ C', Opt C C' → g A ≠ g B ^^^ g C' ^^^ t)
    (h0 : t = 1 → g A ≠ g B ^^^ g C) : g A = g B ^^^ g C ^^^ t := by
  rcases lt_trichotomy (g A) (g B ^^^ g C ^^^ t) with h | h | h
  · exfalso
    rcases Nat.lt_xor_cases h with h1 | h1
    · rcases Nat.lt_xor_cases h1 with h2 | h2
      · obtain ⟨B', h3, h4⟩ := g_lt h2
        apply hB _ h3
        rw [h4]; simp [Nat.xor_assoc, Nat.xor_comm, Nat.xor_left_comm]
      · obtain ⟨C', h3, h4⟩ := g_lt h2
        apply hC _ h3
        rw [h4]
        rw [show g B ^^^ (g A ^^^ t ^^^ g B) ^^^ t = g A ^^^ ((g B ^^^ g B) ^^^ (t ^^^ t)) by
          simp only [Nat.xor_assoc, Nat.xor_comm, Nat.xor_left_comm]]
        simp
    · have ht1 : t = 1 := by omega
      apply h0 ht1
      have : g A ^^^ (g B ^^^ g C) = 0 := by omega
      exact Nat.xor_eq_zero_iff.1 this
  · exact h
  · obtain ⟨A', h3, h4⟩ := g_lt h
    exact absurd h4 (hA _ h3)

/-- A reply of value `n` shows that a position does not have value `n`. -/
theorem ne_of_reply {A' A'' : Board} {n : ℕ} (h : Opt A' A'') (e : g A'' = n) : g A' ≠ n :=
  fun h' => g_ne h (e.trans h'.symm)


/-! ### Blocks -/

@[simp] theorem lead_nil : lead [] = 0 := rfl
@[simp] theorem lead_true (t : Board) : lead (true :: t) = lead t + 1 := rfl
@[simp] theorem lead_false (t : Board) : lead (false :: t) = 0 := rfl

theorem lead_congr {r r' : Board} (h : lead r = lead r') (q : Board) :
    lead (q ++ r) = lead (q ++ r') := by
  induction q with
  | nil => simpa
  | cons b q ih => cases b <;> simp [ih]

theorem trail_congr {l l' : Board} (h : trail l = trail l') (p : Board) :
    trail (l ++ p) = trail (l' ++ p) := by
  simp only [trail, List.reverse_append]
  exact lead_congr h _

theorem lead_mono (q r : Board) : lead (q ++ false :: r) ≤ lead (q ++ true :: r) := by
  induction q with
  | nil => simp
  | cons b q ih => cases b <;> simp [ih]

theorem trail_mono (p q : Board) : trail (p ++ false :: q) ≤ trail (p ++ true :: q) := by
  simp only [trail, List.reverse_append, List.reverse_cons, List.append_assoc]
  exact lead_mono _ _

@[simp] theorem trail_nil : trail [] = 0 := rfl
@[simp] theorem trail_true (p : Board) : trail (p ++ [true]) = trail p + 1 := by simp [trail]
@[simp] theorem trail_false (p : Board) : trail (p ++ [false]) = 0 := by simp [trail]
@[simp] theorem trail_single : trail [true] = 1 := rfl

@[simp] theorem lead_e (c : ℕ) (q : Board) : lead (e (c + 1) ++ q) = 0 := by
  simp [e, List.replicate_succ]
@[simp] theorem trail_e (c : ℕ) (p : Board) : trail (p ++ e (c + 1)) = 0 := by
  rw [e, List.replicate_succ', ← List.append_assoc, trail_false]
@[simp] theorem trail_e' (c : ℕ) (p : Board) : trail (p ++ true :: e (c + 1)) = 0 := by
  rw [List.append_cons, trail_e]
@[simp] theorem trail_X (p : Board) : trail (p ++ true :: e 0) = trail p + 1 := by
  simp [e]

theorem OptIn.congr {l l' r r' P P' : Board} (hl : trail l = trail l') (hr : lead r = lead r')
    (h : OptIn l r P P') : OptIn l' r' P P' := by
  obtain ⟨p, q, h1, h2, h3⟩ := h
  exact ⟨p, q, h1, by rwa [← trail_congr hl, ← lead_congr hr], h3⟩

theorem optIn_append {l r P Q X : Board} : OptIn l r (P ++ Q) X ↔
    (∃ P', OptIn l (Q ++ r) P P' ∧ X = P' ++ Q) ∨ ∃ Q', OptIn (l ++ P) r Q Q' ∧ X = P ++ Q' := by
  constructor
  · rintro ⟨p, q, h1, h2, rfl⟩
    rcases List.append_eq_append_iff.1 h1 with ⟨a, rfl, h3⟩ | ⟨a, rfl, h3⟩
    · exact Or.inr ⟨a ++ true :: q, ⟨a, q, h3, by simpa using h2, rfl⟩, by simp⟩
    · rcases a with _ | ⟨b, a⟩
      · simp only [List.nil_append] at h3
        subst h3
        exact Or.inr ⟨true :: q, ⟨[], q, rfl, by simpa using h2, rfl⟩, by simp⟩
      · simp only [List.cons_append, List.cons.injEq] at h3
        obtain ⟨rfl, rfl⟩ := h3
        exact Or.inl ⟨p ++ true :: a, ⟨p, a, rfl, by simpa using h2, rfl⟩, by simp⟩
  · rintro (⟨P', ⟨p, q, rfl, h2, rfl⟩, rfl⟩ | ⟨Q', ⟨p, q, rfl, h2, rfl⟩, rfl⟩)
    · exact ⟨p, q ++ Q, by simp, by simpa using h2, by simp⟩
    · exact ⟨P ++ p, q, by simp, by simpa using h2, by simp⟩

theorem optIn_true {l r Q X : Board} : OptIn l r (true :: Q) X ↔
    ∃ Q', OptIn (l ++ [true]) r Q Q' ∧ X = true :: Q' := by
  rw [← List.singleton_append, optIn_append]
  constructor
  · rintro (⟨P', ⟨p, q, h, -⟩, -⟩ | h)
    · rcases p with _ | ⟨b, p⟩ <;> simp at h
    · exact h
  · exact Or.inr

theorem optIn_e {l r X : Board} {n : ℕ} : OptIn l r (e n) X ↔
    ∃ c d, c + d + 1 = n ∧ trail (l ++ e c) + lead (e d ++ r) ≤ 1 ∧ X = e c ++ true :: e d := by
  constructor
  · rintro ⟨p, q, h1, h2, rfl⟩
    have hl := congrArg List.length h1
    have hp : p = e p.length := List.eq_replicate_iff.2 ⟨rfl, fun b hb =>
      List.eq_of_mem_replicate (h1 ▸ (by simp [hb]) : b ∈ e n)⟩
    have hq : q = e q.length := List.eq_replicate_iff.2 ⟨rfl, fun b hb =>
      List.eq_of_mem_replicate (h1 ▸ (by simp [hb]) : b ∈ e n)⟩
    refine ⟨p.length, q.length, by simp at hl; omega, ?_, ?_⟩
    · rwa [← hp, ← hq]
    · rw [← hp, ← hq]
  · rintro ⟨c, d, rfl, h2, rfl⟩
    exact ⟨e c, e d, by simp [e, ← List.replicate_succ, List.replicate_append_replicate]; omega,
      h2, rfl⟩

theorem e_split (a b : ℕ) (q : Board) : e (a + b + 1) ++ q = e a ++ false :: (e b ++ q) := by
  rw [show a + b + 1 = a + (b + 1) by omega, e, List.replicate_add, List.replicate_succ]
  simp

/-- A move inside a gap. -/
theorem mv (p : Board) (a b : ℕ) (q : Board) (h : trail (p ++ e a) + lead (e b ++ q) ≤ 1) :
    Opt (p ++ (e (a + b + 1) ++ q)) (p ++ (e a ++ true :: (e b ++ q))) :=
  ⟨p ++ e a, e b ++ q, by rw [e_split]; simp, by simpa using h, by simp⟩

/-! ### Dead cells -/

theorem trail_opt {l r P P' : Board} (h : OptIn l r P P') : trail P ≤ trail P' := by
  obtain ⟨p, q, rfl, -, rfl⟩ := h
  exact trail_mono _ _

theorem lead_opt {l r P P' : Board} (h : OptIn l r P P') : lead P ≤ lead P' := by
  obtain ⟨p, q, rfl, -, rfl⟩ := h
  exact lead_mono _ _

/-- An unplayable empty cell splits the board. -/
theorem dead (p q : Board) (h : 2 ≤ trail p + lead q) :
    g (p ++ false :: q) = g p ^^^ g q := by
  induction hn : bl p + bl q using Nat.strong_induction_on generalizing p q with
  | _ n ih =>
    have key : ∀ A', Opt (p ++ false :: q) A' ↔
        (∃ p', Opt p p' ∧ A' = p' ++ false :: q) ∨ ∃ q', Opt q q' ∧ A' = p ++ false :: q' := by
      intro A'
      rw [Opt, optIn_append]
      refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · rintro ⟨p', h1, h2⟩; exact ⟨p', h1.congr rfl (by simp), h2⟩
      · rintro ⟨p', h1, h2⟩; exact ⟨p', h1.congr rfl (by simp), h2⟩
      · rintro ⟨Q', h1, h2⟩
        rw [← List.singleton_append, optIn_append] at h1
        rcases h1 with ⟨P', h1, h3⟩ | ⟨Q'', h1, h3⟩
        · exfalso
          have h1 : OptIn p q (e 1) P' := h1.congr (by simp) (by simp)
          obtain ⟨c, d, h4, h5, -⟩ := optIn_e.1 h1
          obtain ⟨rfl, rfl⟩ : c = 0 ∧ d = 0 := by omega
          simp [e] at h5; omega
        · exact ⟨Q'', h1.congr (by simp) rfl, by rw [h2, h3]; rfl⟩
      · rintro ⟨q', h1, h2⟩
        refine ⟨false :: q', ?_, h2⟩
        rw [← List.singleton_append, optIn_append]
        exact Or.inr ⟨q', h1.congr (by simp) rfl, rfl⟩
    have := crit (A := p ++ false :: q) (B := p) (C := q) (t := 0) (by omega) ?_ ?_ ?_ (by omega)
    · simpa using this
    · intro A' hA
      rcases (key A').1 hA with ⟨p', h1, rfl⟩ | ⟨q', h1, rfl⟩
      · have := trail_opt h1
        have hb := h1.bl
        rw [ih _ (by omega) p' q (by omega) rfl]
        simpa using g_ne h1
      · have := lead_opt h1
        have hb := h1.bl
        rw [ih _ (by omega) p q' (by omega) rfl]
        simpa using g_ne h1
    · intro p' h1
      have := trail_opt h1
      have hb := h1.bl
      rw [Nat.xor_zero, ← ih _ (by omega) p' q (by omega) rfl]
      exact (g_ne ((key _).2 (Or.inl ⟨p', h1, rfl⟩))).symm
    · intro q' h1
      have := lead_opt h1
      have hb := h1.bl
      rw [Nat.xor_zero, ← ih _ (by omega) p q' (by omega) rfl]
      exact (g_ne ((key _).2 (Or.inr ⟨q', h1, rfl⟩))).symm

theorem opt_rev {L L' : Board} (h : Opt L L') : Opt L.reverse L'.reverse := by
  obtain ⟨p, q, rfl, h2, rfl⟩ := h
  refine ⟨q.reverse, p.reverse, by simp, ?_, by simp⟩
  simp only [trail, List.nil_append, List.append_nil, List.reverse_reverse] at h2 ⊢
  omega

theorem g_rev (L : Board) : g L.reverse = g L := by
  induction hn : bl L using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    refine g_of (fun L' h => ?_) fun m hm => ?_
    · have h' := opt_rev h
      rw [List.reverse_reverse] at h'
      have := h'.bl
      have h3 := ih _ (by omega) L'.reverse rfl
      rw [List.reverse_reverse] at h3
      rw [h3]; exact g_ne h'
    · obtain ⟨L', h1, h2⟩ := g_lt hm
      have := h1.bl
      exact ⟨_, opt_rev h1, by rw [ih _ (by omega) L' rfl, h2]⟩

theorem g_full (L : Board) (h : bl L = 0) : g L = 0 := by
  have := g_le_bl L; omega

/-- `X.X` splits. -/
theorem d1 (p q : Board) :
    g (p ++ true :: false :: true :: q) = g (p ++ [true]) ^^^ g (true :: q) := by
  have := dead (p ++ [true]) (true :: q) (by simp; omega)
  simpa using this

/-- An empty cell to the left of `XX` is dead. -/
theorem d2 (p q : Board) : g (p ++ false :: true :: true :: q) = g p ^^^ g (true :: true :: q) :=
  dead p _ (by simp; omega)

theorem d3 (q : Board) : g (true :: true :: false :: q) = g q := by
  have := dead [true, true] q (by simp [trail])
  rw [g_full [true, true] rfl, Nat.zero_xor] at this
  exact this

/-! ### Values of positions after a reply -/

theorem e_snoc (c : ℕ) (q : Board) : e (c + 1) ++ q = e c ++ false :: q := by
  rw [e, List.replicate_succ']; simp

theorem e_cons (c : ℕ) (q : Board) : e (c + 1) ++ q = false :: (e c ++ q) := by
  rw [e, List.replicate_succ]; simp

theorem xx (P R : Board) (c d : ℕ) :
    g (P ++ (e (c + 1) ++ true :: true :: (e (d + 1) ++ R))) = g (P ++ e c) ^^^ g (e d ++ R) := by
  rw [e_snoc, ← List.append_assoc, d2, e_cons, d3]

theorem xx0 (P v : Board) (c : ℕ) :
    g (P ++ (e (c + 1) ++ true :: true :: v)) = g (P ++ e c) ^^^ g (true :: true :: v) := by
  rw [e_snoc, ← List.append_assoc, d2]

theorem r1 (P R : Board) (c d : ℕ) :
    g (P ++ (e (c + 1) ++ true :: (e (d + 2) ++ R))) ≠ g (P ++ e c) ^^^ g (e d ++ R) := by
  refine ne_of_reply ?_ (xx P R c d)
  have := mv (P ++ (e (c + 1) ++ [true])) 0 (d + 1) R (by simp [e, ← List.append_assoc])
  simpa [Nat.add_comm, Nat.add_left_comm] using this

theorem r1e (P : Board) (c : ℕ) :
    g (P ++ (e (c + 1) ++ true :: e 1)) ≠ g (P ++ e c) := by
  refine ne_of_reply (A'' := P ++ (e (c + 1) ++ true :: true :: [])) ?_ ?_
  · have := mv (P ++ (e (c + 1) ++ [true])) 0 0 [] (by simp [e, ← List.append_assoc])
    simpa using this
  · rw [xx0, g_full [true, true] rfl, Nat.xor_zero]

theorem r2 (P R : Board) (c d : ℕ) :
    g (P ++ (e (c + 2) ++ true :: (e (d + 1) ++ R))) ≠ g (P ++ e c) ^^^ g (e d ++ R) := by
  refine ne_of_reply ?_ (xx P R c d)
  have := mv P (c + 1) 0 (true :: (e (d + 1) ++ R)) (by rw [trail_e]; simp [e, List.replicate_succ])
  simpa using this

theorem r2' (R : Board) (d : ℕ) :
    g (e 1 ++ true :: (e (d + 1) ++ R)) ≠ g (e d ++ R) := by
  refine ne_of_reply (A'' := true :: true :: (e (d + 1) ++ R)) ?_ (by rw [e_cons, d3])
  have := mv [] 0 0 (true :: (e (d + 1) ++ R)) (by simp [e, List.replicate_succ])
  simpa using this

theorem r3 (P R : Board) (c d : ℕ) :
    g (P ++ (e c ++ true :: (e (d + 3) ++ R))) ≠
      g (P ++ (e c ++ [true])) ^^^ g (true :: (e (d + 1) ++ R)) := by
  refine ne_of_reply (A'' := (P ++ e c) ++ true :: false :: true :: (e (d + 1) ++ R)) ?_ ?_
  · have := mv (P ++ (e c ++ [true])) 1 (d + 1) R (by simp [← List.append_assoc])
    simpa [Nat.add_comm, Nat.add_left_comm, List.replicate_succ] using this
  · rw [d1]; simp

theorem r4 (P R : Board) (c d : ℕ) (h : trail (P ++ e c) ≤ 1) :
    g (P ++ (e (c + 2) ++ true :: (e d ++ R))) ≠
      g (P ++ (e c ++ [true])) ^^^ g (true :: (e d ++ R)) := by
  refine ne_of_reply (A'' := (P ++ e c) ++ true :: false :: true :: (e d ++ R)) ?_ ?_
  · have := mv P c 1 (true :: (e d ++ R)) (by simpa using h)
    simpa [Nat.add_comm, Nat.add_left_comm, List.replicate_succ] using this
  · rw [d1]; simp

/-! ### Moves of the two shapes of board -/

theorem opt_end {pre v A' : Board} {n : ℕ} (hn : 1 ≤ n) (hp : bl pre = 0)
    (h : Opt (pre ++ (e n ++ true :: v)) A') :
    (∃ c d, c + d + 1 = n ∧ trail (pre ++ e c) + lead (e d ++ true :: v) ≤ 1 ∧
      A' = pre ++ (e c ++ true :: (e d ++ true :: v))) ∨
    ∃ v', OptIn [false, true] [] v v' ∧ A' = pre ++ (e n ++ true :: v') := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases optIn_append.1 h with ⟨P', h1, -⟩ | ⟨Q, h1, rfl⟩
  · have := h1.bl; omega
  · rcases optIn_append.1 h1 with ⟨P', h2, rfl⟩ | ⟨Q', h2, rfl⟩
    · obtain ⟨c, d, h3, h4, rfl⟩ := optIn_e.1 h2
      exact Or.inl ⟨c, d, h3, by simpa using h4, by simp⟩
    · obtain ⟨v', h3, rfl⟩ := optIn_true.1 h2
      refine Or.inr ⟨v', h3.congr ?_ rfl, rfl⟩
      rw [trail_true, List.nil_append, trail_e]; rfl

theorem opt_end' {pre v v' : Board} {n : ℕ} (hn : 1 ≤ n) (h : OptIn [false, true] [] v v') :
    Opt (pre ++ (e n ++ true :: v)) (pre ++ (e n ++ true :: v')) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine optIn_append.2 (Or.inr ⟨_, optIn_append.2 (Or.inr ⟨_, optIn_true.2 ⟨v', ?_, rfl⟩, rfl⟩),
    rfl⟩)
  refine h.congr ?_ rfl
  rw [trail_true, List.nil_append, trail_e]; rfl

theorem opt_gap {u v A' : Board} {n : ℕ} (hn : 1 ≤ n)
    (h : Opt (u ++ true :: (e n ++ true :: v)) A') :
    (∃ u', OptIn [] [true, false] u u' ∧ A' = u' ++ true :: (e n ++ true :: v)) ∨
    (∃ c d, c + d + 1 = n ∧ trail (u ++ true :: e c) + lead (e d ++ true :: v) ≤ 1 ∧
      A' = u ++ true :: (e c ++ true :: (e d ++ true :: v))) ∨
    ∃ v', OptIn [false, true] [] v v' ∧ A' = u ++ true :: (e n ++ true :: v') := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases optIn_append.1 h with ⟨P', h1, rfl⟩ | ⟨Q, h1, rfl⟩
  · exact Or.inl ⟨P', h1.congr rfl (by simp [List.replicate_succ]), rfl⟩
  · right
    obtain ⟨Q', h5, rfl⟩ := optIn_true.1 h1
    rcases optIn_append.1 h5 with ⟨P', h2, rfl⟩ | ⟨Q', h2, rfl⟩
    · obtain ⟨c, d, h3, h4, rfl⟩ := optIn_e.1 h2
      exact Or.inl ⟨c, d, h3, by simpa using h4, by simp⟩
    · obtain ⟨v', h3, rfl⟩ := optIn_true.1 h2
      refine Or.inr ⟨v', h3.congr ?_ rfl, rfl⟩
      rw [trail_true, trail_e]; rfl

theorem opt_gap_u {u u' w : Board} {n : ℕ} (hn : 1 ≤ n) (h : OptIn [] [true, false] u u') :
    Opt (u ++ true :: (e n ++ w)) (u' ++ true :: (e n ++ w)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact optIn_append.2 (Or.inl ⟨u', h.congr rfl (by simp [List.replicate_succ]), rfl⟩)

theorem opt_gap_v {u v v' : Board} {n : ℕ} (hn : 1 ≤ n) (h : OptIn [false, true] [] v v') :
    Opt (u ++ true :: (e n ++ true :: v)) (u ++ true :: (e n ++ true :: v')) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine optIn_append.2 (Or.inr ⟨_, optIn_true.2 ⟨_, optIn_append.2 (Or.inr ⟨_,
    optIn_true.2 ⟨v', ?_, rfl⟩, rfl⟩), rfl⟩, rfl⟩)
  refine h.congr ?_ rfl
  rw [trail_true, trail_e]; rfl

/-- `[1XXv]` is an option of `[2Xv]`. -/
theorem w_ne {v : Board} (h : lead v = 0) : g (true :: true :: v) ≠ g (e 2 ++ true :: v) := by
  have h1 := g_ne (mv [] 1 0 (true :: v) (by simp [e, h, trail]))
  have h2 := xx0 [] v 0
  rw [g_full ([] ++ e 0) rfl, Nat.zero_xor] at h2
  simp only [List.nil_append, zero_add] at h1 h2
  have h3 : e 0 ++ true :: v = true :: v := rfl
  rw [h3, h2] at h1
  exact h1

/-- `[X1Xv]` is an option of `[2Xv]`. -/
theorem y_ne (v : Board) : g (true :: v) ≠ g (e 2 ++ true :: v) := by
  have h1 := g_ne (mv [] 0 1 (true :: v) (by simp [e, trail]))
  have h2 := d1 [] v
  rw [g_full ([] ++ [true]) rfl, Nat.zero_xor] at h2
  exact h2 ▸ h1

/-- Mirrors `w_ne`, `y_ne` for the board `[uX2]`. -/
theorem opt_two {v A' : Board} (h : Opt (e 2 ++ true :: v) A') :
    (lead v = 0 ∧ g A' = g (true :: true :: v)) ∨ g A' = g (true :: v) ∨
    ∃ v', OptIn [false, true] [] v v' ∧ A' = e 2 ++ true :: v' := by
  have h : Opt ([] ++ (e 2 ++ true :: v)) A' := h
  rcases opt_end (by omega) rfl h with ⟨c, d, h1, h2, rfl⟩ | h
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0) := by omega
    · right; left
      have h2 := d1 [] v
      rw [g_full ([] ++ [true]) rfl, Nat.zero_xor] at h2
      exact h2
    · left
      refine ⟨by simp [e] at h2; omega, ?_⟩
      have h2 := xx0 [] v 0
      rw [g_full ([] ++ e 0) rfl, Nat.zero_xor] at h2
      exact h2
  · exact Or.inr (Or.inr h)

/-! ### The two criteria -/

theorem x1 (K a b : ℕ) : (K ^^^ a % 2) ^^^ b % 2 = K ^^^ (a + b) % 2 := by
  rw [Nat.xor_assoc]; congr 1
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;> simp [h, h', Nat.add_mod]
theorem x2 (a b : ℕ) : a % 2 ^^^ b % 2 = (a + b) % 2 := by
  have := x1 0 a b; simpa using this
theorem x3 (K a b : ℕ) : a % 2 ^^^ (K ^^^ b % 2) = K ^^^ (a + b) % 2 := by
  rw [Nat.xor_comm, x1, Nat.add_comm]
theorem x4 (U K a b : ℕ) : (U ^^^ a % 2) ^^^ (K ^^^ b % 2) = U ^^^ K ^^^ (a + b) % 2 := by
  rw [← x2]; simp only [Nat.xor_assoc, Nat.xor_comm, Nat.xor_left_comm]
theorem x5 (U K a : ℕ) : (U ^^^ a % 2) ^^^ K = U ^^^ K ^^^ a % 2 := by
  rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_comm K]
theorem xi {K a b : ℕ} : K ^^^ a = K ^^^ b ↔ a = b := Nat.xor_right_inj
theorem xj {K a b : ℕ} : a ^^^ K = b ^^^ K ↔ a = b := Nat.xor_left_inj

/-- `g (pre [n X v]) = g [2 X v] ⊕ t`. -/
theorem crit_end {pre v : Board} {n t : ℕ} (hn : 2 ≤ n) (hp : bl pre = 0) (hp1 : trail pre ≤ 1)
    (h1 : g (pre ++ e (n - 2)) = t % 2)
    (h2 : g (pre ++ (e (n - 2) ++ [true])) = t % 2)
    (h3 : ∀ c d, c + d + 1 = n → 2 ≤ d →
      g (pre ++ (e c ++ true :: (e d ++ true :: v))) ≠ g (e 2 ++ true :: v) ^^^ t % 2)
    (h4 : ∀ v', OptIn [false, true] [] v v' →
      g (pre ++ (e n ++ true :: v')) = g (e 2 ++ true :: v') ^^^ t % 2)
    (h0 : t % 2 = 1 → ∃ c d, c + d + 1 = n ∧ (1 ≤ c ∨ pre = []) ∧ 1 ≤ d ∧
      g (pre ++ (e c ++ true :: (e d ++ true :: v))) = g (e 2 ++ true :: v)) :
    g (pre ++ (e n ++ true :: v)) = g (e 2 ++ true :: v) ^^^ t % 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel] at h1 h2
  have hW : g (pre ++ (e (n + 1) ++ true :: (e 0 ++ true :: v))) =
      t % 2 ^^^ g (true :: true :: v) := by
    have := xx0 pre v n
    rw [h1] at this; exact this
  have hY : g (pre ++ (e n ++ true :: (e 1 ++ true :: v))) = t % 2 ^^^ g (true :: v) := by
    have := d1 (pre ++ e n) v
    rw [List.append_assoc, List.append_assoc, h2] at this
    exact this
  have hWo : lead v = 0 → Opt (pre ++ (e (n + 2) ++ true :: v))
      (pre ++ (e (n + 1) ++ true :: (e 0 ++ true :: v))) := fun h =>
    mv pre (n + 1) 0 (true :: v) (by rw [trail_e]; simp [e, h])
  have hYo : Opt (pre ++ (e (n + 2) ++ true :: v))
      (pre ++ (e n ++ true :: (e 1 ++ true :: v))) := by
    refine mv pre n 1 (true :: v) ?_
    rw [lead_e]
    rcases n with _ | n
    · simpa using hp1
    · simp
  have := crit (A := pre ++ (e (n + 2) ++ true :: v)) (B := e 2 ++ true :: v) (C := [])
    (t := t % 2) (by omega) ?_ ?_ ?_ ?_
  · rwa [g_full [] rfl, Nat.xor_zero] at this
  · intro A' hA
    rw [g_full [] rfl, Nat.xor_zero]
    rcases opt_end (by omega) hp hA with ⟨c, d, h5, h6, rfl⟩ | ⟨v', h5, rfl⟩
    · obtain rfl | rfl | hd : d = 0 ∨ d = 1 ∨ 2 ≤ d := by omega
      · obtain rfl : c = n + 1 := by omega
        rw [hW, Nat.xor_comm, ne_eq, xj]
        exact w_ne (by simp [e] at h6; omega)
      · obtain rfl : c = n := by omega
        rw [hY, Nat.xor_comm, ne_eq, xj]
        exact y_ne v
      · exact h3 c d h5 hd
    · rw [h4 v' h5, ne_eq, xj]
      have := g_ne (opt_end' (pre := []) (n := 2) (by omega) h5)
      simpa using this
  · intro B' hB
    rw [g_full [] rfl, Nat.xor_zero]
    rcases opt_two hB with ⟨h5, h6⟩ | h6 | ⟨v', h5, rfl⟩
    · rw [h6, Nat.xor_comm, ← hW]; exact (g_ne (hWo h5)).symm
    · rw [h6, Nat.xor_comm, ← hY]; exact (g_ne hYo).symm
    · rw [← h4 v' h5]; exact (g_ne (opt_end' (by omega) h5)).symm
  · intro C' hC; have := hC.bl; simp at this
  · intro ht
    rw [g_full [] rfl, Nat.xor_zero]
    obtain ⟨c, d, h5, h6, h7, h8⟩ := h0 ht
    rw [← h8]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h7
    rw [← h5]
    refine (g_ne (mv pre c (d + 1) (true :: v) ?_)).symm
    rw [lead_e]
    rcases h6 with h6 | rfl
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h6
      rw [trail_e]; omega
    · rcases c with _ | c
      · simp [e]
      · rw [trail_e]; omega

/-- `g [u X n X v] = g [u X 2] ⊕ g [2 X v] ⊕ t`. -/
theorem crit_gap {u v : Board} {n t : ℕ} (hn : 4 ≤ n)
    (hL0 : g (e (n - 2) ++ true :: v) = g (e 2 ++ true :: v) ^^^ t % 2)
    (hL1 : g (true :: (e (n - 2) ++ true :: v)) = g (e 2 ++ true :: v) ^^^ t % 2)
    (hR0 : g (u ++ true :: e (n - 2)) = g (u ++ true :: e 2) ^^^ t % 2)
    (hR1 : g (u ++ true :: (e (n - 2) ++ [true])) = g (u ++ true :: e 2) ^^^ t % 2)
    (h3 : ∀ c d, c + d + 1 = n → 2 ≤ c → 2 ≤ d →
      g (u ++ true :: (e c ++ true :: (e d ++ true :: v))) ≠
        g (u ++ true :: e 2) ^^^ g (e 2 ++ true :: v) ^^^ t % 2)
    (hu : ∀ u', OptIn [] [true, false] u u' → g (u' ++ true :: (e n ++ true :: v)) =
        g (u' ++ true :: e 2) ^^^ g (e 2 ++ true :: v) ^^^ t % 2)
    (hv : ∀ v', OptIn [false, true] [] v v' → g (u ++ true :: (e n ++ true :: v')) =
        g (u ++ true :: e 2) ^^^ g (e 2 ++ true :: v') ^^^ t % 2)
    (h0 : t % 2 = 1 → ∃ c d, c + d + 1 = n ∧ 1 ≤ c ∧ 1 ≤ d ∧
      g (u ++ true :: (e c ++ true :: (e d ++ true :: v))) =
        g (u ++ true :: e 2) ^^^ g (e 2 ++ true :: v)) :
    g (u ++ true :: (e n ++ true :: v)) =
      g (u ++ true :: e 2) ^^^ g (e 2 ++ true :: v) ^^^ t % 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show n + 4 - 2 = n + 2 by omega] at hL0 hL1 hR0 hR1
  have hW : g (u ++ true :: (e (n + 3) ++ true :: (e 0 ++ true :: v))) =
      (g (u ++ true :: e 2) ^^^ t % 2) ^^^ g (true :: true :: v) := by
    have := xx0 (u ++ [true]) v (n + 2)
    rw [List.append_assoc, List.append_assoc] at this
    rw [← hR0]; exact this
  have hY : g (u ++ true :: (e (n + 2) ++ true :: (e 1 ++ true :: v))) =
      (g (u ++ true :: e 2) ^^^ t % 2) ^^^ g (true :: v) := by
    have := d1 (u ++ true :: e (n + 2)) v
    rw [List.append_assoc, List.append_assoc, List.cons_append, List.cons_append, hR1] at this
    exact this
  have hW' : g (u ++ true :: (e 0 ++ true :: (e (n + 3) ++ true :: v))) =
      g (u ++ [true, true]) ^^^ (g (e 2 ++ true :: v) ^^^ t % 2) := by
    have := dead (u ++ [true, true]) (e (n + 2) ++ true :: v)
      (by rw [show u ++ [true, true] = (u ++ [true]) ++ [true] by simp, trail_true, trail_true]; omega)
    rw [hL0] at this
    rw [← this, e_cons]; simp [e]
  have hY' : g (u ++ true :: (e 1 ++ true :: (e (n + 2) ++ true :: v))) =
      g (u ++ [true]) ^^^ (g (e 2 ++ true :: v) ^^^ t % 2) := by
    have := d1 u (e (n + 2) ++ true :: v)
    rw [hL1] at this; exact this
  have hWo : lead v = 0 → Opt (u ++ true :: (e (n + 4) ++ true :: v))
      (u ++ true :: (e (n + 3) ++ true :: (e 0 ++ true :: v))) := fun h => by
    have := mv (u ++ [true]) (n + 3) 0 (true :: v) (by rw [trail_e]; simp [e, h])
    simpa using this
  have hYo : Opt (u ++ true :: (e (n + 4) ++ true :: v))
      (u ++ true :: (e (n + 2) ++ true :: (e 1 ++ true :: v))) := by
    have := mv (u ++ [true]) (n + 2) 1 (true :: v) (by rw [trail_e, lead_e]; omega)
    simpa using this
  have hWo' : trail u = 0 → Opt (u ++ true :: (e (n + 4) ++ true :: v))
      (u ++ true :: (e 0 ++ true :: (e (n + 3) ++ true :: v))) := fun h => by
    have := mv (u ++ [true]) 0 (n + 3) (true :: v) (by rw [lead_e]; simp [e, h])
    simpa [Nat.add_comm, Nat.add_left_comm] using this
  have hYo' : Opt (u ++ true :: (e (n + 4) ++ true :: v))
      (u ++ true :: (e 1 ++ true :: (e (n + 2) ++ true :: v))) := by
    have := mv (u ++ [true]) 1 (n + 2) (true :: v) (by rw [trail_e, lead_e]; omega)
    simpa [Nat.add_comm, Nat.add_left_comm] using this
  have two : ∀ u, u ++ true :: e 2 = (e 2 ++ true :: u.reverse).reverse := by
    intro u; simp [e, List.replicate_succ]
  have revW : g (u ++ [true, true]) = g (true :: true :: u.reverse) := by
    rw [← g_rev]; simp
  have revY : g (u ++ [true]) = g (true :: u.reverse) := by
    rw [← g_rev]; simp
  have uW : trail u = 0 → g (u ++ [true, true]) ≠ g (u ++ true :: e 2) := fun h => by
    rw [revW, two, g_rev]; exact w_ne h
  have uY : g (u ++ [true]) ≠ g (u ++ true :: e 2) := by
    rw [revY, two, g_rev]; exact y_ne _
  refine crit (by omega) ?_ ?_ ?_ ?_
  · intro A' hA
    rcases opt_gap (by omega) hA with ⟨u', h5, rfl⟩ | ⟨c, d, h5, h6, rfl⟩ | ⟨v', h5, rfl⟩
    · rw [hu u' h5, ne_eq, xj, xj]
      have := g_ne (opt_gap_u (n := 2) (w := []) (by omega) h5)
      simpa using this
    · obtain rfl | rfl | hc : c = 0 ∨ c = 1 ∨ 2 ≤ c := by omega
      · obtain rfl : d = n + 3 := by omega
        rw [hW', ← Nat.xor_assoc, ne_eq, xj, xj]
        rw [lead_e] at h6
        exact uW (by simp [e] at h6; omega)
      · obtain rfl : d = n + 2 := by omega
        rw [hY', ← Nat.xor_assoc, ne_eq, xj, xj]
        exact uY
      obtain rfl | rfl | hd : d = 0 ∨ d = 1 ∨ 2 ≤ d := by omega
      · obtain rfl : c = n + 3 := by omega
        rw [hW, x5, ne_eq, xj, xi]
        exact w_ne (by simp [e] at h6; omega)
      · obtain rfl : c = n + 2 := by omega
        rw [hY, x5, ne_eq, xj, xi]
        exact y_ne v
      · exact h3 c d h5 hc hd
    · rw [hv v' h5, ne_eq, xj, xi]
      have := g_ne (opt_end' (pre := []) (n := 2) (by omega) h5)
      simpa using this
  · intro B' hB
    rw [two] at hB
    have hB := opt_rev hB
    rw [List.reverse_reverse] at hB
    rcases opt_two hB with ⟨h5, h6⟩ | h6 | ⟨v', h5, h6⟩
    · rw [g_rev, ← revW] at h6
      rw [h6, Nat.xor_assoc, ← hW']; exact (g_ne (hWo' h5)).symm
    · rw [g_rev, ← revY] at h6
      rw [h6, Nat.xor_assoc, ← hY']; exact (g_ne hYo').symm
    · have h7 : OptIn [] [true, false] u v'.reverse := by
        obtain ⟨p, q, h8, h9, rfl⟩ := h5
        refine ⟨q.reverse, p.reverse, ?_, ?_, by simp⟩
        · rw [← List.reverse_reverse u, h8]; simp
        · simp only [trail, List.reverse_append, List.append_nil, List.nil_append,
            List.reverse_reverse] at h9 ⊢
          have : lead (p.reverse ++ [true, false]) = lead (p.reverse ++ [true, false]) := rfl
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at h9
          omega
      have h8 : B' = v'.reverse ++ true :: e 2 := by
        rw [two, List.reverse_reverse, ← h6, List.reverse_reverse]
      rw [h8, ← hu _ h7]; exact (g_ne (opt_gap_u (by omega) h7)).symm
  · intro C' hC
    rcases opt_two hC with ⟨h5, h6⟩ | h6 | ⟨v', h5, rfl⟩
    · rw [h6, ← x5, ← hW]; exact (g_ne (hWo h5)).symm
    · rw [h6, ← x5, ← hY]; exact (g_ne hYo).symm
    · rw [← hv v' h5]; exact (g_ne (opt_gap_v (by omega) h5)).symm
  · intro ht
    obtain ⟨c, d, h5, h6, h7, h8⟩ := h0 ht
    rw [← h8]
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h6
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h7
    rw [← h5]
    have := g_ne (mv (u ++ [true]) (c + 1) (d + 1) (true :: v) (by rw [trail_e, lead_e]; omega))
    simpa using this.symm

/-! ### Reply lemmas with free indices -/

theorem R1 {P R : Board} {c d A B : ℕ} (hc : 1 ≤ c) (hd : 2 ≤ d)
    (hA : g (P ++ e (c - 1)) = A) (hB : g (e (d - 2) ++ R) = B) :
    g (P ++ (e c ++ true :: (e d ++ R))) ≠ A ^^^ B := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [← hA, ← hB]; exact r1 P R c d

theorem R2 {P R : Board} {c d A B : ℕ} (hc : 2 ≤ c) (hd : 1 ≤ d)
    (hA : g (P ++ e (c - 2)) = A) (hB : g (e (d - 1) ++ R) = B) :
    g (P ++ (e c ++ true :: (e d ++ R))) ≠ A ^^^ B := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [← hA, ← hB]; exact r2 P R c d

theorem R2' {R : Board} {d B : ℕ} (hd : 1 ≤ d) (hB : g (e (d - 1) ++ R) = B) :
    g (e 1 ++ true :: (e d ++ R)) ≠ B := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [← hB]; exact r2' R d

theorem R3 {P R : Board} {c d A B : ℕ} (hd : 3 ≤ d)
    (hA : g (P ++ (e c ++ [true])) = A) (hB : g (true :: (e (d - 2) ++ R)) = B) :
    g (P ++ (e c ++ true :: (e d ++ R))) ≠ A ^^^ B := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [← hA, ← hB]; exact r3 P R c d

theorem R4 {P R : Board} {c d A B : ℕ} (hc : 2 ≤ c) (h : trail (P ++ e (c - 2)) ≤ 1)
    (hA : g (P ++ (e (c - 2) ++ [true])) = A) (hB : g (true :: (e d ++ R)) = B) :
    g (P ++ (e c ++ true :: (e d ++ R))) ≠ A ^^^ B := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc
  rw [← hA, ← hB]; exact r4 P R c d h

theorem f1 {x K a b t : ℕ} (h : x ≠ a % 2 ^^^ (K ^^^ b % 2)) (e : (a + b) % 2 = t % 2) :
    x ≠ K ^^^ t % 2 := by rwa [x3, e] at h

theorem f2 {x U K a b t : ℕ} (h : x ≠ (U ^^^ a % 2) ^^^ (K ^^^ b % 2))
    (e : (a + b) % 2 = t % 2) : x ≠ U ^^^ K ^^^ t % 2 := by rwa [x4, e] at h

theorem f3 {x a b t : ℕ} (h : x ≠ a % 2 ^^^ b % 2) (e : (a + b) % 2 = t % 2) :
    x ≠ t % 2 := by rwa [x2, e] at h

theorem v1 {x K a t : ℕ} (h : x = K ^^^ a % 2) (e : a % 2 ≠ t % 2) : x ≠ K ^^^ t % 2 := by
  rwa [h, ne_eq, xi]

/-! ### Small boards -/

theorem g_X : g [true] = 0 := g_full _ rfl
theorem g_XX : g [true, true] = 0 := g_full _ rfl

theorem opt_e {A' : Board} {n : ℕ} (h : Opt (e n) A') :
    ∃ c d, c + d + 1 = n ∧ A' = e c ++ true :: e d := by
  obtain ⟨c, d, h1, -, h2⟩ := optIn_e.1 h
  exact ⟨c, d, h1, h2⟩

theorem opt_X {A' : Board} {n : ℕ} (h : Opt (true :: e n) A') :
    ∃ c d, c + d + 1 = n ∧ A' = true :: (e c ++ true :: e d) := by
  obtain ⟨Q, h2, rfl⟩ := optIn_true.1 h
  obtain ⟨c, d, h1, -, rfl⟩ := optIn_e.1 h2
  exact ⟨c, d, h1, rfl⟩

theorem opt_XnX {A' : Board} {n : ℕ} (h : Opt (true :: (e n ++ [true])) A') :
    ∃ c d, c + d + 1 = n ∧ A' = true :: (e c ++ true :: (e d ++ [true])) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := h.bl; simp at this
  rcases opt_end (pre := [true]) hn rfl h with ⟨c, d, h1, -, rfl⟩ | ⟨v', h1, -⟩
  · exact ⟨c, d, h1, rfl⟩
  · have := h1.bl; simp at this

theorem g_X1 : g (true :: e 1) = 1 := by
  refine g_of (fun A' h => ?_) fun m hm => ?_
  · obtain ⟨c, d, h1, rfl⟩ := opt_X h
    obtain ⟨rfl, rfl⟩ : c = 0 ∧ d = 0 := by omega
    rw [show true :: (e 0 ++ true :: e 0) = [true, true] by rfl, g_XX]; omega
  · obtain rfl : m = 0 := by omega
    exact ⟨[true, true], ⟨[true], [], rfl, by simp, rfl⟩, g_XX⟩

theorem g_e1 : g (e 1) = 1 := by
  refine g_of (fun A' h => ?_) fun m hm => ?_
  · obtain ⟨c, d, h1, rfl⟩ := opt_e h
    obtain ⟨rfl, rfl⟩ : c = 0 ∧ d = 0 := by omega
    rw [show e 0 ++ true :: e 0 = [true] by rfl, g_X]; omega
  · obtain rfl : m = 0 := by omega
    exact ⟨[true], ⟨[], [], rfl, by simp, rfl⟩, g_X⟩

theorem g_2X : g (e 2 ++ [true]) = 1 := by
  refine g_of (fun A' h => ?_) fun m hm => ?_
  · rcases opt_two h with ⟨-, h⟩ | h | ⟨v', h, -⟩
    · rw [h, g_XX]; omega
    · rw [h, g_X]; omega
    · have := h.bl; simp at this
  · obtain rfl : m = 0 := by omega
    have := w_ne (v := []) rfl
    refine ⟨e 1 ++ true :: (e 0 ++ [true]), mv [] 1 0 [true] (by simp [e, trail]), ?_⟩
    have := xx0 [] [] 0
    rw [g_full ([] ++ e 0) rfl, g_XX] at this
    exact this

theorem g_X2 : g (true :: e 2) = 1 := by
  rw [← g_2X, ← g_rev]; rfl

theorem g_2X2 : g (e 2 ++ true :: e 2) = 0 := by
  have h1 : g (true :: true :: e 2) = 1 := (d3 (e 1)).trans g_e1
  refine g_of (fun A' h => ?_) (by omega)
  rcases opt_two h with ⟨-, h0⟩ | h0 | ⟨v', h0, rfl⟩
  · rw [h0, h1]; omega
  · rw [h0, g_X2]; omega
  · have h2 := opt_end' (pre := []) (n := 2) (by omega) h0
    obtain ⟨c, d, h4, -, rfl⟩ := optIn_e.1 h0
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0) := by omega
    · have h5 := xx [] (e 0) 1 0
      have h7 : g ([] ++ e 1) = 1 := g_e1
      have h8 : g (e 0 ++ e 0) = 0 := g_full _ rfl
      rw [h7, h8] at h5
      have h9 : g (e 2 ++ true :: (e 0 ++ true :: e 1)) = 1 := h5
      show g (e 2 ++ true :: (e 0 ++ true :: e 1)) ≠ 0
      rw [h9]; omega
    · have h5 := d1 (e 2) []
      rw [g_2X, g_X] at h5
      show g (e 2 ++ true :: false :: true :: []) ≠ 0
      rw [h5]; decide

/-! ### The laws -/

theorem x6 (K a b : ℕ) : a % 2 ^^^ K ^^^ b % 2 = K ^^^ (a + b) % 2 := by
  rw [Nat.xor_assoc, x3]


/-- Values of the empty strips (Theorem 4.4 of the paper; here a case of `inverse_kcross_odd`). -/
structure Eps : Prop where
  z : ∀ n, n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3 → g (e n) = (n / 5) % 2
  o : ∀ n, n % 5 = 1 ∨ n % 5 = 4 → g (e n) = (n / 5 + 1) % 2

/-- The laws for boards with fewer than `N` empty cells; `u`, `v` are arbitrary. -/
structure Laws (N : ℕ) : Prop where
  m2 : ∀ n v, n % 5 = 2 → n + bl v < N →
    g (e n ++ true :: v) = g (e 2 ++ true :: v) ^^^ (n / 5) % 2
  m3 : ∀ n v, n % 5 = 3 → n + bl v < N →
    g (e n ++ true :: v) = g (e 2 ++ true :: v) ^^^ (n / 5 + 1) % 2
  m5 : ∀ n v, n % 5 = 0 → 5 ≤ n → n + bl v < N →
    g (e n ++ true :: v) = g (e 2 ++ true :: v) ^^^ (n / 5 + 1) % 2
  b2 : ∀ n v, n % 5 = 2 → n + bl v < N →
    g (true :: (e n ++ true :: v)) = g (e 2 ++ true :: v) ^^^ (n / 5) % 2
  s : ∀ n u v, n % 5 = 4 → bl u + n + bl v < N →
    g (u ++ true :: (e n ++ true :: v)) =
      g (u ++ true :: e 2) ^^^ g (e 2 ++ true :: v) ^^^ (n / 5) % 2
  n1 : ∀ n, n % 5 = 1 → n < N → g (true :: e n) = (n / 5 + 1) % 2
  q5 : ∀ n, n % 5 = 0 → n < N → g (true :: (e n ++ [true])) = (n / 5) % 2

namespace Laws

variable {N : ℕ}

theorem two (u : Board) (n : ℕ) : g (u ++ true :: e n) = g (e n ++ true :: u.reverse) := by
  rw [← g_rev]; simp

variable (L : Laws N)
include L

/-- `[n X]`, `n % 5 ∈ {0, 3}`. -/
theorem a03 {n : ℕ} (h : n % 5 = 0 ∨ n % 5 = 3) (hN : n < N) :
    g (e n ++ [true]) = (n / 5) % 2 := by
  rcases h with h | h
  · rcases Nat.lt_or_ge n 5 with h5 | h5
    · obtain rfl : n = 0 := by omega
      exact g_X
    · rw [L.m5 n [] h h5 (by simpa using hN), g_2X, show 1 = 1 % 2 from rfl, x2]; omega
  · rw [L.m3 n [] h (by simpa using hN), g_2X, show 1 = 1 % 2 from rfl, x2]; omega

/-- `[n X]`, `n % 5 ∈ {1, 2}`. -/
theorem a12 {n : ℕ} (h : n % 5 = 1 ∨ n % 5 = 2) (hN : n < N) :
    g (e n ++ [true]) = (n / 5 + 1) % 2 := by
  rcases h with h | h
  · rw [← L.n1 n h hN, ← g_rev]; simp
  · rw [L.m2 n [] h (by simpa using hN), g_2X, show 1 = 1 % 2 from rfl, x2]; omega

theorem x03 {n : ℕ} (h : n % 5 = 0 ∨ n % 5 = 3) (hN : n < N) :
    g (true :: e n) = (n / 5) % 2 := by
  rw [← L.a03 h hN, ← g_rev]; simp

theorem x12 {n : ℕ} (h : n % 5 = 1 ∨ n % 5 = 2) (hN : n < N) :
    g (true :: e n) = (n / 5 + 1) % 2 := by
  rw [← L.a12 h hN, ← g_rev]; simp

/-- `[X n X v]`, `n % 5 = 4`. -/
theorem x4 {n : ℕ} (v : Board) (h : n % 5 = 4) (hN : n + bl v < N) :
    g (true :: (e n ++ true :: v)) = g (e 2 ++ true :: v) ^^^ (n / 5 + 1) % 2 := by
  have := L.s n [] v h (by simpa using hN)
  rw [List.nil_append, List.nil_append, g_X2] at this
  rw [this, show 1 = 1 % 2 from rfl, x6, Nat.add_comm]

/-- `[X n X]`, `n % 5 = 2`. -/
theorem q2 {n : ℕ} (h : n % 5 = 2) (hN : n < N) :
    g (true :: (e n ++ [true])) = (n / 5 + 1) % 2 := by
  rw [L.b2 n [] h (by simpa using hN), g_2X, show 1 = 1 % 2 from rfl, x2, Nat.add_comm]

theorem s4 {pre v : Board} {c d a : ℕ} (hd : d % 5 = 4) (hN : bl pre + c + d + bl v < N)
    (ha : g (pre ++ (e c ++ true :: e 2)) = a % 2) :
    g (pre ++ (e c ++ true :: (e d ++ true :: v))) = g (e 2 ++ true :: v) ^^^ (a + d / 5) % 2 := by
  have := L.s d (pre ++ e c) v hd (by simpa using hN)
  simp only [List.append_assoc] at this
  rw [this, ha, x6]

end Laws

theorem step_m2 {N : ℕ} (E : Eps) (L : Laws N) (n : ℕ) (v : Board) (h : n % 5 = 2)
    (hN : n + bl v = N)
    (h4 : ∀ v', OptIn [false, true] [] v v' →
      g ([] ++ (e n ++ true :: v')) = g (e 2 ++ true :: v') ^^^ (n / 5) % 2) :
    g ([] ++ (e n ++ true :: v)) = g (e 2 ++ true :: v) ^^^ (n / 5) % 2 := by
  refine crit_end (by omega) rfl (by simp) ?_ ?_ ?_ h4 ?_
  · rw [List.nil_append, E.z _ (by omega)]; omega
  · rw [List.nil_append, L.a03 (by omega) (by omega)]; omega
  · intro c d h1 hd
    have hr : c % 5 = 0 ∨ c % 5 = 1 ∨ c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4 := by omega
    rcases hr with r | r | r | r | r
    · exact f1 (R3 (by omega) (L.a03 (by omega) (by omega)) (L.x4 v (by omega) (by omega)))
        (by omega)
    · exact f1 (R1 (by omega) (by omega) (E.z (c - 1) (by omega))
        (L.m3 (d - 2) v (by omega) (by omega))) (by omega)
    · refine v1 (L.s4 (pre := []) (a := c / 5) (by omega) (by simp; omega) ?_) (by omega)
      rw [List.nil_append, L.m2 c (e 2) r (by simp; omega), g_2X2, Nat.zero_xor]
    · exact f1 (R2 (by omega) (by omega) (E.o (c - 2) (by omega))
        (L.m2 (d - 1) v (by omega) (by omega))) (by omega)
    · exact f1 (R4 (by omega) (by rw [show c - 2 = c - 3 + 1 by omega, trail_e]; omega)
        (L.a12 (by omega) (by omega)) (L.b2 d v (by omega) (by omega))) (by omega)
  · intro ht
    refine ⟨2, n - 3, by omega, Or.inl (by omega), by omega, ?_⟩
    rw [L.s4 (pre := []) (a := 0) (by omega) (by simp; omega) (by simpa using g_2X2)]
    rw [show (0 + (n - 3) / 5) % 2 = 0 by omega, Nat.xor_zero]

theorem step_m3 {N : ℕ} (E : Eps) (L : Laws N) (n : ℕ) (v : Board) (h : n % 5 = 3)
    (hN : n + bl v = N)
    (h4 : ∀ v', OptIn [false, true] [] v v' →
      g ([] ++ (e n ++ true :: v')) = g (e 2 ++ true :: v') ^^^ (n / 5 + 1) % 2) :
    g ([] ++ (e n ++ true :: v)) = g (e 2 ++ true :: v) ^^^ (n / 5 + 1) % 2 := by
  have h02 : ∀ d, d % 5 = 2 → d + bl v < N → g ([] ++ (e 0 ++ true :: (e d ++ true :: v))) =
      g (e 2 ++ true :: v) ^^^ (d / 5) % 2 := fun d h1 h2 => L.b2 d v h1 h2
  refine crit_end (by omega) rfl (by simp) ?_ ?_ ?_ h4 ?_
  · rw [List.nil_append, E.o _ (by omega)]; omega
  · rw [List.nil_append, L.a12 (by omega) (by omega)]; omega
  · intro c d h1 hd
    have hr : c = 0 ∨ (c % 5 = 0 ∧ 5 ≤ c) ∨ c = 1 ∨ (c % 5 = 1 ∧ 6 ≤ c) ∨
      c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4 := by omega
    rcases hr with rfl | r | rfl | r | r | r | r
    · exact v1 (h02 d (by omega) (by omega)) (by omega)
    · exact f1 (R4 (by omega) (by rw [show c - 2 = c - 3 + 1 by omega, trail_e]; omega)
        (L.a03 (by omega) (by omega)) (L.b2 d v (by omega) (by omega))) (by omega)
    · have := R2' (d := d) (by omega) (L.m5 (d - 1) v (by omega) (by omega) (by omega))
      rwa [show ((d - 1) / 5 + 1) % 2 = (n / 5 + 1) % 2 by omega] at this
    · exact f1 (R2 (by omega) (by omega) (E.o (c - 2) (by omega))
        (L.m5 (d - 1) v (by omega) (by omega) (by omega))) (by omega)
    · exact f1 (R1 (by omega) (by omega) (E.o (c - 1) (by omega))
        (L.m3 (d - 2) v (by omega) (by omega))) (by omega)
    · refine v1 (L.s4 (pre := []) (a := c / 5 + 1) (by omega) (by simp; omega) ?_) (by omega)
      rw [List.nil_append, L.m3 c (e 2) r (by simp; omega), g_2X2, Nat.zero_xor]
    · exact f1 (R2 (by omega) (by omega) (E.z (c - 2) (by omega))
        (L.m2 (d - 1) v (by omega) (by omega))) (by omega)
  · intro ht
    rcases Nat.lt_or_ge n 5 with h5 | h5
    · obtain rfl : n = 3 := by omega
      refine ⟨0, 2, rfl, Or.inr rfl, by omega, ?_⟩
      rw [h02 2 rfl (by omega)]; simp
    · refine ⟨3, n - 4, by omega, Or.inl (by omega), by omega, ?_⟩
      rw [L.s4 (pre := []) (a := 1) (by omega) (by simp; omega) ?_]
      · rw [show (1 + (n - 4) / 5) % 2 = 0 by omega, Nat.xor_zero]
      · rw [List.nil_append, L.m3 3 (e 2) rfl (by simp; omega), g_2X2]; rfl

theorem step_m5 {N : ℕ} (E : Eps) (L : Laws N) (n : ℕ) (v : Board) (h : n % 5 = 0) (h5 : 5 ≤ n)
    (hN : n + bl v = N)
    (h4 : ∀ v', OptIn [false, true] [] v v' →
      g ([] ++ (e n ++ true :: v')) = g (e 2 ++ true :: v') ^^^ (n / 5 + 1) % 2) :
    g ([] ++ (e n ++ true :: v)) = g (e 2 ++ true :: v) ^^^ (n / 5 + 1) % 2 := by
  refine crit_end (by omega) rfl (by simp) ?_ ?_ ?_ h4 ?_
  · rw [List.nil_append, E.z _ (by omega)]; omega
  · rw [List.nil_append, L.a03 (by omega) (by omega)]; omega
  · intro c d h1 hd
    have hr : c = 0 ∨ (c % 5 = 0 ∧ 5 ≤ c) ∨ c = 1 ∨ (c % 5 = 1 ∧ 6 ≤ c) ∨
      c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4 := by omega
    rcases hr with rfl | r | rfl | r | r | r | r
    · refine v1 (L.s4 (pre := []) (a := 1) (by omega) (by simp; omega) ?_) (by omega)
      exact g_X2
    · refine v1 (L.s4 (pre := []) (a := c / 5 + 1) (by omega) (by simp; omega) ?_) (by omega)
      rw [List.nil_append, L.m5 c (e 2) r.1 r.2 (by simp; omega), g_2X2, Nat.zero_xor]
    · have := R2' (d := d) (by omega) (L.m2 (d - 1) v (by omega) (by omega))
      rwa [show ((d - 1) / 5) % 2 = (n / 5 + 1) % 2 by omega] at this
    · exact f1 (R2 (by omega) (by omega) (E.o (c - 2) (by omega))
        (L.m2 (d - 1) v (by omega) (by omega))) (by omega)
    · refine f1 (R4 (by omega) ?_ (L.a03 (by omega) (by omega)) (L.b2 d v (by omega) (by omega)))
        (by omega)
      rcases Nat.lt_or_ge c 3 with h3 | h3
      · obtain rfl : c = 2 := by omega
        simp [e]
      · rw [show c - 2 = c - 3 + 1 by omega, trail_e]; omega
    · exact f1 (R3 (by omega) (L.a03 (by omega) (by omega)) (L.x4 v (by omega) (by omega)))
        (by omega)
    · exact f1 (R1 (by omega) (by omega) (E.z (c - 1) (by omega))
        (L.m3 (d - 2) v (by omega) (by omega))) (by omega)
  · intro ht
    refine ⟨5, n - 6, by omega, Or.inl (by omega), by omega, ?_⟩
    rw [L.s4 (pre := []) (a := 0) (by omega) (by simp; omega) ?_]
    · rw [show (0 + (n - 6) / 5) % 2 = 0 by omega, Nat.xor_zero]
    · rw [List.nil_append, L.m5 5 (e 2) rfl (by omega) (by simp; omega), g_2X2]; rfl

theorem step_b2 {N : ℕ} (L : Laws N) (n : ℕ) (v : Board) (h : n % 5 = 2)
    (hN : n + bl v = N)
    (h4 : ∀ v', OptIn [false, true] [] v v' →
      g ([true] ++ (e n ++ true :: v')) = g (e 2 ++ true :: v') ^^^ (n / 5) % 2) :
    g ([true] ++ (e n ++ true :: v)) = g (e 2 ++ true :: v) ^^^ (n / 5) % 2 := by
  refine crit_end (by omega) rfl (by simp) ?_ ?_ ?_ h4 ?_
  · rw [List.singleton_append, L.x03 (by omega) (by omega)]; omega
  · rw [List.singleton_append, L.q5 _ (by omega) (by omega)]; omega
  · intro c d h1 hd
    have hr : c = 0 ∨ (c % 5 = 0 ∧ 5 ≤ c) ∨ c % 5 = 1 ∨
      c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4 := by omega
    rcases hr with rfl | r | r | r | r | r
    · refine v1 (a := (d - 1) / 5 + 1) ?_ (by omega)
      rw [← L.m5 (d - 1) v (by omega) (by omega) (by omega)]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
      have := d3 (e d ++ true :: v)
      rw [← e_cons] at this
      exact this
    · exact f1 (R2 (P := [true]) (by omega) (by omega) (L.x03 (n := c - 2) (by omega) (by omega))
        (L.m5 (d - 1) v (by omega) (by omega) (by omega))) (by omega)
    · exact f1 (R1 (P := [true]) (by omega) (by omega) (L.x03 (n := c - 1) (by omega) (by omega))
        (L.m3 (d - 2) v (by omega) (by omega))) (by omega)
    · refine v1 (L.s4 (pre := [true]) (a := c / 5) (by omega) (by simp; omega) ?_) (by omega)
      rw [List.singleton_append, L.b2 c (e 2) r (by simp; omega), g_2X2, Nat.zero_xor]
    · exact f1 (R2 (P := [true]) (by omega) (by omega) (L.x12 (n := c - 2) (by omega) (by omega))
        (L.m2 (d - 1) v (by omega) (by omega))) (by omega)
    · exact f1 (R4 (P := [true]) (by omega)
        (by rw [show c - 2 = c - 3 + 1 by omega, trail_e]; omega)
        (L.q2 (n := c - 2) (by omega) (by omega)) (L.b2 d v (by omega) (by omega))) (by omega)
  · intro ht
    refine ⟨2, n - 3, by omega, Or.inl (by omega), by omega, ?_⟩
    rw [L.s4 (pre := [true]) (a := 0) (by omega) (by simp; omega) ?_]
    · rw [show (0 + (n - 3) / 5) % 2 = 0 by omega, Nat.xor_zero]
    · rw [List.singleton_append, L.b2 2 (e 2) rfl (by simp; omega), g_2X2]; rfl

theorem uc (u w : Board) : u ++ true :: w = (u ++ [true]) ++ w := by simp

theorem bl_ex (d : ℕ) (v : Board) : bl (e d ++ true :: v) = d + bl v := by simp [bl]

theorem bl_rev (u : Board) : bl u.reverse = bl u := by simp [bl]

namespace Laws

variable {N : ℕ} (L : Laws N)
include L

theorem ru2 {m : ℕ} (u : Board) (h : m % 5 = 2) (hN : bl u + m < N) :
    g (u ++ true :: e m) = g (u ++ true :: e 2) ^^^ (m / 5) % 2 := by
  rw [two, two u 2, L.m2 m _ h (by rw [bl_rev]; omega)]

theorem ru3 {m : ℕ} (u : Board) (h : m % 5 = 3) (hN : bl u + m < N) :
    g (u ++ true :: e m) = g (u ++ true :: e 2) ^^^ (m / 5 + 1) % 2 := by
  rw [two, two u 2, L.m3 m _ h (by rw [bl_rev]; omega)]

theorem rb2 {m : ℕ} (u : Board) (h : m % 5 = 2) (hN : bl u + m < N) :
    g (u ++ true :: (e m ++ [true])) = g (u ++ true :: e 2) ^^^ (m / 5) % 2 := by
  rw [two u 2, ← L.b2 m _ h (by rw [bl_rev]; omega), ← g_rev]; simp

theorem rb4 {m : ℕ} (u : Board) (h : m % 5 = 4) (hN : bl u + m < N) :
    g (u ++ true :: (e m ++ [true])) = g (u ++ true :: e 2) ^^^ (m / 5 + 1) % 2 := by
  rw [L.s m u [] h (by simpa using hN), g_2X, show 1 = 1 % 2 from rfl, x1, Nat.add_comm]

end Laws

theorem step_s {N : ℕ} (L : Laws N) (n : ℕ) (u v : Board) (h : n % 5 = 4)
    (hN : bl u + n + bl v = N)
    (hu : ∀ u', OptIn [] [true, false] u u' → g (u' ++ true :: (e n ++ true :: v)) =
        g (u' ++ true :: e 2) ^^^ g (e 2 ++ true :: v) ^^^ (n / 5) % 2)
    (hv : ∀ v', OptIn [false, true] [] v v' → g (u ++ true :: (e n ++ true :: v')) =
        g (u ++ true :: e 2) ^^^ g (e 2 ++ true :: v') ^^^ (n / 5) % 2) :
    g (u ++ true :: (e n ++ true :: v)) =
      g (u ++ true :: e 2) ^^^ g (e 2 ++ true :: v) ^^^ (n / 5) % 2 := by
  have h44 : ∀ c d, c % 5 = 4 → d % 5 = 4 → c + d + 1 = n →
      g (u ++ true :: (e c ++ true :: (e d ++ true :: v))) =
        g (u ++ true :: e 2) ^^^ g (e 2 ++ true :: v) ^^^ (d / 5 + c / 5) % 2 := by
    intro c d hc hd h1
    rw [L.s c u (e d ++ true :: v) hc (by rw [bl_ex]; omega)]
    have := L.s4 (pre := []) (c := 2) (v := v) (a := 0) hd
      (by rw [show bl [] = 0 from rfl]; omega) (by simpa using g_2X2)
    rw [List.nil_append, zero_add] at this
    rw [this, ← Nat.xor_assoc, x1]
  refine crit_gap (by omega) ?_ ?_ ?_ ?_ ?_ hu hv ?_
  · rw [L.m2 _ v (by omega) (by omega)]; congr 2; omega
  · rw [L.b2 _ v (by omega) (by omega)]; congr 2; omega
  · rw [L.ru2 u (by omega) (by omega)]; congr 2; omega
  · rw [L.rb2 u (by omega) (by omega)]; congr 2; omega
  · intro c d h1 hc hd
    have hr : c % 5 = 0 ∨ c % 5 = 1 ∨ c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4 := by omega
    rcases hr with r | r | r | r | r
    · rw [uc]
      exact f2 (R2 (by omega) (by omega) (by rw [← uc]; exact L.ru3 u (by omega) (by omega))
        (L.m2 (d - 1) v (by omega) (by omega))) (by omega)
    · rw [uc]
      exact f2 (R4 (by omega) (by rw [show c - 2 = c - 3 + 1 by omega, trail_e]; omega)
        (by rw [← uc]; exact L.rb4 u (by omega) (by omega))
        (L.b2 d v (by omega) (by omega))) (by omega)
    · rw [uc]
      exact f2 (R3 (by omega) (by rw [← uc]; exact L.rb2 u (by omega) (by omega))
        (L.x4 v (by omega) (by omega))) (by omega)
    · rw [uc]
      exact f2 (R1 (by omega) (by omega) (by rw [← uc]; exact L.ru2 u (by omega) (by omega))
        (L.m3 (d - 2) v (by omega) (by omega))) (by omega)
    · rw [h44 c d r (by omega) h1, ne_eq, xi]; omega
  · intro ht
    refine ⟨4, n - 5, by omega, by omega, by omega, ?_⟩
    rw [h44 4 (n - 5) rfl (by omega) (by omega)]
    rw [show ((n - 5) / 5 + 4 / 5) % 2 = 0 by omega, Nat.xor_zero]

theorem en (n : ℕ) : e n = e n ++ [] := by simp

theorem step_n1 {N : ℕ} (E : Eps) (L : Laws N) (n : ℕ) (h : n % 5 = 1) (hN : n = N) :
    g (true :: e n) = (n / 5 + 1) % 2 := by
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · obtain rfl : n = 1 := by omega
    exact g_X1
  have h23 : ∀ c d, c % 5 = 2 → d % 5 = 3 → c + d + 1 = n →
      g (true :: (e c ++ true :: e d)) = (d / 5 + 1 + c / 5) % 2 := by
    intro c d hc hd h1
    rw [L.b2 c (e d) hc (by simp; omega), ← g_rev]
    have := L.m3 d (e 2) hd (by simp; omega)
    rw [g_2X2, Nat.zero_xor] at this
    rw [show (e 2 ++ true :: e d).reverse = e d ++ true :: e 2 by
      rw [List.reverse_append, List.reverse_cons, List.reverse_replicate, List.reverse_replicate]; simp only [List.append_assoc, List.singleton_append], this, x2]
  refine g_of (fun A' hA => ?_) fun m hm => ?_
  · obtain ⟨c, d, h1, rfl⟩ := opt_X hA
    have hr : c = 0 ∨ d = 0 ∨ (c % 5 = 0 ∧ 5 ≤ c ∧ 1 ≤ d) ∨ c % 5 = 1 ∨
      c % 5 = 2 ∨ c % 5 = 3 ∨ (c % 5 = 4 ∧ d = 1) ∨ (c % 5 = 4 ∧ 2 ≤ d) := by omega
    rcases hr with rfl | rfl | r | r | r | r | r | r
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
      rw [show true :: (e 0 ++ true :: e (d + 1)) = true :: true :: false :: e d by
        simp [e, List.replicate_succ], d3, E.o d (by omega)]
      omega
    · rw [show true :: (e c ++ true :: e 0) = true :: (e c ++ [true]) by rfl,
        L.q5 c (by omega) (by omega)]
      omega
    · rw [en d]
      exact f3 (R2 (P := [true]) (by omega) (by omega) (L.x03 (n := c - 2) (by omega) (by omega))
        (by rw [← en]; exact E.o (d - 1) (by omega))) (by omega)
    · rw [en d]
      exact f3 (R1 (P := [true]) (by omega) (by omega) (L.x03 (n := c - 1) (by omega) (by omega))
        (by rw [← en]; exact E.z (d - 2) (by omega))) (by omega)
    · rw [h23 c d r (by omega) h1]; omega
    · rw [en d]
      exact f3 (R2 (P := [true]) (by omega) (by omega) (L.x12 (n := c - 2) (by omega) (by omega))
        (by rw [← en]; exact E.o (d - 1) (by omega))) (by omega)
    · obtain ⟨r, rfl⟩ := r
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ c by omega)
      have := r1e [true] c
      rw [show [true] ++ e c = true :: e c from rfl, L.x03 (n := c) (by omega) (by omega)] at this
      rwa [show (n / 5 + 1) % 2 = (c / 5) % 2 by omega]
    · rw [en d]
      exact f3 (R1 (P := [true]) (by omega) (by omega) (L.x03 (n := c - 1) (by omega) (by omega))
        (by rw [← en]; exact E.o (d - 2) (by omega))) (by omega)
  · refine ⟨true :: (e 2 ++ true :: e (n - 3)), ?_, ?_⟩
    · have := mv [true] 2 (n - 3) [] (by
        rw [show n - 3 = n - 4 + 1 by omega, lead_e, trail_e]; omega)
      rw [show 2 + (n - 3) + 1 = n by omega] at this
      simpa using this
    · rw [h23 2 (n - 3) rfl (by omega) (by omega)]; omega

theorem step_q5 {N : ℕ} (L : Laws N) (n : ℕ) (h : n % 5 = 0) (hN : n = N) :
    g (true :: (e n ++ [true])) = (n / 5) % 2 := by
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · obtain rfl : n = 0 := by omega
    exact g_XX
  have h22 : ∀ c d, c % 5 = 2 → d % 5 = 2 → c + d + 1 = n →
      g (true :: (e c ++ true :: (e d ++ [true]))) = (d / 5 + c / 5) % 2 := by
    intro c d hc hd h1
    rw [L.b2 c (e d ++ [true]) hc (by simp; omega), ← g_rev]
    have := L.b2 d (e 2) hd (by simp; omega)
    rw [g_2X2, Nat.zero_xor] at this
    rw [show (e 2 ++ true :: (e d ++ [true])).reverse = true :: (e d ++ true :: e 2) by
      rw [List.reverse_append, List.reverse_cons, List.reverse_append, List.reverse_replicate, List.reverse_replicate]; simp only [List.append_assoc, List.reverse_singleton, List.cons_append, List.nil_append],
      this, x2]
  refine g_of (fun A' hA => ?_) fun m hm => ?_
  · obtain ⟨c, d, h1, rfl⟩ := opt_XnX hA
    have hr : c = 0 ∨ d = 0 ∨ (c % 5 = 0 ∧ 5 ≤ c ∧ 1 ≤ d) ∨ c % 5 = 1 ∨
      c % 5 = 2 ∨ c % 5 = 3 ∨ (c % 5 = 4 ∧ 2 ≤ d) := by omega
    rcases hr with rfl | rfl | r | r | r | r | r
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
      rw [show true :: (e 0 ++ true :: (e (d + 1) ++ [true])) =
        true :: true :: false :: (e d ++ [true]) by
        simp [e, List.replicate_succ], d3, L.a03 (n := d) (by omega) (by omega)]
      omega
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ c by omega)
      have := xx0 [true] [] c
      rw [g_XX, Nat.xor_zero, show [true] ++ e c = true :: e c from rfl, L.x03 (n := c) (by omega) (by omega)] at this
      rw [show true :: (e (c + 1) ++ true :: (e 0 ++ [true])) =
        [true] ++ (e (c + 1) ++ true :: true :: []) by rfl, this]
      omega
    · exact f3 (R2 (P := [true]) (by omega) (by omega) (L.x03 (n := c - 2) (by omega) (by omega))
        (L.a03 (n := d - 1) (by omega) (by omega))) (by omega)
    · exact f3 (R1 (P := [true]) (by omega) (by omega) (L.x03 (n := c - 1) (by omega) (by omega))
        (L.a12 (n := d - 2) (by omega) (by omega))) (by omega)
    · rw [h22 c d r (by omega) h1]; omega
    · exact f3 (R2 (P := [true]) (by omega) (by omega) (L.x12 (n := c - 2) (by omega) (by omega))
        (L.a03 (n := d - 1) (by omega) (by omega))) (by omega)
    · exact f3 (R1 (P := [true]) (by omega) (by omega) (L.x03 (n := c - 1) (by omega) (by omega))
        (L.a03 (n := d - 2) (by omega) (by omega))) (by omega)
  · refine ⟨true :: (e 2 ++ true :: (e (n - 3) ++ [true])), ?_, ?_⟩
    · have := mv [true] 2 (n - 3) [true] (by
        rw [show n - 3 = n - 4 + 1 by omega, lead_e, trail_e]; omega)
      rw [show 2 + (n - 3) + 1 = n by omega] at this
      simpa using this
    · rw [h22 2 (n - 3) rfl (by omega) (by omega)]; omega

theorem laws (E : Eps) (N : ℕ) : Laws N := by
  induction N with
  | zero => constructor <;> intros <;> omega
  | succ N L =>
    refine ⟨fun n v h hN => ?_, fun n v h hN => ?_, fun n v h h5 hN => ?_, fun n v h hN => ?_,
      fun n u v h hN => ?_, fun n h hN => ?_, fun n h hN => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hN with h1 | h1
      · exact L.m2 n v h h1
      · exact step_m2 E L n v h h1 fun v' hv => L.m2 n v' h (by have := hv.bl; omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hN with h1 | h1
      · exact L.m3 n v h h1
      · exact step_m3 E L n v h h1 fun v' hv => L.m3 n v' h (by have := hv.bl; omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hN with h1 | h1
      · exact L.m5 n v h h5 h1
      · exact step_m5 E L n v h h5 h1 fun v' hv => L.m5 n v' h h5 (by have := hv.bl; omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hN with h1 | h1
      · exact L.b2 n v h h1
      · exact step_b2 L n v h h1 fun v' hv => L.b2 n v' h (by have := hv.bl; omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hN with h1 | h1
      · exact L.s n u v h h1
      · exact step_s L n u v h h1 (fun u' hu => L.s n u' v h (by have := hu.bl; omega))
          fun v' hv => L.s n u v' h (by have := hv.bl; omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hN with h1 | h1
      · exact L.n1 n h h1
      · exact step_n1 E L n h h1
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hN with h1 | h1
      · exact L.q5 n h h1
      · exact step_q5 L n h h1

/-! ### A verified table checker -/

/-- A table of values, as a trie on boards. -/
inductive Tr
  | Z : Tr
  | N : Option ℕ → Tr → Tr → Tr

namespace Tr

def get : Tr → Board → Option ℕ
  | Z, _ => none
  | N o _ _, [] => o
  | N _ f _, false :: r => get f r
  | N _ _ t, true :: r => get t r

/-- All legal boards after one move; `acc` is the reversed part already passed. -/
def ops : Board → Board → List Board
  | _, [] => []
  | acc, true :: t => ops (true :: acc) t
  | acc, false :: t =>
    if Nat.ble (lead acc + lead t) 1 then acc.reverseAux (true :: t) :: ops (false :: acc) t
    else ops (false :: acc) t

def look (T : Tr) (L : Board) : Option ℕ :=
  if L.all id then some 0 else
    match T.get L with
    | some v => some v
    | none => T.get L.reverse

/-- Value read off the table after splitting at dead cells. -/
def spl (T : Tr) : Board → Board → Option ℕ
  | acc, [] => T.look acc
  | acc, true :: t => spl T (true :: acc) t
  | acc, false :: t =>
    if Nat.ble 2 (lead acc + lead t) then
      match T.look acc, spl T [] t with
      | some x, some y => some (x ^^^ y)
      | _, _ => none
    else spl T (false :: acc) t

def isv (T : Tr) (n : ℕ) (L : Board) : Bool :=
  match T.spl [] L with
  | some w => Nat.beq w n
  | none => false

def nev (T : Tr) (n : ℕ) (L : Board) : Bool :=
  match T.spl [] L with
  | some w => !(Nat.beq w n)
  | none => (ops [] L).any (T.isv n)

def lows (T : Tr) (O : List Board) : ℕ → Bool
  | 0 => true
  | n + 1 => O.any (T.isv n) && lows T O n

def ok (T : Tr) (L : Board) (v : ℕ) : Bool :=
  (ops [] L).all (T.nev v) && T.lows (ops [] L) v

def chk (T : Tr) : Tr → Board → Bool
  | Z, _ => true
  | N o f t, p =>
    (match o with
      | some v => T.ok (p.reverseAux []) v
      | none => true) && (chk T f (false :: p) && chk T t (true :: p))

theorem chk_get (T : Tr) : ∀ (S : Tr) (p L : Board) (v : ℕ), T.chk S p = true →
    S.get L = some v → T.ok (p.reverse ++ L) v = true
  | .Z, _, _, _, _, h => by simp [get] at h
  | N o f t, p, [], v, h1, h2 => by
    simp only [get] at h2; subst h2
    simp only [chk, Bool.and_eq_true, List.reverseAux_eq, List.append_nil] at h1
    simpa using h1.1
  | N o f t, p, false :: L, v, h1, h2 => by
    simp only [chk, Bool.and_eq_true] at h1
    simpa using chk_get T f (false :: p) L v h1.2.1 h2
  | N o f t, p, true :: L, v, h1, h2 => by
    simp only [chk, Bool.and_eq_true] at h1
    simpa using chk_get T t (true :: p) L v h1.2.2 h2

theorem mem_ops : ∀ (t acc X : Board), X ∈ ops acc t ↔
    ∃ p q, t = p ++ false :: q ∧ trail (acc.reverse ++ p) + lead q ≤ 1 ∧
      X = acc.reverse ++ p ++ true :: q
  | [], acc, X => by simp [ops]
  | true :: t, acc, X => by
    rw [ops, mem_ops t]
    constructor
    · rintro ⟨p, q, rfl, h, rfl⟩
      exact ⟨true :: p, q, rfl, by simpa using h, by simp⟩
    · rintro ⟨p, q, h1, h, rfl⟩
      rcases p with _ | ⟨b, p⟩
      · simp at h1
      · simp only [List.cons_append, List.cons.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact ⟨p, q, rfl, by simpa using h, by simp⟩
  | false :: t, acc, X => by
    have key : X ∈ ops (false :: acc) t ↔ ∃ p q, false :: t = (false :: p) ++ false :: q ∧
        trail (acc.reverse ++ false :: p) + lead q ≤ 1 ∧
        X = acc.reverse ++ (false :: p) ++ true :: q := by
      rw [mem_ops t]; simp
    have hd : trail (acc.reverse ++ []) = lead acc := by simp [trail]
    constructor
    · intro h
      have h : (lead acc + lead t ≤ 1 ∧ X = acc.reverse ++ true :: t) ∨
          X ∈ ops (false :: acc) t := by
        rw [ops] at h
        split at h
        · rename_i hc
          rcases List.mem_cons.1 h with h | h
          · exact Or.inl ⟨Nat.le_of_ble_eq_true hc, by rw [h, List.reverseAux_eq]⟩
          · exact Or.inr h
        · exact Or.inr h
      rcases h with ⟨h1, rfl⟩ | h
      · exact ⟨[], t, rfl, by rw [hd]; exact h1, by simp⟩
      · obtain ⟨p, q, h1, h2, h3⟩ := key.1 h
        exact ⟨false :: p, q, h1, h2, h3⟩
    · rintro ⟨p, q, h1, h2, rfl⟩
      rcases p with _ | ⟨b, p⟩
      · simp only [List.nil_append, List.cons.injEq, true_and] at h1
        subst h1
        rw [hd] at h2
        rw [ops, ite_eq_left (Nat.ble_eq_true_of_le h2), List.reverseAux_eq]
        simp
      · simp only [List.cons_append, List.cons.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        have := key.2 ⟨p, q, rfl, h2, rfl⟩
        rw [ops]
        split
        · exact List.mem_cons_of_mem _ this
        · exact this

theorem mem_ops' {L X : Board} : X ∈ ops [] L ↔ Opt L X := by
  rw [mem_ops]; simp [Opt, OptIn]

theorem look_sound {T : Tr} {n : ℕ} (H : ∀ L v, bl L < n → T.get L = some v → g L = v)
    {L : Board} {v : ℕ} (hL : bl L < n) (h : T.look L = some v) : g L = v := by
  unfold look at h
  split at h
  · rename_i ha
    obtain rfl : 0 = v := by simpa using h
    refine g_full L (List.count_eq_zero.2 fun hm => ?_)
    simpa using List.all_eq_true.1 ha _ hm
  · split at h
    · rename_i w hw
      obtain rfl : w = v := by simpa using h
      exact H _ _ hL hw
    · rw [← g_rev]; exact H _ _ (by rw [show bl L.reverse = bl L by simp [bl]]; exact hL) h

theorem spl_sound {T : Tr} {n : ℕ} (H : ∀ L v, bl L < n → T.get L = some v → g L = v) :
    ∀ (t acc : Board) (v : ℕ), bl acc + bl t < n → T.spl acc t = some v →
      g (acc.reverse ++ t) = v
  | [], acc, v, hn, h => by
    rw [List.append_nil, g_rev]; exact look_sound H (by simpa using hn) h
  | true :: t, acc, v, hn, h => by
    have := spl_sound H t (true :: acc) v (by simpa [bl] using hn) h
    simpa using this
  | false :: t, acc, v, hn, h => by
    have hb : bl (false :: t) = bl t + 1 := by simp [bl]
    rw [spl] at h
    split at h
    · rename_i hc
      split at h
      · rename_i x y hx hy
        have h1 := look_sound H (by omega) hx
        have h2 := spl_sound H t [] y (by simp; omega) hy
        obtain rfl : x ^^^ y = v := by simpa using h
        rw [dead _ _ (by simpa [trail] using Nat.le_of_ble_eq_true hc), g_rev, h1]
        rw [List.reverse_nil, List.nil_append] at h2
        rw [h2]
      · simp at h
    · have := spl_sound H t (false :: acc) v (by simp [bl] at hb hn ⊢; omega) h
      simpa using this

theorem isv_sound {T : Tr} {n : ℕ} (H : ∀ L v, bl L < n → T.get L = some v → g L = v)
    {L : Board} {v : ℕ} (hL : bl L < n) (h : T.isv v L = true) : g L = v := by
  unfold isv at h
  split at h
  · rename_i w hw
    have := spl_sound H L [] w (by simpa using hL) hw
    rw [Nat.eq_of_beq_eq_true h] at this
    simpa using this
  · simp at h

theorem lows_sound {T : Tr} {n : ℕ} (H : ∀ L v, bl L < n → T.get L = some v → g L = v)
    {O : List Board} (hO : ∀ o ∈ O, bl o < n) : ∀ v, T.lows O v = true →
      ∀ m < v, ∃ o ∈ O, g o = m
  | 0, _, m, hm => by omega
  | v + 1, h, m, hm => by
    simp only [lows, Bool.and_eq_true, List.any_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h1 | rfl
    · exact lows_sound H hO v h.2 m h1
    · obtain ⟨o, h1, h2⟩ := h.1
      exact ⟨o, h1, isv_sound H (hO o h1) h2⟩

/-- A table that passes the check gives true values. -/
theorem sound {T : Tr} (h : T.chk T [] = true) (L : Board) (v : ℕ) (hv : T.get L = some v) :
    g L = v := by
  induction hn : bl L using Nat.strong_induction_on generalizing L v with
  | _ n ih =>
    have H : ∀ L v, bl L < n → T.get L = some v → g L = v := fun L v h1 h2 =>
      ih _ h1 L v h2 rfl
    have hk := chk_get T T [] L v h hv
    simp only [List.reverse_nil, List.nil_append, ok, Bool.and_eq_true, List.all_eq_true] at hk
    refine g_of (fun L' hL => ?_) fun m hm => ?_
    · have hb := hL.bl
      have h1 := hk.1 L' (mem_ops'.2 hL)
      unfold nev at h1
      split at h1
      · rename_i w hw
        have := spl_sound H L' [] w (by simp; omega) hw
        rw [List.reverse_nil, List.nil_append] at this
        rw [this]
        rintro rfl
        simp at h1
      · obtain ⟨r, h2, h3⟩ := List.any_eq_true.1 h1
        have h4 := mem_ops'.1 h2
        have := h4.bl
        exact ne_of_reply h4 (isv_sound H (by omega) h3)
    · obtain ⟨o, h1, h2⟩ := lows_sound H
        (fun o ho => by have := (mem_ops'.1 ho).bl; omega) v hk.2 m hm
      exact ⟨o, mem_ops'.1 h1, h2⟩

end Tr

/-! ### Agreement with the definition of the game in `InverseKcrossOdd` -/

open InverseKcrossOdd in
/-- Occupied cells of a board. -/
def occ (L : Board) : Finset ℕ := (Finset.range L.length).filter fun i => L[i]? = some true

theorem mem_occ {L : Board} {i : ℕ} : i ∈ occ L ↔ L[i]? = some true := by
  simp only [occ, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  exact (List.getElem?_eq_some_iff.1 h).1

theorem occ_get {p q : Board} {b : Bool} {i : ℕ} : i ∈ occ (p ++ b :: q) ↔
    (i < p.length ∧ p[i]? = some true) ∨ (i = p.length ∧ b = true) ∨
      (p.length < i ∧ q[i - p.length - 1]? = some true) := by
  rw [mem_occ]
  rcases lt_trichotomy i p.length with h | h | h
  · rw [List.getElem?_append_left h]; simp [h]; omega
  · subst h; simp
  · rw [List.getElem?_append_right h.le, List.getElem?_cons, ite_eq_right (by omega)]
    constructor
    · exact fun h1 => Or.inr (Or.inr ⟨h, h1⟩)
    · rintro (h1 | h1 | h1)
      · omega
      · omega
      · exact h1.2

theorem occ_insert (p q : Board) :
    occ (p ++ true :: q) = insert p.length (occ (p ++ false :: q)) := by
  ext i
  rw [Finset.mem_insert, occ_get, occ_get]
  simp only [and_true, Bool.false_eq_true, and_false, false_or]
  tauto

theorem le_lead : ∀ (q : Board) (k : ℕ), k ≤ lead q ↔ ∀ i < k, q[i]? = some true
  | [], k => by
    constructor
    · intro h i hi; simp at h; omega
    · intro h
      rcases k with _ | k
      · simp
      · simpa using h 0 (by omega)
  | false :: q, k => by
    constructor
    · intro h i hi; simp at h; omega
    · intro h
      rcases k with _ | k
      · simp
      · simpa using h 0 (by omega)
  | true :: q, k => by
    rcases k with _ | k
    · simp
    · rw [lead_true, Nat.succ_le_succ_iff, le_lead q k]
      constructor
      · intro h i hi
        rcases i with _ | i
        · simp
        · simpa using h i (by omega)
      · intro h i hi
        simpa using h (i + 1) (by omega)

theorem le_trail (p : Board) (k : ℕ) (hk : k ≤ p.length) :
    k ≤ trail p ↔ ∀ i < k, p[p.length - 1 - i]? = some true := by
  rw [trail, le_lead]
  refine forall₂_congr fun i hi => ?_
  rw [List.getElem?_reverse (by omega)]

theorem trail_le_len (p : Board) : trail p ≤ p.length := by
  have : ∀ q : Board, lead q ≤ q.length := by
    intro q
    induction q with
    | nil => simp
    | cons b q ih => cases b <;> simp; exact ih
  simpa [trail] using this p.reverse

open InverseKcrossOdd in
theorem legal_iff {p q : Board} (h : NoRun 3 (occ (p ++ false :: q))) :
    NoRun 3 (occ (p ++ true :: q)) ↔ trail p + lead q ≤ 1 := by
  constructor
  · intro hr
    by_contra hc
    have hl := trail_le_len p
    have run : ∀ t, t + 0 ∈ occ (p ++ true :: q) → t + 1 ∈ occ (p ++ true :: q) →
        t + 2 ∈ occ (p ++ true :: q) → False := by
      intro t h0 h1 h2
      obtain ⟨i, hi, h3⟩ := hr t
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · exact h3 h0
      · exact h3 h1
      · exact h3 h2
    rcases Nat.lt_or_ge (trail p) 2 with h2 | h2
    · rcases Nat.lt_or_ge (trail p) 1 with h1 | h1
      · have hq := (le_lead q 2).1 (by omega)
        refine run p.length ?_ ?_ ?_
        · exact occ_get.2 (Or.inr (Or.inl ⟨by omega, rfl⟩))
        · refine occ_get.2 (Or.inr (Or.inr ⟨by omega, ?_⟩))
          rw [show p.length + 1 - p.length - 1 = 0 by omega]; exact hq 0 (by omega)
        · refine occ_get.2 (Or.inr (Or.inr ⟨by omega, ?_⟩))
          rw [show p.length + 2 - p.length - 1 = 1 by omega]; exact hq 1 (by omega)
      · have hq := (le_lead q 1).1 (by omega)
        have hp := (le_trail p 1 (by omega)).1 h1
        refine run (p.length - 1) ?_ ?_ ?_
        · exact occ_get.2 (Or.inl ⟨by omega, hp 0 (by omega)⟩)
        · exact occ_get.2 (Or.inr (Or.inl ⟨by omega, rfl⟩))
        · refine occ_get.2 (Or.inr (Or.inr ⟨by omega, ?_⟩))
          rw [show p.length - 1 + 2 - p.length - 1 = 0 by omega]; exact hq 0 (by omega)
    · have hp := (le_trail p 2 (by omega)).1 h2
      refine run (p.length - 2) ?_ ?_ ?_
      · exact occ_get.2 (Or.inl ⟨by omega, hp 1 (by omega)⟩)
      · refine occ_get.2 (Or.inl ⟨by omega, ?_⟩)
        rw [show p.length - 2 + 1 = p.length - 1 - 0 by omega]; exact hp 0 (by omega)
      · exact occ_get.2 (Or.inr (Or.inl ⟨by omega, rfl⟩))
  · intro hc t
    by_contra hr
    push Not at hr
    obtain ⟨i, hi, h1⟩ := h t
    have h2 := hr i hi
    rw [occ_insert, Finset.mem_insert] at h2
    have hti : t + i = p.length := h2.resolve_right h1
    have A : ∀ j < 3, t + j < p.length → p[t + j]? = some true := fun j hj hl => by
      rcases occ_get.1 (hr j hj) with h | h | h
      · exact h.2
      · omega
      · omega
    have B : ∀ j < 3, p.length < t + j → q[t + j - p.length - 1]? = some true := fun j hj hl => by
      rcases occ_get.1 (hr j hj) with h | h | h
      · omega
      · omega
      · exact h.2
    have T : i ≤ trail p := (le_trail p i (by omega)).2 fun j hj => by
      have := A (i - 1 - j) (by omega) (by omega)
      rwa [show t + (i - 1 - j) = p.length - 1 - j by omega] at this
    have Q : 2 - i ≤ lead q := (le_lead q _).2 fun j hj => by
      have := B (i + 1 + j) (by omega) (by omega)
      rwa [show t + (i + 1 + j) - p.length - 1 = j by omega] at this
    omega

open InverseKcrossOdd in
/-- `g` is the Sprague–Grundy function of Inverse Treblecross as defined in `InverseKcrossOdd`. -/
theorem g_eq_sg (L : Board) (h : NoRun 3 (occ L)) : g L = sg 3 L.length (occ L) := by
  induction hn : bl L using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    rw [sg_eq, g_eq, mex]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_image, not_exists, not_and]
    constructor
    · intro hx c hc
      obtain ⟨h1, h2, h3⟩ := mem_moves.1 hc
      have hcf : L[c]? = some false := by
        rw [mem_occ, List.getElem?_eq_getElem h1] at h2
        rw [List.getElem?_eq_getElem h1]
        simpa using h2
      have hL : L = L.take c ++ false :: L.drop (c + 1) := by
        have := List.take_append_drop c L
        rw [List.drop_eq_getElem_cons h1] at this
        rw [List.getElem?_eq_getElem h1] at hcf
        simp only [Option.some.injEq] at hcf
        rw [hcf] at this
        exact this.symm
      have hlen : (L.take c).length = c := by simp; omega
      generalize L.take c = p at hL hlen
      generalize L.drop (c + 1) = q at hL
      subst hL; subst hlen
      rw [← occ_insert] at h3 ⊢
      have ho : Opt (p ++ false :: q) (p ++ true :: q) :=
        ⟨p, q, rfl, by simpa using (legal_iff h).1 h3, rfl⟩
      have hb := ho.bl
      have := ih _ (by omega) (p ++ true :: q) h3 rfl
      rw [show (p ++ false :: q).length = (p ++ true :: q).length by simp, ← this]
      exact hx _ ho
    · rintro hx L' ⟨p, q, rfl, h2, rfl⟩
      have ho : Opt (p ++ false :: q) (p ++ true :: q) := ⟨p, q, rfl, h2, rfl⟩
      have hb := ho.bl
      have h3 : NoRun 3 (occ (p ++ true :: q)) := (legal_iff h).2 (by simpa using h2)
      rw [ih _ (by omega) (p ++ true :: q) h3 rfl]
      have := hx p.length (mem_moves.2 ⟨by simp, by rw [occ_get]; simp, by rwa [← occ_insert]⟩)
      rwa [← occ_insert, show (p ++ false :: q).length = (p ++ true :: q).length by simp] at this

open InverseKcrossOdd in
theorem g_e_sg (n : ℕ) : g (e n) = sg 3 n ∅ := by
  have h : occ (e n) = ∅ := by
    ext i; simp only [mem_occ, Finset.notMem_empty, iff_false]
    intro h
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
    simp at h2
  have := g_eq_sg (e n) (by rw [h]; exact fun t => ⟨0, by omega, by simp⟩)
  rwa [h, List.length_replicate] at this

open InverseKcrossOdd in
theorem g_single (a b : ℕ) : g (e a ++ true :: e b) = sg 3 (a + b + 1) {a} := by
  have h : occ (e a ++ true :: e b) = {a} := by
    ext i
    rw [occ_get, Finset.mem_singleton]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩)
      · obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h; simp at h2
      · simpa using h
      · obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h; simp at h2
    · rintro rfl; exact Or.inr (Or.inl ⟨by simp, rfl⟩)
  have := g_eq_sg (e a ++ true :: e b) (by
    rw [h]; intro t
    by_cases ht : t = a
    · exact ⟨1, by omega, by simp; omega⟩
    · exact ⟨0, by omega, by simpa using ht⟩)
  rw [h] at this
  rw [this]; congr 1; simp; omega

theorem eps : Eps := by
  constructor <;> intro n h <;>
    rw [g_e_sg, show (3 : ℕ) = 2 * 1 + 1 from rfl, InverseKcrossOdd.sg_empty] <;>
    unfold InverseKcrossOdd.dead <;> split_ifs <;> omega

/-! ### Small boards -/

namespace Tr
abbrev n : Option ℕ := none
abbrev s (v : ℕ) : Option ℕ := some v

/-- Values of a few small boards. -/
def smallT : Tr := N n (N (s 1) (N (s 0) (N (s 0) (N n Z (N n (N (s 1) (N n (N n (N (s 1) Z Z) Z)
  Z) Z) Z)) Z) (N (s 1) (N (s 2) (N n (N n Z (N (s 3) Z Z)) Z) Z) Z)) (N (s 1) (N (s 1) Z Z) Z))
  (N n (N n (N n (N n Z (N (s 2) Z Z)) Z) Z) Z)

theorem smallT_ok : smallT.chk smallT [] = true := by decide +kernel

end Tr

theorem g_X3X : g [true, false, false, false, true] = 2 := Tr.sound Tr.smallT_ok _ _ rfl
theorem g_2X3X : g [false, false, true, false, false, false, true] = 3 :=
  Tr.sound Tr.smallT_ok _ _ rfl
theorem g_1X1 : g (e 1 ++ true :: e 1) = 1 := Tr.sound Tr.smallT_ok _ _ rfl
theorem g_4X4 : g (e 4 ++ true :: e 4) = 1 := Tr.sound Tr.smallT_ok _ _ rfl
theorem g_1X4 : g (e 1 ++ true :: e 4) = 1 := by
  rw [← g_rev]; exact Tr.sound Tr.smallT_ok _ _ rfl

/-! ### Single-piece boards -/

theorem tw_ne (a b : ℕ) : a % 2 ≠ 2 ^^^ b % 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;> rw [h, h'] <;> decide

theorem tw_ge (b : ℕ) : 2 ≤ 2 ^^^ b % 2 := by
  rcases Nat.mod_two_eq_zero_or_one b with h | h <;> rw [h] <;> decide

theorem tw_lt {m t : ℕ} (h : m < 2 ^^^ t % 2) :
    m = t % 2 ∨ m = (t + 1) % 2 ∨ (m = 2 ∧ t % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one t with h' | h' <;> rw [h'] at h
  · have : m < 2 := h
    omega
  · have : m < 3 := h
    omega

theorem tw_x (a b : ℕ) : (2 ^^^ a % 2) ^^^ (2 ^^^ b % 2) = (a + b) % 2 := by
  rw [x4]; simp

theorem optP {P : Board} (hP : trail P ≤ 1) {b : ℕ} (c d : ℕ) (h : c + d + 1 = b) :
    Opt (P ++ e b) (P ++ (e c ++ true :: e d)) := by
  have hd : lead (e d ++ []) = 0 := by rcases d with _ | d <;> simp [e, List.replicate_succ]
  have := mv P c d [] (by
    rw [hd]
    rcases c with _ | c
    · simpa [e] using hP
    · rw [trail_e]; omega)
  rw [h] at this
  simpa using this

theorem r5 (c : ℕ) (w : Board) : g (true :: (e (c + 2) ++ w)) ≠ g (e c ++ w) := by
  refine ne_of_reply (A'' := true :: true :: (e (c + 1) ++ w)) ?_ (by rw [e_cons, d3])
  have := mv [true] 0 (c + 1) w (by simp [e, List.replicate_succ])
  simpa [Nat.add_comm, Nat.add_left_comm] using this

theorem r2e (P : Board) (c : ℕ) : g (P ++ (e (c + 2) ++ [true])) ≠ g (P ++ e c) := by
  refine ne_of_reply (A'' := P ++ (e (c + 1) ++ true :: true :: [])) ?_ (by
    rw [xx0, g_XX, Nat.xor_zero])
  have := mv P (c + 1) 0 [true] (by rw [trail_e]; simp [e])
  simpa using this

theorem f4 {x a b t : ℕ} (h : x ≠ (2 ^^^ a % 2) ^^^ b % 2) (e : (a + b) % 2 = t % 2) :
    x ≠ 2 ^^^ t % 2 := by rwa [x1, e] at h

theorem v2 {x a t : ℕ} (h : x = 2 ^^^ a % 2) (e : a % 2 ≠ t % 2) : x ≠ 2 ^^^ t % 2 := v1 h e

theorem v3 {x a t : ℕ} (h : x = a % 2) : x ≠ 2 ^^^ t % 2 := h ▸ tw_ne a t

theorem row0 (b : ℕ) (hb : b % 5 = 4)
    (I2 : ∀ d < b, d % 5 = 1 ∨ d % 5 = 4 → g (e 2 ++ true :: e d) = 2 ^^^ (d / 5) % 2)
    (I0 : ∀ d < b, d % 5 = 4 → g (true :: e d) = 2 ^^^ (d / 5 + 1) % 2) :
    g (true :: e b) = 2 ^^^ (b / 5 + 1) % 2 := by
  have L := laws eps (b + 10)
  refine g_of (fun A' hA => ?_) fun m hm => ?_
  · obtain ⟨c, d, h1, rfl⟩ := opt_X hA
    have hr : c = 0 ∨ c = 1 ∨ (c % 5 = 0 ∧ 5 ≤ c) ∨ (c % 5 = 1 ∧ 6 ≤ c) ∨ c % 5 = 2 ∨ c = 3 ∧ d = 0 ∨
      (c % 5 = 3 ∧ 8 ≤ c ∧ d = 0) ∨ (c % 5 = 3 ∧ 1 ≤ d) ∨ c % 5 = 4 := by omega
    rcases hr with rfl | rfl | r | r | r | r | r | r | r
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
      refine v3 (a := d / 5) ?_
      rw [← eps.z d (by omega)]
      rw [show true :: (e 0 ++ true :: e (d + 1)) = true :: true :: false :: e d by
        simp [e, List.replicate_succ], d3]
    · refine v3 (a := d / 5 + 1) ?_
      have := d1 [] (e d)
      rw [g_full ([] ++ [true]) rfl, Nat.zero_xor, L.x12 (n := d) (by omega) (by omega)] at this
      exact this
    · rw [en d]
      exact f4 (R1 (P := [true]) (by omega) (by omega) (I0 (c - 1) (by omega) (by omega))
        (by rw [← en]; exact eps.o (d - 2) (by omega))) (by omega)
    · rw [en d]
      exact f4 (R2 (P := [true]) (by omega) (by omega) (I0 (c - 2) (by omega) (by omega))
        (by rw [← en]; exact eps.o (d - 1) (by omega))) (by omega)
    · refine v2 (a := d / 5 + c / 5) ?_ (by omega)
      rw [L.b2 c (e d) r (by simp; omega), I2 d (by omega) (by omega), x1]
    · obtain ⟨rfl, rfl⟩ := r
      rw [show true :: (e 3 ++ true :: e 0) = [true, false, false, false, true] by rfl, g_X3X,
        show b = 4 by omega]
      decide
    · obtain ⟨r, r', rfl⟩ := r
      refine ne_of_reply (A'' := [true] ++ (e (c - 4) ++ true :: (e 3 ++ [true]))) ?_ ?_
      · have := mv [true] (c - 4) 3 [true] (by
          rw [show c - 4 = c - 5 + 1 by omega, trail_e, lead_e]; omega)
        rw [show c - 4 + 3 + 1 = c by omega] at this
        exact this
      · rw [List.singleton_append, L.x4 (e 3 ++ [true]) (by omega) (by simp; omega),
          show e 2 ++ true :: (e 3 ++ [true]) = [false, false, true, false, false, false, true] by
            rfl, g_2X3X, show 3 = 2 ^^^ 1 % 2 by decide, x1]
        congr 1; omega
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ c by omega)
      have := r5 c (true :: e d)
      rw [Laws.two, L.m5 d _ (by omega) (by omega) (by rw [bl_rev]; simp; omega),
        ← Laws.two, ← g_rev (e c ++ true :: e 2)] at this
      rw [show (e c ++ true :: e 2).reverse = e 2 ++ true :: e c by
          rw [List.reverse_append, List.reverse_cons, List.reverse_replicate,
            List.reverse_replicate, List.append_assoc, List.singleton_append],
        I2 c (by omega) (by omega)] at this
      exact f4 this (by omega)
    · refine v2 (a := d / 5 + (c / 5 + 1)) ?_ (by omega)
      rw [L.x4 (e d) r (by simp; omega), I2 d (by omega) (by omega), x1]
  · rcases tw_lt hm with rfl | rfl | ⟨rfl, ht⟩
    · refine ⟨_, optP (P := [true]) (by simp) 1 (b - 2) (by omega), ?_⟩
      have := d1 [] (e (b - 2))
      rw [g_full ([] ++ [true]) rfl, Nat.zero_xor, L.x12 (n := b - 2) (by omega) (by omega)] at this
      rw [show (b / 5 + 1) % 2 = ((b - 2) / 5 + 1) % 2 by omega]
      exact this
    · refine ⟨_, optP (P := [true]) (by simp) 0 (b - 2 + 1) (by omega), ?_⟩
      rw [show [true] ++ (e 0 ++ true :: e (b - 2 + 1)) = true :: true :: false :: e (b - 2) by
        simp [e, List.replicate_succ], d3, eps.z _ (by omega)]
      omega
    · refine ⟨_, optP (P := [true]) (by simp) 2 (b - 3) (by omega), ?_⟩
      rw [List.singleton_append, L.b2 2 (e (b - 3)) rfl (by simp; omega),
        I2 (b - 3) (by omega) (by omega), x1, show ((b - 3) / 5 + 2 / 5) % 2 = 0 by omega,
        Nat.xor_zero]

theorem row2 (b : ℕ) (hb : b % 5 = 1 ∨ b % 5 = 4)
    (I2 : ∀ d < b, d % 5 = 1 ∨ d % 5 = 4 → g (e 2 ++ true :: e d) = 2 ^^^ (d / 5) % 2)
    (I0 : ∀ d ≤ b, d % 5 = 4 → g (true :: e d) = 2 ^^^ (d / 5 + 1) % 2) :
    g (e 2 ++ true :: e b) = 2 ^^^ (b / 5) % 2 := by
  have L := laws eps (b + 10)
  have hW : g (true :: true :: e b) = ((b - 1) / 5) % 2 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ b by omega)
    rw [show true :: true :: e (d + 1) = true :: true :: false :: e d by
        simp [e, List.replicate_succ], d3, eps.z d (by omega)]
    simp
  have I2' : ∀ d < b, d % 5 = 1 ∨ d % 5 = 4 → g ((e 2 ++ [true]) ++ e d) = 2 ^^^ (d / 5) % 2 :=
    fun d h1 h2 => by rw [← uc]; exact I2 d h1 h2
  refine g_of (fun A' hA => ?_) fun m hm => ?_
  · rcases opt_two hA with ⟨-, h⟩ | h | ⟨v', h, rfl⟩
    · exact v3 (h.trans hW)
    · rw [h]
      rcases hb with hb | hb
      · exact v3 (L.x12 (n := b) (by omega) (by omega))
      · exact v2 (I0 b le_rfl hb) (by omega)
    · obtain ⟨c, d, h1, -, rfl⟩ := optIn_e.1 h
      have hr : c = 0 ∧ d = 0 ∨ c = 0 ∧ 1 ≤ d ∨ c = 1 ∨ c % 5 = 4 ∨
        (c % 5 = 0 ∧ 5 ≤ c ∧ d = 0) ∨ (c % 5 = 2 ∧ d = 1) ∨ (c % 5 = 3 ∧ d = 0) ∨
        ((c % 5 = 0 ∨ c % 5 = 2) ∧ 2 ≤ c ∧ 2 ≤ d) ∨
        ((c % 5 = 1 ∨ c % 5 = 3) ∧ 3 ≤ c ∧ 1 ≤ d) := by omega
      rcases hr with r | r | rfl | r | r | r | r | r | r
      · obtain ⟨rfl, rfl⟩ := r
        have := xx0 [] [] 1
        rw [g_XX] at this
        exact v3 (a := 1) (this.trans (by rw [show ([] : Board) ++ e 1 = e 1 by rfl, g_e1]; rfl))
      · obtain ⟨rfl, hd⟩ := r
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
        have := xx [] [] 1 d
        rw [← en, show ([] : Board) ++ e 1 = e 1 by rfl, g_e1, ← en] at this
        rcases (show (d % 5 = 0 ∨ d % 5 = 2 ∨ d % 5 = 3) ∨ d % 5 = 1 ∨ d % 5 = 4 by omega)
          with h2 | h2
        · rw [eps.z d h2, show 1 = 1 % 2 from rfl, x2] at this
          exact v3 this
        · rw [eps.o d h2, show 1 = 1 % 2 from rfl, x2] at this
          exact v3 this
      · have := d1 (e 2) (e d)
        rw [g_2X] at this
        have h3 : g (e 2 ++ true :: (e 1 ++ true :: e d)) = 1 % 2 ^^^ g (true :: e d) := this
        rcases hb with hb | hb
        · rw [I0 d (by omega) (by omega), x3] at h3
          exact v2 h3 (by omega)
        · rw [L.x12 (n := d) (by omega) (by omega), x2] at h3
          exact v3 h3
      · have := L.s4 (pre := []) (c := 2) (v := e d) (a := 0) r (by simp; omega) (by simpa using g_2X2)
        rw [List.nil_append, I2 d (by omega) (by omega), x1] at this
        exact v2 this (by omega)
      · obtain ⟨r, r', rfl⟩ := r
        have := R2 (P := []) (R := [true]) (c := 2) (d := c) (A := 0)
          (B := 2 ^^^ ((c - 1) / 5 + 1) % 2) le_rfl (by omega) (g_full _ rfl)
          (by rw [← I0 (c - 1) (by omega) (by omega), ← g_rev]; simp)
        rw [Nat.zero_xor, show ((c - 1) / 5 + 1) % 2 = (b / 5) % 2 by omega] at this
        exact this
      · obtain ⟨r, rfl⟩ := r
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ c by omega)
        have := r1e (e 2 ++ [true]) c
        rw [I2' c (by omega) (by omega), show (c / 5) % 2 = (b / 5) % 2 by omega] at this
        rw [uc]; exact this
      · obtain ⟨r, rfl⟩ := r
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ c by omega)
        have := r2e (e 2 ++ [true]) c
        rw [I2' c (by omega) (by omega), show (c / 5) % 2 = (b / 5) % 2 by omega] at this
        rw [uc]; exact this
      · rw [uc, en d]
        refine f4 (R1 (B := ((d - 2) / 5 + if (d - 2) % 5 = 1 ∨ (d - 2) % 5 = 4 then 1 else 0) % 2)
          (by omega) (by omega) (I2' (c - 1) (by omega) (by omega)) ?_) ?_
        · rw [← en]
          split_ifs with h5
          · exact eps.o _ h5
          · exact eps.z _ (by omega)
        · split_ifs with h5 <;> omega
      · rw [uc, en d]
        refine f4 (R2 (B := ((d - 1) / 5 + if (d - 1) % 5 = 1 ∨ (d - 1) % 5 = 4 then 1 else 0) % 2)
          (by omega) (by omega) (I2' (c - 2) (by omega) (by omega)) ?_) ?_
        · rw [← en]
          split_ifs with h5
          · exact eps.o _ h5
          · exact eps.z _ (by omega)
        · split_ifs with h5 <;> omega
  · rcases tw_lt hm with rfl | rfl | ⟨rfl, ht⟩
    · refine ⟨e 1 ++ true :: (e 0 ++ true :: e b), ?_, ?_⟩
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ b by omega)
        exact mv [] 1 0 (true :: e (d + 1)) (by simp [e, List.replicate_succ, trail])
      · have := xx0 [] (e b) 0
        rw [show ([] : Board) ++ e 0 = [] by rfl, g_full [] rfl, Nat.zero_xor, hW] at this
        rw [show (b / 5) % 2 = ((b - 1) / 5) % 2 by omega]
        exact this
    · have h6 := optP (P := e 2 ++ [true]) (b := b) (by decide) 0 (b - 1) (by omega)
      refine ⟨_, by rw [uc]; exact h6, ?_⟩
      rw [← uc]
      rcases Nat.lt_or_ge b 2 with h2 | h2
      · obtain rfl : b = 1 := by omega
        have := xx0 [] [] 1
        rw [g_XX, show ([] : Board) ++ e 1 = e 1 by rfl, g_e1] at this
        exact this
      · have := xx [] [] 1 (b - 2)
        rw [show b - 2 + 1 = b - 1 by omega, ← en, show ([] : Board) ++ e 1 = e 1 by rfl, g_e1,
          ← en] at this
        refine this.trans ?_
        rcases hb with hb | hb
        · rw [eps.o _ (by omega), show 1 = 1 % 2 from rfl, x2]; omega
        · rw [eps.z _ (by omega), show 1 = 1 % 2 from rfl, x2]; omega
    · have h6 := optP (P := e 2 ++ [true]) (b := b) (by decide) 4 (b - 5) (by omega)
      refine ⟨_, by rw [uc]; exact h6, ?_⟩
      rw [← uc]
      have := L.s4 (pre := []) (c := 2) (d := 4) (v := e (b - 5)) (a := 0) rfl (by simp; omega)
        (by simpa using g_2X2)
      rw [List.nil_append, I2 (b - 5) (by omega) (by omega), x1,
        show ((b - 5) / 5 + (0 + 4 / 5)) % 2 = 0 by omega] at this
      exact this

theorem rows (b : ℕ) :
    (b % 5 = 1 ∨ b % 5 = 4 → g (e 2 ++ true :: e b) = 2 ^^^ (b / 5) % 2) ∧
    (b % 5 = 4 → g (true :: e b) = 2 ^^^ (b / 5 + 1) % 2) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    have h0 : b % 5 = 4 → g (true :: e b) = 2 ^^^ (b / 5 + 1) % 2 := fun h =>
      row0 b h (fun d hd => (ih d hd).1) fun d hd => (ih d hd).2
    refine ⟨fun h => row2 b h (fun d hd => (ih d hd).1) fun d hd h1 => ?_, h0⟩
    rcases Nat.lt_or_eq_of_le hd with h2 | rfl
    · exact (ih d h2).2 h1
    · exact h0 h1

/-! ### Single-piece boards of value at most one -/

/-- Residues excluded from the regular single-piece boards. -/
abbrev Bad (n : ℕ) : Prop := n % 5 = 1 ∨ n % 5 = 4

theorem g_swap (a b : ℕ) : g (e a ++ true :: e b) = g (e b ++ true :: e a) := by
  rw [← g_rev, List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.reverse_replicate, List.append_assoc, List.singleton_append]

/-- A regular left gap `a ≥ 2` can be replaced by `2`. -/
theorem reg_row {a : ℕ} (ha : ¬ Bad a) (h2 : 2 ≤ a) (v : Board) :
    g (e a ++ true :: v) = g (e 2 ++ true :: v) ^^^ (a / 5 + if a % 5 = 2 then 0 else 1) % 2 := by
  have L := laws eps (a + bl v + 1)
  have : a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 0 := by omega
  rcases this with h | h | h
  · rw [L.m2 a v h (by omega), ite_eq_left h, Nat.add_zero]
  · rw [L.m3 a v h (by omega), ite_eq_right (by omega)]
  · rw [L.m5 a v h (by omega) (by omega), ite_eq_right (by omega)]

/-- Every regular board has value at most one. -/
theorem reg_reg {a b : ℕ} (ha : ¬ Bad a) (hb : ¬ Bad b) : g (e a ++ true :: e b) ≤ 1 := by
  have L := laws eps (a + b + 1)
  rcases Nat.lt_or_ge a 2 with h | h
  · obtain rfl : a = 0 := by omega
    show g (true :: e b) ≤ 1
    rcases (show (b % 5 = 0 ∨ b % 5 = 3) ∨ b % 5 = 1 ∨ b % 5 = 2 by omega) with h | h
    · rw [L.x03 h (by omega)]; omega
    · rw [L.x12 h (by omega)]; omega
  rcases Nat.lt_or_ge b 2 with h' | h'
  · obtain rfl : b = 0 := by omega
    rw [g_swap]
    show g (true :: e a) ≤ 1
    rcases (show (a % 5 = 0 ∨ a % 5 = 3) ∨ a % 5 = 1 ∨ a % 5 = 2 by omega) with h | h
    · rw [L.x03 h (by omega)]; omega
    · rw [L.x12 h (by omega)]; omega
  · rw [reg_row ha h, g_swap, reg_row hb h', g_2X2, Nat.zero_xor, x2]; omega

theorem reg_bad {a b : ℕ} (ha : ¬ Bad a) (h2 : 2 ≤ a) (hb : Bad b) :
    2 ≤ g (e a ++ true :: e b) := by
  rw [reg_row ha h2, (rows b).1 hb, x1]; exact tw_ge _

theorem bad_bad {a b : ℕ} (ha : Bad a) (h6 : 6 ≤ a) (hb : Bad b) :
    2 ≤ g (e a ++ true :: e b) := by
  have L := laws eps (a + b + 10)
  have h1 : ∃ X, Opt (e a ++ true :: e b) X ∧ g X = (a / 5 + b / 5) % 2 := by
    have h7 := optP (P := e a ++ [true]) (b := b)
      (by rw [show a = a - 1 + 1 by omega, trail_true, ← List.nil_append (e _), trail_e])
      0 (b - 1) (by omega)
    refine ⟨_, by rw [uc]; exact h7, ?_⟩
    rw [← uc]
    rcases Nat.lt_or_ge b 2 with h | h
    · obtain rfl : b = 1 := by omega
      have := xx0 [] [] (a - 1)
      rw [g_XX, Nat.xor_zero, List.nil_append, List.nil_append, show a - 1 + 1 = a by omega,
        eps.z _ (by omega)] at this
      refine Eq.trans ?_ (this.trans (by omega))
      rfl
    · have := xx [] [] (a - 1) (b - 2)
      rw [← en, List.nil_append, List.nil_append, ← en, show a - 1 + 1 = a by omega,
        show b - 2 + 1 = b - 1 by omega, eps.z (a - 1) (by omega)] at this
      refine Eq.trans ?_ (this.trans ?_)
      · rfl
      rcases hb with hb | hb
      · rw [eps.o _ (by omega), x2]; omega
      · rw [eps.z _ (by omega), x2]; omega
  have h2 : ∃ X, Opt (e a ++ true :: e b) X ∧ g X = (a / 5 + b / 5 + 1) % 2 := by
    refine ⟨[] ++ (e (a - 5) ++ true :: (e 4 ++ true :: e b)), ?_, ?_⟩
    · have := mv [] (a - 5) 4 (true :: e b)
        (by rw [show a - 5 = a - 6 + 1 by omega, trail_e, lead_e]; omega)
      rw [show a - 5 + 4 + 1 = a by omega] at this
      exact this
    · have := L.s 4 (e (a - 5)) (e b) rfl (by simp; omega)
      rw [List.nil_append, this, g_swap, (rows (a - 5)).1 (by omega), (rows b).1 hb, tw_x, x2]
      omega
  obtain ⟨X, h3, h4⟩ := h1
  obtain ⟨Y, h5, h6⟩ := h2
  have h7 := g_ne h3
  have h8 := g_ne h5
  omega

/-- Complete list of the single-piece boards of value at most one. -/
theorem cover_g (a b : ℕ) : g (e a ++ true :: e b) ≤ 1 ↔
    (¬ Bad a ∧ ¬ Bad b) ∨ (a = 0 ∧ b % 5 = 1) ∨ (b = 0 ∧ a % 5 = 1) ∨
      ((a = 1 ∨ a = 4) ∧ (b = 1 ∨ b = 4)) := by
  have zero : ∀ b, Bad b → (g (e 0 ++ true :: e b) ≤ 1 ↔ b % 5 = 1) := by
    intro b hb
    show g (true :: e b) ≤ 1 ↔ _
    rcases hb with h | h
    · rw [(laws eps (b + 1)).x12 (Or.inl h) (by omega)]; omega
    · rw [(rows b).2 h]
      have := tw_ge (b / 5 + 1)
      omega
  by_cases ha : Bad a
  · by_cases hb : Bad b
    · rcases Nat.lt_or_ge a 6 with h1 | h1
      · rcases Nat.lt_or_ge b 6 with h2 | h2
        · have h3 : a = 1 ∨ a = 4 := by omega
          have h4 : b = 1 ∨ b = 4 := by omega
          refine ⟨fun _ => Or.inr (Or.inr (Or.inr ⟨h3, h4⟩)), fun _ => ?_⟩
          rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl
          · rw [g_1X1]
          · rw [g_1X4]
          · rw [g_swap, g_1X4]
          · rw [g_4X4]
        · have := bad_bad hb h2 ha
          rw [g_swap]
          omega
      · have := bad_bad ha h1 hb
        omega
    · rcases Nat.lt_or_ge b 2 with h | h
      · obtain rfl : b = 0 := by omega
        rw [g_swap, zero a ha]; omega
      · have := reg_bad hb h ha
        rw [g_swap]; omega
  · by_cases hb : Bad b
    · rcases Nat.lt_or_ge a 2 with h | h
      · obtain rfl : a = 0 := by omega
        rw [zero b hb]; omega
      · have := reg_bad ha h hb
        omega
    · exact ⟨fun _ => Or.inl ⟨ha, hb⟩, fun _ => reg_reg ha hb⟩

/-- The half-period rule of `conj:preperiod` for every `a` with `a % 5 ∉ {1, 4}`. -/
theorem half_period {a b : ℕ} (ha : ¬ Bad a) (hb : 1 ≤ b) :
    g (e a ++ true :: e (b + 5)) = g (e a ++ true :: e b) ^^^ 1 := by
  have L := laws eps (a + b + 10)
  have h1 : (1 : ℕ) = 1 % 2 := rfl
  by_cases h : Bad b
  · rcases Nat.lt_or_ge a 2 with h2 | h2
    · obtain rfl : a = 0 := by omega
      show g (true :: e (b + 5)) = g (true :: e b) ^^^ 1
      rcases h with h | h
      · rw [L.x12 (n := b + 5) (by omega) (by omega), L.x12 (n := b) (by omega) (by omega), h1, x2]
        omega
      · rw [(rows b).2 h, (rows (b + 5)).2 (by omega), h1, x1]; congr 1; omega
    · rw [reg_row ha h2, reg_row ha h2 (e b), (rows b).1 h, (rows (b + 5)).1 (by omega), h1, x1,
        x1, x1]
      congr 1; omega
  · rw [g_swap a, g_swap a, reg_row (a := b + 5) (by omega) (by omega),
      reg_row h (by omega), h1, x1]
    congr 1
    split_ifs <;> omega

/-! ### The rule `[10u] = [5u] ⊕ 1` fails -/

namespace Tr

/-- Values certifying the counterexample `u = .X...X........X`. -/
def ceT : Tr := N n (N (s 1) (N (s 0) (N (s 0) (N (s 1) (N (s 1) (N (s 0) (N (s 1) (N n (N (s 0)
  (N (s 0) (N n Z (N (s 1) (N (s 2) (N n (N n Z (N n (N n (N n (N n (N n (N n (N n (N n (N n Z (N
  (s 0) Z Z)) Z) Z) Z) Z) Z) Z) Z) Z)) Z) Z) Z)) Z) (N (s 2) Z Z)) (N (s 1) (N (s 2) Z Z) Z)) (N
  (s 0) (N n (N n (N n Z (N n (N (s 0) Z Z) Z)) Z) Z) Z)) (N (s 0) (N n (N (s 3) (N (s 2) Z (N (s
  2) (N n (N n (N n (N n (N n (N n (N n (N n Z (N (s 0) Z Z)) Z) Z) Z) Z) Z) Z) Z) Z)) Z) Z) Z))
  (N (s 1) (N (s 2) (N n (N n (N (s 2) Z Z) Z) Z) Z) Z)) (N (s 3) (N n (N n Z (N (s 2) Z Z)) Z)
  Z)) (N (s 0) (N (s 3) (N n (N n Z (N (s 2) Z Z)) (N (s 1) (N n (N (s 0) Z Z) Z) Z)) Z) Z)) (N (s
  1) (N (s 2) (N (s 0) (N n (N n (N n (N n (N n (N n Z (N n (N (s 0) Z Z) Z)) Z) Z) (N (s 0) Z Z))
  Z) (N (s 3) (N n (N n (N n Z (N (s 0) Z Z)) (N (s 1) Z Z)) Z) Z)) Z) Z) Z)) (N (s 1) (N n (N n
  (N n (N n (N n (N n (N n (N n (N n Z (N n (N (s 1) Z Z) Z)) (N (s 2) Z Z)) Z) (N (s 0) Z Z)) Z)
  (N (s 3) (N (s 0) (N n (N n (N n Z (N n (N (s 0) Z Z) Z)) (N (s 1) Z Z)) Z) Z) Z)) (N (s 0) (N n
  (N n (N n (N n Z (N (s 0) Z Z)) Z) Z) Z) Z)) (N (s 2) Z Z)) Z) Z)) (N n (N n (N n (N n (N n (N n
  (N n (N n (N n Z (N (s 3) Z Z)) (N (s 0) Z Z)) (N (s 1) Z Z)) (N (s 1) (N n (N n Z (N (s 0) (N n
  (N n (N n Z (N (s 2) Z Z)) Z) Z) Z)) Z) Z)) (N (s 0) (N n (N n (N n Z (N (s 2) Z Z)) Z) Z) Z))
  (N (s 2) (N n (N n Z (N (s 3) (N n (N n (N n Z (N (s 0) Z Z)) Z) Z) Z)) Z) Z)) (N (s 1) Z Z)) Z)
  Z)

theorem ceT_ok : ceT.chk ceT [] = true := by decide +kernel

end Tr

/-- The segment `u = .X...X........X`. -/
def ceU : Board := false :: true :: (e 3 ++ true :: (e 8 ++ [true]))

theorem ce5 : g (e 5 ++ ceU) = 0 := Tr.sound Tr.ceT_ok _ _ rfl
theorem ce10 : g (e 10 ++ ceU) = 0 := Tr.sound Tr.ceT_ok _ _ rfl

/-! ### Final statements, for the game as defined in `InverseKcrossOdd` -/

open InverseKcrossOdd (sg NoRun)

/-- No three consecutive occupied cells. -/
def Legal (L : Board) : Prop := NoRun 3 (occ L)

/-- Sprague–Grundy value of a board of Inverse Treblecross: the value `sg 3` of `InverseKcrossOdd`
on a strip of `L.length` cells whose occupied cells are those marked in `L`. -/
noncomputable def G (L : Board) : ℕ := sg 3 L.length (occ L)

theorem G_eq {L : Board} (h : Legal L) : G L = g L := (g_eq_sg L h).symm

theorem legal_of_shift {L M : Board} (s : ℕ)
    (h : ∀ j, M[j]? = some true → L[s + j]? = some true) (hL : Legal L) : Legal M := by
  intro t
  obtain ⟨i, hi, h1⟩ := hL (s + t)
  refine ⟨i, hi, fun h2 => h1 ?_⟩
  rw [mem_occ] at h2 ⊢
  rw [Nat.add_assoc]; exact h _ h2

theorem Legal.left {p q : Board} (h : Legal (p ++ q)) : Legal p :=
  legal_of_shift 0 (fun j hj => by
    rw [Nat.zero_add, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1, hj]) h

theorem Legal.right {p q : Board} (h : Legal (p ++ q)) : Legal q :=
  legal_of_shift p.length (fun j hj => by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hj]) h

theorem Legal.app_e {p : Board} (h : Legal p) (n : ℕ) : Legal (p ++ e n) :=
  legal_of_shift 0 (fun j hj => by
    rw [Nat.zero_add]
    rcases Nat.lt_or_ge j p.length with h1 | h1
    · rwa [List.getElem?_append_left h1] at hj
    · rw [List.getElem?_append_right h1] at hj
      obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.1 hj
      simp at h3) h

theorem Legal.e_app {q : Board} (h : Legal q) (n : ℕ) : Legal (e n ++ q) := by
  intro t
  rcases Nat.lt_or_ge t n with h1 | h1
  · refine ⟨0, by omega, fun h2 => ?_⟩
    rw [mem_occ, List.getElem?_append_left (by simpa using h1)] at h2
    obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.1 h2
    simp at h3
  · obtain ⟨i, hi, h2⟩ := h (t - n)
    refine ⟨i, hi, fun h3 => h2 ?_⟩
    rw [mem_occ] at h3 ⊢
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate] at h3
    rwa [show t - n + i = t + i - n by omega]

/-- The function `χ₂` of the paper. -/
def chi2 (n : ℕ) : ℤ := [1, 0, -1, 1, 0, -1, 0, 1, -1, 0].getD (n % 10) 0

/-- `[a X b] ∈ R`, the regular set of the paper (`def:regular_states`): `χ₂(a) χ₂(b) = ±1`, or one
of `[X 6̄]`, `[6̄ X]`, `[X 1̄]`, `[1̄ X]`. -/
def InR (a b : ℕ) : Prop :=
  chi2 a * chi2 b = 1 ∨ chi2 a * chi2 b = -1 ∨ (a = 0 ∧ b % 10 = 6) ∨ (b = 0 ∧ a % 10 = 6) ∨
    (a = 0 ∧ b % 10 = 1) ∨ (b = 0 ∧ a % 10 = 1)

theorem chi2_zero (n : ℕ) : (Bad n ∧ chi2 n = 0) ∨ (¬ Bad n ∧ (chi2 n = 1 ∨ chi2 n = -1)) := by
  have h : n % 10 < 10 := Nat.mod_lt _ (by omega)
  have h5 : n % 5 = n % 10 % 5 := by omega
  unfold chi2 Bad
  rw [h5]
  generalize n % 10 = r at h
  interval_cases r <;> decide

theorem inR_iff (a b : ℕ) : InR a b ↔
    (¬ Bad a ∧ ¬ Bad b) ∨ (a = 0 ∧ b % 5 = 1) ∨ (b = 0 ∧ a % 5 = 1) := by
  have h6 : ∀ n, n % 5 = 1 ↔ n % 10 = 6 ∨ n % 10 = 1 := by intro n; omega
  unfold InR
  rw [h6, h6]
  rcases chi2_zero a with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ <;>
    rcases chi2_zero b with ⟨h3, h4⟩ | ⟨h3, h4 | h4⟩ <;>
    simp only [h1, h2, h3, h4] <;> norm_num <;> tauto

/-- **Conjecture `conj:cover`** of arXiv:2604.16759v2, for all `a, b ≥ 0`: a single-piece board
`[a X b]` has value at most `1` exactly when it is regular or one of `[1X1]`, `[1X4]`, `[4X1]`,
`[4X4]`; those four have value `1` and are not regular. -/
theorem conj_cover :
    (∀ a b, sg 3 (a + b + 1) {a} ≤ 1 ↔
      InR a b ∨ (a, b) ∈ ({(1, 1), (1, 4), (4, 1), (4, 4)} : Set (ℕ × ℕ))) ∧
    ∀ a b, (a, b) ∈ ({(1, 1), (1, 4), (4, 1), (4, 4)} : Set (ℕ × ℕ)) →
      sg 3 (a + b + 1) {a} = 1 ∧ ¬ InR a b := by
  constructor
  · intro a b
    rw [← g_single, cover_g, inR_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    tauto
  · intro a b h
    rw [← g_single, inR_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨g_1X1, by decide⟩
    · exact ⟨g_1X4, by decide⟩
    · exact ⟨(g_swap 4 1).trans g_1X4, by decide⟩
    · exact ⟨g_4X4, by decide⟩

/-- `conj:cover` restricted to `a, b ≥ 2`, as its first line reads: only `[4X4]` remains. -/
theorem conj_cover_two (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    sg 3 (a + b + 1) {a} ≤ 1 ↔ InR a b ∨ (a = 4 ∧ b = 4) := by
  rw [conj_cover.1]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by omega)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by omega)

/-- **Splitting rule**, for every `i` and arbitrary segments `u`, `v`:
`G([u X (5i+4) X v]) = G([u X 2]) ⊕ G([2 X v]) ⊕ (i mod 2)`. -/
theorem splitting_rule (i : ℕ) (u v : Board)
    (h : Legal (u ++ true :: (e (5 * i + 4) ++ true :: v))) :
    G (u ++ true :: (e (5 * i + 4) ++ true :: v)) =
      G (u ++ true :: e 2) ^^^ G (e 2 ++ true :: v) ^^^ (i % 2) := by
  have h1 : Legal (u ++ [true]) := Legal.left (q := e (5 * i + 4) ++ true :: v) (by simpa using h)
  have h2 : Legal (true :: v) := Legal.right (p := u ++ true :: e (5 * i + 4)) (by simpa using h)
  have h3 : Legal (u ++ true :: e 2) := by simpa using h1.app_e 2
  rw [G_eq h, G_eq h3, G_eq (h2.e_app 2),
    (laws eps (bl u + (5 * i + 4) + bl v + 1)).s (5 * i + 4) u v (by omega) (by omega),
    show (5 * i + 4) / 5 = i by omega]

/-- **Absorption** `G([8 X u]) = G([2 X u])`. -/
theorem absorb_eight (u : Board) (h : Legal (e 8 ++ true :: u)) :
    G (e 8 ++ true :: u) = G (e 2 ++ true :: u) := by
  have h2 : Legal (true :: u) := h.right
  rw [G_eq h, G_eq (h2.e_app 2), (laws eps (8 + bl u + 1)).m3 8 u rfl (by omega)]
  simp

/-- **Absorption** `G([X 7 X u]) = G([2 X u]) ⊕ 1`. -/
theorem absorb_seven (u : Board) (h : Legal (true :: (e 7 ++ true :: u))) :
    G (true :: (e 7 ++ true :: u)) = G (e 2 ++ true :: u) ^^^ 1 := by
  have h2 : Legal (true :: u) := Legal.right (p := true :: e 7) (by simpa using h)
  rw [G_eq h, G_eq (h2.e_app 2), (laws eps (7 + bl u + 1)).b2 7 u rfl (by omega)]

theorem ceU_legal : Legal ceU := by
  intro t
  by_contra hc
  push Not at hc
  have h0 := mem_occ.1 (hc 0 (by omega))
  have h1 := mem_occ.1 (hc 1 (by omega))
  have h2 : t < 15 := (List.getElem?_eq_some_iff.1 h0).1
  revert h0 h1
  interval_cases t <;> decide

/-- **The rule `G([10 u]) = G([5 u]) ⊕ 1` is false**: for `u = .X...X........X` both sides'
boards have value `0`. -/
theorem ten_five_false :
    Legal ceU ∧ G (e 10 ++ ceU) = 0 ∧ G (e 5 ++ ceU) = 0 ∧
      ¬ ∀ u : Board, Legal u → G (e 10 ++ u) = G (e 5 ++ u) ^^^ 1 := by
  have h1 : G (e 10 ++ ceU) = 0 := (G_eq (ceU_legal.e_app 10)).trans ce10
  have h2 : G (e 5 ++ ceU) = 0 := (G_eq (ceU_legal.e_app 5)).trans ce5
  refine ⟨ceU_legal, h1, h2, fun h => ?_⟩
  have := h ceU ceU_legal
  rw [h1, h2] at this
  exact absurd this (by decide)

/-- The rule does hold when the first gap `n` of the board has `n % 5 ∈ {0, 2, 3}`, `n ≥ 2`. -/
theorem half_period_end (n : ℕ) (u : Board) (h2 : 2 ≤ n) (hn : ¬ Bad n)
    (h : Legal (true :: u)) :
    G (e (n + 5) ++ true :: u) = G (e n ++ true :: u) ^^^ 1 := by
  rw [G_eq (h.e_app _), G_eq (h.e_app _), reg_row (a := n + 5) (by omega) (by omega),
    reg_row hn h2, show (1 : ℕ) = 1 % 2 from rfl, x1]
  congr 1
  split_ifs <;> omega

/-- **Part of `conj:preperiod`**: the half-period rule with `b_a = 0`, for every `a` with
`a mod 10 ∉ {1, 4, 6, 9}`. The remaining residues are not proved here. -/
theorem preperiod_partial (a b : ℕ) (ha : ¬ Bad a) (hb : 1 ≤ b) :
    sg 3 (a + (b + 5) + 1) {a} = sg 3 (a + b + 1) {a} ^^^ 1 := by
  rw [← g_single, ← g_single, half_period ha hb]

#print axioms conj_cover
#print axioms conj_cover_two
#print axioms splitting_rule
#print axioms absorb_eight
#print axioms absorb_seven
#print axioms ten_five_false
#print axioms preperiod_partial

end InverseKcrossRest
