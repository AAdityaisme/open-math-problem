/-
  Upper bounds (M3): Algorithms 1-4 of the paper (Proposition 1) as explicit legal move
  sequences, for every `n`:
  `A n ≤ a n`, `B n ≤ b n`, `C n ≤ c n`, `D n ≤ d n`.
-/
import Mehiri.Parity

namespace Mehiri

theorem mem_mk {f : ℕ → Peg} {q : Peg} : ∀ {n}, q ∈ mk f n → ∃ L, 1 ≤ L ∧ L ≤ n ∧ f L = q
  | 0, h => by simp [mk] at h
  | n + 1, h => by
      simp only [mk, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨n + 1, by omega, le_rfl, rfl⟩
      · obtain ⟨L, h1, h2, h3⟩ := mem_mk h
        exact ⟨L, h1, by omega, h3⟩

theorem notMem_mk {f : ℕ → Peg} {q : Peg} {n : ℕ} (h : ∀ L, 1 ≤ L → L ≤ n → f L ≠ q) :
    q ∉ mk f n := fun hm => by
  obtain ⟨L, h1, h2, h3⟩ := mem_mk hm
  exact h L h1 h2 h3

theorem mk_congr {f g : ℕ → Peg} (h : ∀ L, f L = g L) (n : ℕ) : mk f n = mk g n := by
  rw [funext h]

/-- Class `s` on peg `X`, the other class on its parity peg. -/
def twr (s : ℕ) (X : Peg) (n : ℕ) : List Peg := mk (fun L => if L % 2 = s then X else parPeg L) n

/-- The parity peg of class `s`. -/
def parS (s : ℕ) : Peg := if s = 1 then .O else .E

/-- The three pegs of class `s`. -/
def ClassPeg (s : ℕ) (X : Peg) : Prop := X = .N1 ∨ X = .N2 ∨ X = parS s

theorem classPeg_third {s : ℕ} {X Y : Peg} (hX : ClassPeg s X) (hY : ClassPeg s Y) (hXY : X ≠ Y) :
    ∃ Z, ClassPeg s Z ∧ Z ≠ X ∧ Z ≠ Y := by
  unfold ClassPeg at *
  unfold parS at *
  split_ifs at * <;>
  rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;> simp_all <;>
  first
  | exact ⟨.N1, by simp⟩
  | exact ⟨.N2, by simp⟩
  | exact ⟨.O, by simp⟩
  | exact ⟨.E, by simp⟩

theorem classPeg_allowed {s L : ℕ} {X : Peg} (hs : s < 2) (hL : L % 2 = s) (hX : ClassPeg s X) :
    allowed L X := by
  unfold ClassPeg parS at hX
  rcases hX with rfl | rfl | h
  · trivial
  · trivial
  · split_ifs at h <;> subst h <;> simp [allowed] <;> omega

theorem parPeg_ne_of_classPeg {s L : ℕ} {X : Peg} (hs : s < 2) (hL : ¬ L % 2 = s)
    (hX : ClassPeg s X) : parPeg L ≠ X := by
  unfold ClassPeg parS at hX
  unfold parPeg
  rcases hX with rfl | rfl | rfl <;> split_ifs <;> simp_all <;> omega

theorem notMem_twr {s : ℕ} (hs : s < 2) {Z X : Peg} (hX : ClassPeg s X) (hZX : Z ≠ X) (n : ℕ) :
    X ∉ twr s Z n := by
  apply notMem_mk
  intro L _ _
  split_ifs with h
  · exact hZX
  · exact parPeg_ne_of_classPeg hs h hX

/-- Three-peg transfer of the tower of class `s` (the paper's `H3`). -/
theorem twr_move {s : ℕ} (hs : s < 2) : ∀ (n : ℕ) {X Y : Peg}, ClassPeg s X → ClassPeg s Y →
    X ≠ Y → Reach allowed (twr s X n) (twr s Y n) (h3 (cnt (fun L => L % 2 = s) n))
  | 0, X, Y, _, _, _ => by
      show Reach allowed [] [] _
      simpa [h3, cnt] using Reach.refl _
  | n + 1, X, Y, hX, hY, hXY => by
      by_cases hc : (n + 1) % 2 = s
      · obtain ⟨Z, hZ, hZX, hZY⟩ := classPeg_third hX hY hXY
        have h1 := (twr_move hs n hX hZ hZX.symm).lift X
        have hl : HeadLegal allowed X Y (twr s Z n) := by
          refine ⟨hXY, ?_, ?_, notMem_twr hs hX hZX n, notMem_twr hs hY hZY n⟩
          · unfold twr; rw [length_mk]; exact classPeg_allowed hs hc hX
          · unfold twr; rw [length_mk]; exact classPeg_allowed hs hc hY
        have h2 := (twr_move hs n hZ hY hZY).lift Y
        have := h1.trans (Reach.step (Step.head hl) h2)
        have e : twr s X (n + 1) = X :: twr s X n := by simp [twr, mk, hc]
        have e' : twr s Y (n + 1) = Y :: twr s Y n := by simp [twr, mk, hc]
        rw [e, e']
        convert this using 1
        simp only [cnt, hc, if_true, h3, pow_succ]
        have : 1 ≤ 2 ^ cnt (fun L => L % 2 = s) n := Nat.one_le_two_pow
        omega
      · have h1 := (twr_move hs n hX hY hXY).lift (parPeg (n + 1))
        have e : twr s X (n + 1) = parPeg (n + 1) :: twr s X n := by simp [twr, mk, hc]
        have e' : twr s Y (n + 1) = parPeg (n + 1) :: twr s Y n := by simp [twr, mk, hc]
        rw [e, e']
        simpa [cnt, hc] using h1

theorem twr_par (s n : ℕ) (hs : s < 2) : twr s (parS s) n = sep n := by
  unfold twr sep; apply mk_congr; intro L
  unfold parS parPeg; split_ifs <;> first | rfl | omega

theorem twr_tgtC (n : ℕ) : twr 0 .N2 n = tgtC n := by
  unfold twr tgtC; apply mk_congr; intro L
  unfold parPeg; split_ifs <;> first | rfl | omega

theorem twr_tgtD (n : ℕ) : twr 1 .N2 n = tgtD n := by
  unfold twr tgtD; apply mk_congr; intro L
  unfold parPeg; split_ifs <;> first | rfl | omega

theorem classPeg_N1 (s : ℕ) : ClassPeg s .N1 := Or.inl rfl
theorem classPeg_N2 (s : ℕ) : ClassPeg s .N2 := Or.inr (Or.inl rfl)
theorem classPeg_par (s : ℕ) : ClassPeg s (parS s) := Or.inr (Or.inr rfl)

/-- Class-`s` tower from `X` to `Y` starting from / ending at named states. -/
theorem move_even_E_N2 (n : ℕ) : Reach allowed (sep n) (tgtC n) (h3 (n / 2)) := by
  have := twr_move (s := 0) (by norm_num) n (classPeg_par 0) (classPeg_N2 0) (by simp [parS])
  rw [twr_par 0 n (by norm_num), twr_tgtC, cnt_mod 0 (by norm_num)] at this
  simpa using this

theorem move_odd_O_N2 (n : ℕ) : Reach allowed (sep n) (tgtD n) (h3 ((n + 1) / 2)) := by
  have := twr_move (s := 1) (by norm_num) n (classPeg_par 1) (classPeg_N2 1) (by simp [parS])
  rw [twr_par 1 n (by norm_num), twr_tgtD, cnt_mod 1 (by norm_num)] at this
  exact this

theorem start_succ (n : ℕ) : start (n + 1) = .N1 :: start n := rfl
theorem sep_succ (n : ℕ) : sep (n + 1) = parPeg (n + 1) :: sep n := rfl
theorem tgtA_succ (n : ℕ) : tgtA (n + 1) = .N2 :: tgtA n := rfl
theorem tgtC_succ (n : ℕ) :
    tgtC (n + 1) = (if (n + 1) % 2 = 1 then .O else .N2) :: tgtC n := rfl
theorem tgtD_succ (n : ℕ) :
    tgtD (n + 1) = (if (n + 1) % 2 = 1 then .N2 else .E) :: tgtD n := rfl

theorem notMem_sep_N (n : ℕ) {X : Peg} (hX : X = .N1 ∨ X = .N2) : X ∉ sep n := by
  apply notMem_mk; intro L _ _; unfold parPeg
  rcases hX with rfl | rfl <;> split_ifs <;> simp

theorem headLegal_sep (n : ℕ) : HeadLegal allowed .N1 .N2 (sep n) :=
  ⟨by simp, trivial, trivial, notMem_sep_N n (Or.inl rfl), notMem_sep_N n (Or.inr rfl)⟩

@[simp] theorem length_start (n : ℕ) : (start n).length = n := length_mk _ n
@[simp] theorem length_sep (n : ℕ) : (sep n).length = n := length_mk _ n
@[simp] theorem length_tgtA (n : ℕ) : (tgtA n).length = n := length_mk _ n
@[simp] theorem length_tgtC (n : ℕ) : (tgtC n).length = n := length_mk _ n
@[simp] theorem length_tgtD (n : ℕ) : (tgtD n).length = n := length_mk _ n

theorem notMem_tgtC {X : Peg} (h1 : X ≠ .O) (h2 : X ≠ .N2) (n : ℕ) : X ∉ tgtC n := by
  apply notMem_mk; intro L _ _; split_ifs
  · exact fun h => h1 h.symm
  · exact fun h => h2 h.symm

theorem notMem_tgtD {X : Peg} (h1 : X ≠ .N2) (h2 : X ≠ .E) (n : ℕ) : X ∉ tgtD n := by
  apply notMem_mk; intro L _ _; split_ifs
  · exact fun h => h1 h.symm
  · exact fun h => h2 h.symm

/-- Algorithms B, C, D (Proposition 1), by simultaneous induction. -/
def UB (n : ℕ) : Prop := Reach allowed (start n) (sep n) (b n) ∧
    Reach allowed (start n) (tgtC n) (c n) ∧ Reach allowed (start n) (tgtD n) (d n)

theorem ub_zero : UB 0 := ⟨Reach.refl _, Reach.refl _, Reach.refl _⟩

theorem ub_one : UB 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply Reach.single; apply Step.head
    refine ⟨by decide, trivial, ?_, by simp [mk], by simp [mk]⟩
    first | trivial | (show (1 : ℕ) % 2 = 1; rfl)

theorem ub_step (m : ℕ) (h0 : UB m) (h1 : UB (m + 1)) : UB (m + 2) := by
  obtain ⟨b0, -, -⟩ := h0
  obtain ⟨b1, c1, d1⟩ := h1
  rcases Nat.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
  · -- m even, m + 2 even
    have hm2 : (m + 2) % 2 = 0 := by omega
    have hm1 : (m + 1) % 2 = 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · -- b: C(m+1), disc m+2 to E, evens N2 → E
      have hl : HeadLegal allowed .N1 .E (tgtC (m + 1)) :=
        ⟨by decide, trivial, by simp [allowed]; omega, notMem_tgtC (by decide) (by decide) _,
          notMem_tgtC (by decide) (by decide) _⟩
      have := (c1.lift .N1).trans (Reach.step (Step.head hl) ((move_even_E_N2 (m + 1)).symm.lift .E))
      rw [b.eq_3, if_pos hm2]
      have e : sep (m + 2) = .E :: sep (m + 1) := by
        rw [sep_succ]; congr 1; unfold parPeg; rw [if_neg (by omega)]
      rw [e, start_succ]; convert this using 1 <;> omega
    · -- c: B(m+1), disc m+2 to N2, evens E → N2
      have := (b1.lift .N1).trans (Reach.step (Step.head (headLegal_sep _))
        ((move_even_E_N2 (m + 1)).lift .N2))
      rw [c.eq_3, if_pos hm2]
      have e : tgtC (m + 2) = .N2 :: tgtC (m + 1) := by rw [tgtC_succ, if_neg (by omega)]
      rw [e, start_succ]; convert this using 1 <;> omega
    · -- d: B(m), disc m+1 to N2, evens E → N2, disc m+2 to E, evens back, odds O → N2
      have s1 := (b0.lift .N1).lift .N1
      have s2 : Reach allowed (.N1 :: .N1 :: sep m) (.N1 :: .N2 :: sep m) 1 :=
        Reach.single (Step.tail _ (Step.head (headLegal_sep m)))
      have s3 := ((move_even_E_N2 m).lift .N2).lift .N1
      have hl : HeadLegal allowed .N1 .E (.N2 :: tgtC m) := by
        refine ⟨by decide, trivial, by simp [allowed]; omega, ?_, ?_⟩
        · simp only [List.mem_cons, not_or]; exact ⟨by decide, notMem_tgtC (by decide) (by decide) _⟩
        · simp only [List.mem_cons, not_or]; exact ⟨by decide, notMem_tgtC (by decide) (by decide) _⟩
      have s4 : Reach allowed (.N1 :: .N2 :: tgtC m) (.E :: .N2 :: tgtC m) 1 :=
        Reach.single (Step.head hl)
      have s5 := ((move_even_E_N2 m).symm.lift .N2).lift .E
      have s6 := ((move_odd_O_N2 m).lift .N2).lift .E
      have := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
      rw [d.eq_3, if_pos hm2]
      have e : tgtD (m + 2) = .E :: .N2 :: tgtD m := by
        rw [tgtD_succ, tgtD_succ, if_neg (by omega), if_pos hm1]
      rw [e, start_succ, start_succ]
      have e2 : (m + 1) / 2 = m / 2 := by omega
      rw [e2] at this
      convert this using 1 <;> omega
  · -- m odd, m + 2 odd
    have hm2 : (m + 2) % 2 = 1 := by omega
    have hm1 : (m + 1) % 2 = 0 := by omega
    have e2 : (m + 1 + 1) / 2 = (m + 1) / 2 := by omega
    refine ⟨?_, ?_, ?_⟩
    · -- b: D(m+1), disc m+2 to O, odds N2 → O
      have hl : HeadLegal allowed .N1 .O (tgtD (m + 1)) :=
        ⟨by decide, trivial, by simp [allowed]; omega, notMem_tgtD (by decide) (by decide) _,
          notMem_tgtD (by decide) (by decide) _⟩
      have := (d1.lift .N1).trans (Reach.step (Step.head hl) ((move_odd_O_N2 (m + 1)).symm.lift .O))
      rw [b.eq_3, if_neg (by omega)]
      have e : sep (m + 2) = .O :: sep (m + 1) := by
        rw [sep_succ]; congr 1; unfold parPeg; rw [if_pos hm2]
      rw [e, start_succ, ← e2]; convert this using 1 <;> omega
    · -- c: B(m), disc m+1 to N2, odds O → N2, disc m+2 to O, odds back, evens E → N2
      have s1 := (b0.lift .N1).lift .N1
      have s2 : Reach allowed (.N1 :: .N1 :: sep m) (.N1 :: .N2 :: sep m) 1 :=
        Reach.single (Step.tail _ (Step.head (headLegal_sep m)))
      have s3 := ((move_odd_O_N2 m).lift .N2).lift .N1
      have hl : HeadLegal allowed .N1 .O (.N2 :: tgtD m) := by
        refine ⟨by decide, trivial, by simp [allowed]; omega, ?_, ?_⟩
        · simp only [List.mem_cons, not_or]; exact ⟨by decide, notMem_tgtD (by decide) (by decide) _⟩
        · simp only [List.mem_cons, not_or]; exact ⟨by decide, notMem_tgtD (by decide) (by decide) _⟩
      have s4 : Reach allowed (.N1 :: .N2 :: tgtD m) (.O :: .N2 :: tgtD m) 1 :=
        Reach.single (Step.head hl)
      have s5 := ((move_odd_O_N2 m).symm.lift .N2).lift .O
      have s6 := ((move_even_E_N2 m).lift .N2).lift .O
      have := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
      rw [c.eq_3, if_neg (by omega)]
      have e : tgtC (m + 2) = .O :: .N2 :: tgtC m := by
        rw [tgtC_succ, tgtC_succ, if_pos hm2, if_neg (by omega)]
      rw [e, start_succ, start_succ]
      convert this using 1 <;> omega
    · -- d: B(m+1), disc m+2 to N2, odds O → N2
      have := (b1.lift .N1).trans (Reach.step (Step.head (headLegal_sep _))
        ((move_odd_O_N2 (m + 1)).lift .N2))
      rw [d.eq_3, if_neg (by omega)]
      have e : tgtD (m + 2) = .N2 :: tgtD (m + 1) := by rw [tgtD_succ, if_pos hm2]
      rw [e, start_succ, ← e2]; convert this using 1 <;> omega

theorem upper_bcd : ∀ n, UB n := by
  have : ∀ n, UB n ∧ UB (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨ub_zero, ub_one⟩
    | succ n ih => exact ⟨ih.2, ub_step n ih.1 ih.2⟩
  exact fun n => (this n).1

/-- Algorithm A: separate, move disc `n` to `N2`, collect (the mirror image of `B(n-1)`, reversed). -/
theorem upper_a : ∀ n, Reach allowed (start n) (tgtA n) (a n)
  | 0 => Reach.refl _
  | n + 1 => by
      have hb := (upper_bcd n).1
      have hr : Reach allowed (sep n) (tgtA n) (b n) := by
        have := reach_swP hb
        rw [swP_start, swP_sep] at this
        exact this.symm
      have := (hb.lift .N1).trans (Reach.step (Step.head (headLegal_sep n)) (hr.lift .N2))
      rw [start_succ, tgtA_succ]
      convert this using 1; simp [a]; omega

/-- **Proposition 1 of the paper (upper bounds), for every `n`**, together with reachability. -/
theorem A_le (n : ℕ) : A n ≤ a n := dist_le (upper_a n)
theorem B_le (n : ℕ) : B n ≤ b n := dist_le (upper_bcd n).1
theorem C_le (n : ℕ) : C n ≤ c n := dist_le (upper_bcd n).2.1
theorem D_le (n : ℕ) : D n ≤ d n := dist_le (upper_bcd n).2.2

theorem reach_B (n : ℕ) : Reach allowed (start n) (sep n) (B n) := reach_dist (upper_bcd n).1
theorem reach_A (n : ℕ) : Reach allowed (start n) (tgtA n) (A n) := reach_dist (upper_a n)
theorem reach_C (n : ℕ) : Reach allowed (start n) (tgtC n) (C n) := reach_dist (upper_bcd n).2.1
theorem reach_D (n : ℕ) : Reach allowed (start n) (tgtD n) (D n) := reach_dist (upper_bcd n).2.2

end Mehiri
