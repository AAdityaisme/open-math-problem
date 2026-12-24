/-
  Theorem I of proof.md (Section 10.5), together with Theorems G.1/G.2 (Section 7): for every
  `n ≥ 1` and each of the four objectives every path in which the largest disc makes the detour
  `N1 → r → q` is strictly longer than the optimum.  Hence **Conjecture 1 holds for every n**.
-/
import Mehiri.Main

namespace Mehiri

theorem tri3 {a b c d : List (Fin 3)} (h1 : a.length = b.length) (h2 : b.length = c.length)
    (h3 : c.length = d.length) : d3 a d ≤ d3 a b + d3 b c + d3 c d := by
  have := tri h1 (h2.trans h3)
  have := tri h2 h3
  omega

theorem sep_lb (m : ℕ) {k : ℕ} (h : Reach allowed (start m) (sep m) k) : beta m ≤ k := by
  rcases m with _ | m
  · simp [beta, anc]
  · exact (anchor (m + 1) (by omega)).1 k h

theorem parPeg_odd (k : ℕ) : parPeg (2 * k + 1) = .O := by unfold parPeg; rw [if_pos (by omega)]
theorem parPeg_even (k : ℕ) : parPeg (2 * k + 1 + 1) = .E := by
  unfold parPeg; rw [if_neg (by omega)]

theorem PC_start (m : ℕ) : PC m (start m) = rep ((m + 1) / 2) 0 := PC_mk m (fun _ _ => rfl)
theorem PO_start (m : ℕ) : PO m (start m) = rep (m / 2) 0 := PO_mk m (fun _ _ => rfl)
theorem PC_sep' (m : ℕ) : PC m (sep m) = rep ((m + 1) / 2) 1 := PC_mk m (fun L _ => pf_parPeg L)
theorem PO_sep' (m : ℕ) : PO m (sep m) = rep (m / 2) 1 := PO_mk m (fun L _ => pf_parPeg L)

/-! ### (b), every `n = m + 1` (Theorem G.3 lower bound and Theorem I(b)) -/

theorem detB (m : ℕ) {K : ℕ} (h : Norm allowed (start m) .N1 (sep m) (parPeg (m + 1)) K 2) :
    B (m + 1) < K := by
  obtain ⟨r, z₁, z₂, k₁, k₂, k₃, hl1, hl2, h1, h2, h3, rfl⟩ := h.two_inv
  have lz1 : z₁.length = m := h1.length_eq.trans (length_start _)
  have lz2 : z₂.length = m := h2.length_eq.trans lz1
  have v1 := h1.valid (valid_start _)
  have v2 := h2.valid v1
  rcases det_rm lz1 hl1 hl2.1 with rfl | hr
  swap; · exact absurd hr hl2.1
  have e := gate_sep v1 hl1.2.2.2.1 hl1.2.2.2.2
  rw [lz1] at e; subst e
  have hb := sep_lb _ h1
  have s2 := splitm m h2 (valid_sep _)
  have s3 := splitm m h3 v2
  have eZ : PO m z₂ = rep (m / 2) 0 :=
    PO_tower m v2 lz2 (X := .N2) (Y := parPeg (m + 1)) (fun _ _ => trivial)
      (fun _ hL => allowed_par_class hL) hl2.2.2.2.1 hl2.2.2.2.2 (by rw [pf_parPeg]; decide)
      (by decide) (by rw [pf_parPeg]; decide)
  rw [PO_sep', eZ, tw _ (by decide)] at s2
  rw [PO_sep', eZ, tw _ (by decide)] at s3
  have hB := B_le (m + 1)
  rcases m with _ | m
  · have : b (0 + 1) = 1 := by decide
    omega
  · have := thmI_arith_b (m + 1 + 1) (by omega)
    rw [show m + 1 + 1 - 1 = m + 1 by omega, pow_succ] at this
    have := Nat.one_le_two_pow (n := (m + 1) / 2)
    omega

/-! ### (c) -/

/-- Theorem I(c): `n = 2k + 1`, detour `N1 → N2 → O`. -/
theorem detC_odd (k : ℕ) {K : ℕ} (h : Norm allowed (start (2 * k)) .N1 (tgtC (2 * k)) .O K 2) :
    C (2 * k + 1) < K := by
  obtain ⟨r, z₁, z₂, k₁, k₂, k₃, hl1, hl2, h1, h2, h3, rfl⟩ := h.two_inv
  have lz1 : z₁.length = 2 * k := h1.length_eq.trans (length_start _)
  have lz2 : z₂.length = 2 * k := h2.length_eq.trans lz1
  have v1 := h1.valid (valid_start _)
  have v2 := h2.valid v1
  rcases det_rm lz1 hl1 hl2.1 with rfl | hr
  swap; · exact absurd (hr.trans (parPeg_odd k)) hl2.1
  have e := gate_sep v1 hl1.2.2.2.1 hl1.2.2.2.2
  rw [lz1] at e; subst e
  have hb := sep_lb _ h1
  have s2 := splitm (2 * k) h2 (valid_sep _)
  have s3 := splitm (2 * k) h3 v2
  have eZ : PO (2 * k) z₂ = rep (2 * k / 2) 0 :=
    PO_tower (2 * k) v2 lz2 (X := .N2) (Y := .O) (fun _ _ => trivial)
      (fun L hL => by simp only [allowed]; omega) hl2.2.2.2.1 hl2.2.2.2.2 (by decide)
      (by decide) (by decide)
  have eT : PO (2 * k) (tgtC (2 * k)) = rep (2 * k / 2) 1 :=
    PO_mk (2 * k) (f := fun L => if L % 2 = 1 then .O else .N2)
      (fun L hL => by rw [if_pos (by omega)]; rfl)
  have eTc : PC (2 * k) (tgtC (2 * k)) = rep ((2 * k + 1) / 2) 2 :=
    PC_mk (2 * k) (f := fun L => if L % 2 = 1 then .O else .N2)
      (fun L hL => by rw [if_neg (by omega)]; rfl)
  rw [PO_sep', eZ, tw _ (by decide)] at s2
  rw [eZ, eT, tw _ (by decide)] at s3
  have t := tri (u := PC (2 * k) (sep (2 * k))) (v := PC (2 * k) z₂) (w := PC (2 * k) (tgtC (2 * k)))
    (by rw [lenPC _ (length_sep _), lenPC _ lz2]) (by rw [lenPC _ lz2, lenPC _ (length_tgtC _)])
  rw [PC_sep', eTc, tw _ (by decide)] at t
  rw [PC_sep'] at s2; rw [eTc] at s3
  rw [show 2 * k / 2 = k by omega] at s2 s3
  rw [show (2 * k + 1) / 2 = k by omega] at t s2 s3
  have hC := C_le (2 * k + 1)
  rcases k with _ | k
  · have : c (2 * 0 + 1) = 1 := by decide
    omega
  · have := thmI_arith_c (k + 1) (by omega)
    have := Nat.one_le_two_pow (n := k + 1)
    omega

/-- Theorem G.1 (lower-bound half): `n = 2k + 2`, detour `N1 → E → N2`. -/
theorem detC_even (k : ℕ) {K : ℕ}
    (h : Norm allowed (start (2 * k + 1)) .N1 (tgtC (2 * k + 1)) .N2 K 2) :
    C (2 * k + 1 + 1) < K := by
  obtain ⟨r, z₁, z₂, k₁, k₂, k₃, hl1, hl2, h1, h2, h3, rfl⟩ := h.two_inv
  have lz1 : z₁.length = 2 * k + 1 := h1.length_eq.trans (length_start _)
  have lz2 : z₂.length = 2 * k + 1 := h2.length_eq.trans lz1
  have v1 := h1.valid (valid_start _)
  have v2 := h2.valid v1
  rcases det_rm lz1 hl1 hl2.1 with hr | hr
  · exact absurd hr hl2.1
  rw [parPeg_even] at hr; subst hr
  have s1 := splitm (2 * k + 1) h1 (valid_start _)
  have s2 := splitm (2 * k + 1) h2 v1
  have s3 := splitm (2 * k + 1) h3 v2
  have hE : ∀ L, ¬ L % 2 = (2 * k + 1) % 2 → allowed L .E := fun L hL => by
    simp only [allowed]; omega
  have e1 : PO (2 * k + 1) z₁ = rep ((2 * k + 1) / 2) 2 :=
    PO_tower _ v1 lz1 (X := .N1) (Y := .E) (fun _ _ => trivial) hE hl1.2.2.2.1 hl1.2.2.2.2
      (by decide) (by decide) (by decide)
  have e2 : PO (2 * k + 1) z₂ = rep ((2 * k + 1) / 2) 0 :=
    PO_tower _ v2 lz2 (X := .E) (Y := .N2) hE (fun _ _ => trivial) hl2.2.2.2.1 hl2.2.2.2.2
      (by decide) (by decide) (by decide)
  have eT : PO (2 * k + 1) (tgtC (2 * k + 1)) = rep ((2 * k + 1) / 2) 2 :=
    PO_mk (2 * k + 1) (f := fun L => if L % 2 = 1 then .O else .N2)
      (fun L hL => by rw [if_neg (by omega)]; rfl)
  have eTc : PC (2 * k + 1) (tgtC (2 * k + 1)) = rep ((2 * k + 1 + 1) / 2) 1 :=
    PC_mk (2 * k + 1) (f := fun L => if L % 2 = 1 then .O else .N2)
      (fun L hL => by rw [if_pos (by omega)]; rfl)
  rw [PO_start, e1, tw _ (by decide)] at s1
  rw [e1, e2, tw _ (by decide)] at s2
  rw [e2, eT, tw _ (by decide)] at s3
  have t := tri3 (a := PC (2 * k + 1) (start (2 * k + 1))) (b := PC (2 * k + 1) z₁)
    (c := PC (2 * k + 1) z₂) (d := PC (2 * k + 1) (tgtC (2 * k + 1)))
    (by rw [lenPC _ (length_start _), lenPC _ lz1]) (by rw [lenPC _ lz1, lenPC _ lz2])
    (by rw [lenPC _ lz2, lenPC _ (length_tgtC _)])
  rw [PC_start, eTc, tw _ (by decide)] at t
  rw [PC_start] at s1; rw [eTc] at s3
  rw [show (2 * k + 1) / 2 = k by omega] at s2
  rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega] at s1 s3
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, pow_succ] at t
  have hC := C_le (2 * k + 1 + 1)
  have := thmG1_arith k
  rw [show 2 * k + 2 = 2 * k + 1 + 1 from rfl] at this
  have := Nat.one_le_two_pow (n := k)
  omega

/-! ### (d) -/

/-- Theorem I(d): `n = 2k + 2`, detour `N1 → N2 → E`. -/
theorem detD_even (k : ℕ) {K : ℕ}
    (h : Norm allowed (start (2 * k + 1)) .N1 (tgtD (2 * k + 1)) .E K 2) :
    D (2 * k + 1 + 1) < K := by
  obtain ⟨r, z₁, z₂, k₁, k₂, k₃, hl1, hl2, h1, h2, h3, rfl⟩ := h.two_inv
  have lz1 : z₁.length = 2 * k + 1 := h1.length_eq.trans (length_start _)
  have lz2 : z₂.length = 2 * k + 1 := h2.length_eq.trans lz1
  have v1 := h1.valid (valid_start _)
  have v2 := h2.valid v1
  rcases det_rm lz1 hl1 hl2.1 with rfl | hr
  swap; · exact absurd (hr.trans (parPeg_even k)) hl2.1
  have e := gate_sep v1 hl1.2.2.2.1 hl1.2.2.2.2
  rw [lz1] at e; subst e
  have hb := sep_lb _ h1
  have s2 := splitm (2 * k + 1) h2 (valid_sep _)
  have s3 := splitm (2 * k + 1) h3 v2
  have eZ : PO (2 * k + 1) z₂ = rep ((2 * k + 1) / 2) 0 :=
    PO_tower _ v2 lz2 (X := .N2) (Y := .E) (fun _ _ => trivial)
      (fun L hL => by simp only [allowed]; omega) hl2.2.2.2.1 hl2.2.2.2.2 (by decide)
      (by decide) (by decide)
  have eT : PO (2 * k + 1) (tgtD (2 * k + 1)) = rep ((2 * k + 1) / 2) 1 :=
    PO_mk (2 * k + 1) (f := fun L => if L % 2 = 1 then .N2 else .E)
      (fun L hL => by rw [if_neg (by omega)]; rfl)
  have eTc : PC (2 * k + 1) (tgtD (2 * k + 1)) = rep ((2 * k + 1 + 1) / 2) 2 :=
    PC_mk (2 * k + 1) (f := fun L => if L % 2 = 1 then .N2 else .E)
      (fun L hL => by rw [if_pos (by omega)]; rfl)
  rw [PO_sep', eZ, tw _ (by decide)] at s2
  rw [eZ, eT, tw _ (by decide)] at s3
  have t := tri (u := PC (2 * k + 1) (sep (2 * k + 1))) (v := PC (2 * k + 1) z₂)
    (w := PC (2 * k + 1) (tgtD (2 * k + 1)))
    (by rw [lenPC _ (length_sep _), lenPC _ lz2]) (by rw [lenPC _ lz2, lenPC _ (length_tgtD _)])
  rw [PC_sep', eTc, tw _ (by decide)] at t
  rw [PC_sep'] at s2; rw [eTc] at s3
  rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega] at s2 s3
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega] at t
  have hD := D_le (2 * k + 1 + 1)
  have := thmI_arith_d (k + 1) (by omega)
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega,
    pow_succ] at this
  have := Nat.one_le_two_pow (n := k)
  have : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  omega

/-- Theorem G.2 (lower-bound half): `n = 2k + 1`, detour `N1 → O → N2`. -/
theorem detD_odd (k : ℕ) {K : ℕ} (h : Norm allowed (start (2 * k)) .N1 (tgtD (2 * k)) .N2 K 2) :
    D (2 * k + 1) < K := by
  obtain ⟨r, z₁, z₂, k₁, k₂, k₃, hl1, hl2, h1, h2, h3, rfl⟩ := h.two_inv
  have lz1 : z₁.length = 2 * k := h1.length_eq.trans (length_start _)
  have lz2 : z₂.length = 2 * k := h2.length_eq.trans lz1
  have v1 := h1.valid (valid_start _)
  have v2 := h2.valid v1
  rcases det_rm lz1 hl1 hl2.1 with hr | hr
  · exact absurd hr hl2.1
  rw [parPeg_odd] at hr; subst hr
  have s1 := splitm (2 * k) h1 (valid_start _)
  have s2 := splitm (2 * k) h2 v1
  have s3 := splitm (2 * k) h3 v2
  have hO : ∀ L, ¬ L % 2 = (2 * k) % 2 → allowed L .O := fun L hL => by
    simp only [allowed]; omega
  have e1 : PO (2 * k) z₁ = rep (2 * k / 2) 2 :=
    PO_tower _ v1 lz1 (X := .N1) (Y := .O) (fun _ _ => trivial) hO hl1.2.2.2.1 hl1.2.2.2.2
      (by decide) (by decide) (by decide)
  have e2 : PO (2 * k) z₂ = rep (2 * k / 2) 0 :=
    PO_tower _ v2 lz2 (X := .O) (Y := .N2) hO (fun _ _ => trivial) hl2.2.2.2.1 hl2.2.2.2.2
      (by decide) (by decide) (by decide)
  have eT : PO (2 * k) (tgtD (2 * k)) = rep (2 * k / 2) 2 :=
    PO_mk (2 * k) (f := fun L => if L % 2 = 1 then .N2 else .E)
      (fun L hL => by rw [if_pos (by omega)]; rfl)
  have eTc : PC (2 * k) (tgtD (2 * k)) = rep ((2 * k + 1) / 2) 1 :=
    PC_mk (2 * k) (f := fun L => if L % 2 = 1 then .N2 else .E)
      (fun L hL => by rw [if_neg (by omega)]; rfl)
  rw [PO_start, e1, tw _ (by decide)] at s1
  rw [e1, e2, tw _ (by decide)] at s2
  rw [e2, eT, tw _ (by decide)] at s3
  have t := tri3 (a := PC (2 * k) (start (2 * k))) (b := PC (2 * k) z₁)
    (c := PC (2 * k) z₂) (d := PC (2 * k) (tgtD (2 * k)))
    (by rw [lenPC _ (length_start _), lenPC _ lz1]) (by rw [lenPC _ lz1, lenPC _ lz2])
    (by rw [lenPC _ lz2, lenPC _ (length_tgtD _)])
  rw [PC_start, eTc, tw _ (by decide)] at t
  rw [PC_start] at s1; rw [eTc] at s3
  rw [show 2 * k / 2 = k by omega] at s1 s2 s3
  rw [show (2 * k + 1) / 2 = k by omega] at t s1 s3
  have hD := D_le (2 * k + 1)
  have := thmG2_arith k
  have : 2 ^ (k + 2) = 2 ^ k * 4 := by ring
  have := Nat.one_le_two_pow (n := k)
  omega

/-! ### Conjecture 1 -/

theorem geo1 {u v x y : List Peg} {p q : Peg} (hu : u = p :: x) (hv : v = q :: y) (hpq : p ≠ q)
    (hdet : ∀ K, Norm allowed x p y q K 2 → dist allowed u v < K)
    (π : Path allowed u v) (hopt : π.length = dist allowed u v) : π.topMoves = [(p, q)] := by
  subst hu hv
  exact geodesic_single atMostThree_allowed hpq hdet π hopt

theorem tgtC_odd (k : ℕ) : tgtC (2 * k + 1) = .O :: tgtC (2 * k) := by
  rw [tgtC_succ, if_pos (by omega)]
theorem tgtC_even (k : ℕ) : tgtC (2 * k + 1 + 1) = .N2 :: tgtC (2 * k + 1) := by
  rw [tgtC_succ, if_neg (by omega)]
theorem tgtD_odd (k : ℕ) : tgtD (2 * k + 1) = .N2 :: tgtD (2 * k) := by
  rw [tgtD_succ, if_pos (by omega)]
theorem tgtD_even (k : ℕ) : tgtD (2 * k + 1 + 1) = .E :: tgtD (2 * k + 1) := by
  rw [tgtD_succ, if_neg (by omega)]

/-- **Conjecture 1 of Mehiri (arXiv:2510.22361), for every `n ≥ 1`** (Theorem I of proof.md):
in every optimal solution of each objective the largest disc moves exactly once, from `N1` to
`N2` (a), to `p(n)` (b), to `N2`/`O` for `n` even/odd (c), to `N2`/`E` for `n` odd/even (d). -/
theorem conjecture1 : Conjecture1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨fun π hπ => ?_, fun π hπ => ?_, fun π hπ => ?_, fun π hπ => ?_⟩
  · refine geo1 (start_succ m) (tgtA_succ m) (by decide) (fun K hK => ?_) π hπ
    have := detA_gt m hK
    have := thmH m
    have := B_le m
    show A (m + 1) < K
    omega
  · exact geo1 (start_succ m) (sep_succ m) (parPeg_ne_N1 _).symm (fun K hK => detB m hK) π hπ
  · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [if_neg (by omega)]
      exact geo1 (start_succ _) (tgtC_odd k) (by decide) (fun K hK => detC_odd k hK) π hπ
    · rw [if_pos (by omega)]
      exact geo1 (start_succ _) (tgtC_even k) (by decide) (fun K hK => detC_even k hK) π hπ
  · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [if_pos (by omega)]
      exact geo1 (start_succ _) (tgtD_odd k) (by decide) (fun K hK => detD_odd k hK) π hπ
    · rw [if_neg (by omega)]
      exact geo1 (start_succ _) (tgtD_even k) (by decide) (fun K hK => detD_even k hK) π hπ

/-- **Conjecture 3 of Mehiri** (Theorem E of proof.md), restated against `Defs.Conjecture3`. -/
theorem conjecture3' : Conjecture3 := conjecture3

/-- **Proposition 3.1 of proof.md** for the parity puzzle: on any shortest path the largest disc
moves at most twice, and not at all if it starts and ends on the same peg. -/
theorem parity_geodesic_top {x y : List Peg} {p q : Peg}
    (π : Path allowed (p :: x) (q :: y)) (hopt : π.length = dist allowed (p :: x) (q :: y)) :
    π.topMoves.length ≤ 2 ∧ (p = q → π.topMoves = []) :=
  geodesic_top_moves atMostThree_allowed π hopt

/-! ### Consequences: Theorem H item 3 and the small cases -/

/-- Theorem H, item 3: Conjecture 2 for (a) at `m + 1` is equivalent to Conjecture 2 for (b)
at `m`. -/
theorem conj2a_iff_conj2b (m : ℕ) : A (m + 1) = a (m + 1) ↔ B m = b m := by
  rw [thmH m, show a (m + 1) = 2 * b m + 1 from rfl]
  omega

theorem beta_eq_b_small : ∀ n, n ≤ 9 → beta n = b n := by
  intro n hn
  interval_cases n <;> decide

/-- `B_n = b_n` for `n ≤ 9` (from `β_n ≤ B_n ≤ b_n` and `β_n = b_n` there). -/
theorem B_eq_small (n : ℕ) (hn : n ≤ 9) : B n = b n :=
  le_antisymm (B_le n) (beta_eq_b_small n hn ▸ beta_le_B n)

/-- `A_n = a_n` for `n ≤ 10` (Theorem H plus `B_eq_small`). -/
theorem A_eq_small (n : ℕ) (hn : n ≤ 10) : A n = a n := by
  rcases n with _ | m
  · exact Nat.le_zero.mp ((dist_le (Reach.refl (start 0))).trans (le_of_eq rfl))
  · exact (conj2a_iff_conj2b m).2 (B_eq_small m (by omega))

end Mehiri
