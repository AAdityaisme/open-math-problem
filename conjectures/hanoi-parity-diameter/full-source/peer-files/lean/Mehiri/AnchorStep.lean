/-
  Proposition 10.1 of proof.md, the induction: `AnchorP m` for every `m ≥ 1`.
-/
import Mehiri.Anchor

namespace Mehiri

theorem split1 (k : ℕ) {u v : List Peg} {K : ℕ} (h : Reach allowed u v K) (hv : Valid allowed u) :
    d3 (PC (k + 1) u) (PC (k + 1) v) + d3 (PO (k + 1) u) (PO (k + 1) v) ≤ K := by
  obtain ⟨k₁, k₂, he, h1, h2⟩ := reach_split ((k + 1) % 2) (Nat.mod_lt _ (by norm_num)) h hv
  omega

theorem PC_cons (k : ℕ) (q : Peg) {z' : List Peg} (hz : z'.length = k + 1) :
    PC (k + 2) (q :: z') = pf q :: PO (k + 1) z' := by
  show proj _ pf (q :: z') = _
  simp only [proj, hz, show (k + 1 + 1) % 2 = (k + 2) % 2 from rfl, if_true]
  congr 1
  exact proj_congr (fun L => by omega) pf z'

theorem PO_of_NP (k : ℕ) {w : List Peg} (hv : Valid allowed w) (hw : w.length = k + 1)
    (h1 : Peg.N1 ∉ w) (h2 : parPeg (k + 2) ∉ w) : PO (k + 1) w = rep ((k + 1) / 2) 2 := by
  have := proj_tower (cl := fun L => ¬ L % 2 = (k + 1) % 2) (c := 2) (X := .N1) (Y := parPeg (k + 2)) hv (fun _ _ => trivial)
    (fun _ hL => allowed_par_class hL) h1 h2 (by rw [pf_parPeg]; decide) (by decide)
    (by rw [pf_parPeg]; decide)
  rw [this, length_PO k hw]

theorem PO_of_PN2 (k : ℕ) {w : List Peg} (hv : Valid allowed w) (hw : w.length = k + 1)
    (h1 : parPeg (k + 2) ∉ w) (h2 : Peg.N2 ∉ w) : PO (k + 1) w = rep ((k + 1) / 2) 0 := by
  have := proj_tower (cl := fun L => ¬ L % 2 = (k + 1) % 2) (c := 0)
    (X := parPeg (k + 2)) (Y := .N2) hv (fun _ hL => allowed_par_class hL) (fun _ _ => trivial) h1 h2 (by rw [pf_parPeg]; decide)
    (by rw [pf_parPeg]; decide) (by decide)
  rw [this, length_PO k hw]

theorem two_notMem_PC (k : ℕ) {w : List Peg} (hv : Valid allowed w) (h : Peg.N2 ∉ w) :
    (2 : Fin 3) ∉ PC (k + 1) w :=
  notMem_proj (X := .N2) (fun _ _ => trivial) hv h

theorem PC_of_T (k : ℕ) {z : List Peg} (hv : Valid allowed z) (hz : z.length = k + 1)
    (h1 : Peg.N1 ∉ z) (h2 : parPeg (k + 3) ∉ z) : PC (k + 1) z = rep (k / 2 + 1) 2 := by
  have := proj_tower (cl := fun L => L % 2 = (k + 1) % 2) (c := 2)
    (X := .N1) (Y := parPeg (k + 3)) hv (fun _ _ => trivial) (fun _ hL => allowed_par_class' hL) h1 h2 (by rw [pf_parPeg]; decide) (by decide)
    (by rw [pf_parPeg]; decide)
  rw [this, length_PC k hz]

theorem psi_unfold2 (k : ℕ) (w : List (Fin 3)) : Psi (k + 2) w =
    min (min ((anc (k + 2)).U + d3 (tat 2 1 ((k + 1) / 2)) w)
             ((anc (k + 2)).W + d3 (tat 1 2 ((k + 1) / 2)) w))
      (min ((anc (k + 2)).Y + d3 (tat 0 2 ((k + 1) / 2)) w)
           ((anc (k + 2)).Z + d3 (tat 0 1 ((k + 1) / 2)) w)) := by
  have : (k + 2 + 1) / 2 - 1 = (k + 1) / 2 := by omega
  simp only [Psi, this]

theorem det_r {k : ℕ} {r q : Peg} {w : List Peg} (hw : w.length = k + 1)
    (hl : HeadLegal allowed .N1 r w) (hrq : r ≠ q) :
    r = .N2 ∨ r = parPeg (k + 2) := by
  have := hl.2.2.1; rw [hw] at this
  rcases allowed_cases this with h | h | h
  · exact absurd h.symm hl.1
  · exact Or.inl h
  · exact Or.inr h

theorem anchor_step (k : ℕ) (ih : AnchorP (k + 1)) : AnchorP (k + 2) := by
  obtain ⟨ihB, ihT⟩ := ih
  have hx : 1 ≤ 2 ^ (k / 2) := Nat.one_le_two_pow
  have hy : 1 ≤ 2 ^ ((k + 1) / 2) := Nat.one_le_two_pow
  have hν : 2 ^ (k / 2 + 1) = 2 * 2 ^ (k / 2) := by rw [pow_succ]; ring
  obtain ⟨eU, eW, eY, eZ, eβ⟩ := anc_step k _ _ rfl rfl
  have vs := valid_start (k + 1)
  have lμ : ∀ {w : List Peg}, w.length = k + 1 → (PO (k + 1) w).length = (k + 1) / 2 :=
    fun h => length_PO k h
  have lν : ∀ {w : List Peg}, w.length = k + 1 → (PC (k + 1) w).length = k / 2 + 1 :=
    fun h => length_PC k h
  have tμ : ∀ {a b : Fin 3}, a ≠ b →
      d3 (rep ((k + 1) / 2) a) (rep ((k + 1) / 2) b) = 2 ^ ((k + 1) / 2) - 1 :=
    fun h => d3_tower h
  have tν : d3 (rep (k / 2 + 1) 1) (rep (k / 2 + 1) 2) = 2 * 2 ^ (k / 2) - 1 := by
    rw [d3_tower (by decide), hν]
  refine ⟨?_, ?_⟩
  · -- B_{k+2} ≥ β_{k+2}
    intro K hK
    rw [start_succ, sep_succ] at hK
    obtain ⟨K', t, hKK, hn⟩ := reach_norm atMostThree_allowed hK
    show (anc (k + 2)).β ≤ K
    rw [eβ]
    rcases hn.cases_ne (parPeg_ne_N1 (k + 2)).symm with
      ⟨w, k₁, k₂, hl, h1, h2, rfl⟩ | ⟨r, w₁, w₂, k₁, k₂, k₃, hl1, hl2, h1, h2, h3, rfl⟩
    · have lw : w.length = k + 1 := h1.length_eq.trans (length_start _)
      have vw := h1.valid vs
      have hT : Tgate (k + 1) w := ⟨vw, hl.2.2.2.1, hl.2.2.2.2⟩
      have a1 := ihT _ lw hT _ h1
      have s2 := split1 k h2 vw
      rw [PO_of_NP k vw lw hl.2.2.2.1 hl.2.2.2.2, PO_sep, tμ (by decide), PC_sep] at s2
      have := psi_to1 k (lν lw) a1
      omega
    · have lw1 : w₁.length = k + 1 := h1.length_eq.trans (length_start _)
      have lw2 : w₂.length = k + 1 := h2.length_eq.trans lw1
      rcases det_r lw1 hl1 hl2.1 with rfl | rfl
      · have e1 := gate_sep (h1.valid vs) hl1.2.2.2.1 hl1.2.2.2.2
        rw [lw1] at e1; subst e1
        have b1 := ihB _ h1
        have vw2 := h2.valid (valid_sep _)
        have s2 := split1 k h2 (valid_sep _)
        have s3 := split1 k h3 vw2
        rw [PO_of_PN2 k vw2 lw2 hl2.2.2.2.2 hl2.2.2.2.1, PO_sep, tμ (by decide)] at s2 s3
        unfold beta at b1
        omega
      · exact absurd rfl hl2.1
  · -- the anchor bound on 𝒯_{k+2}
    intro z hz hT K hK
    obtain ⟨q, z', rfl⟩ : ∃ q z', z = q :: z' := by
      cases z with
      | nil => simp at hz
      | cons q z' => exact ⟨q, z', rfl⟩
    have lz : z'.length = k + 1 := by simpa using hz
    obtain ⟨hv, hN1, hP⟩ := hT
    simp only [List.mem_cons, not_or] at hN1 hP
    have vz' := hv.2
    have hPCz' := PC_of_T k vz' lz hN1.2 hP.2
    rw [PC_cons k q lz, psi_unfold2]
    rw [start_succ] at hK
    obtain ⟨K', t, hKK, hn⟩ := reach_norm atMostThree_allowed hK
    have hq : q = .N2 ∨ q = parPeg (k + 2) := by
      have := hv.1; rw [lz] at this
      rcases allowed_cases this with h | h | h
      · exact absurd h.symm hN1.1
      · exact Or.inl h
      · exact Or.inr h
    have lO' := lμ lz
    rcases hn.cases_ne hN1.1 with
      ⟨w, k₁, k₂, hl, h1, h2, rfl⟩ | ⟨r, w₁, w₂, k₁, k₂, k₃, hl1, hl2, h1, h2, h3, rfl⟩
    · have lw : w.length = k + 1 := h1.length_eq.trans (length_start _)
      have vw := h1.valid vs
      rcases hq with rfl | rfl
      · -- q = N2, direct: gate sep
        have e1 := gate_sep vw hl.2.2.2.1 hl.2.2.2.2
        rw [lw] at e1; subst e1
        have b1 := ihB _ h1
        have s2 := split1 k h2 (valid_sep _)
        rw [PC_sep, PO_sep, hPCz', tν] at s2
        have c1 : d3 (tat 1 2 ((k + 1) / 2)) (2 :: PO (k + 1) z') ≤ d3 (rep ((k + 1) / 2) 1) (PO (k + 1) z') :=
          d3_cons_le 2 (by simp [lO'])
        unfold beta at b1
        simp only [pf]
        omega
      · -- q = P, direct: gate 𝒯_{k+1}
        have hT1 : Tgate (k + 1) w := ⟨vw, hl.2.2.2.1, hl.2.2.2.2⟩
        have a1 := ihT _ lw hT1 _ h1
        have s2 := split1 k h2 vw
        rw [PO_of_NP k vw lw hl.2.2.2.1 hl.2.2.2.2, hPCz'] at s2
        have := psi_to2 k (lν lw) a1
        have c1 : d3 (tat 2 1 ((k + 1) / 2)) (1 :: PO (k + 1) z') ≤ d3 (rep ((k + 1) / 2) 2) (PO (k + 1) z') :=
          d3_cons_le 1 (by simp [lO'])
        rw [pf_parPeg]
        omega
    · have lw1 : w₁.length = k + 1 := h1.length_eq.trans (length_start _)
      have lw2 : w₂.length = k + 1 := h2.length_eq.trans lw1
      have vw1 := h1.valid vs
      have vw2 := h2.valid vw1
      rcases hq with rfl | rfl
      · rcases det_r lw1 hl1 hl2.1 with rfl | rfl
        · exact absurd rfl hl2.1
        -- q = N2 via the parity peg
        have hT1 : Tgate (k + 1) w₁ := ⟨vw1, hl1.2.2.2.1, hl1.2.2.2.2⟩
        have a1 := ihT _ lw1 hT1 _ h1
        have s2 := split1 k h2 vw1
        have s3 := split1 k h3 vw2
        rw [PO_of_NP k vw1 lw1 hl1.2.2.2.1 hl1.2.2.2.2,
          PO_of_PN2 k vw2 lw2 hl2.2.2.2.1 hl2.2.2.2.2, tμ (by decide)] at s2
        rw [PO_of_PN2 k vw2 lw2 hl2.2.2.2.1 hl2.2.2.2.2, hPCz'] at s3
        have := psi_to2_F4 k (lν lw1) (lν lw2) (two_notMem_PC k vw2 hl2.2.2.2.2) a1
        have c1 : d3 (tat 0 2 ((k + 1) / 2)) (2 :: PO (k + 1) z') ≤ d3 (rep ((k + 1) / 2) 0) (PO (k + 1) z') :=
          d3_cons_le 2 (by simp [lO'])
        simp only [pf]
        omega
      · rcases det_r lw1 hl1 hl2.1 with rfl | rfl
        · -- q = P via N2
          have e1 := gate_sep vw1 hl1.2.2.2.1 hl1.2.2.2.2
          rw [lw1] at e1
          rw [e1] at h1 h2
          have b1 := ihB _ h1
          have s2 := split1 k h2 (valid_sep _)
          have s3 := split1 k h3 vw2
          rw [PO_of_PN2 k vw2 lw2 hl2.2.2.2.2 hl2.2.2.2.1, PO_sep, tμ (by decide)] at s2
          rw [PO_of_PN2 k vw2 lw2 hl2.2.2.2.2 hl2.2.2.2.1, hPCz'] at s3
          rw [PC_sep] at s2
          have tri1 := tri (u := rep (k / 2 + 1) 1) (v := PC (k + 1) w₂) (w := rep (k / 2 + 1) 2)
            (by simp [lν lw2]) (by simp [lν lw2])
          rw [tν] at tri1
          have c1 : d3 (tat 0 1 ((k + 1) / 2)) (1 :: PO (k + 1) z') ≤ d3 (rep ((k + 1) / 2) 0) (PO (k + 1) z') :=
            d3_cons_le 1 (by simp [lO'])
          unfold beta at b1
          rw [pf_parPeg]
          omega
        · exact absurd rfl hl2.1

end Mehiri

namespace Mehiri

theorem anchor_one : AnchorP 1 := by
  refine ⟨fun K hK => ?_, fun z hz hT K hK => ?_⟩
  · have := hK.ne_zero (by decide)
    show (anc 1).β ≤ K
    simpa [anc] using this
  · obtain ⟨q, rfl⟩ : ∃ q, z = [q] := by
      match z, hz with
      | [q], _ => exact ⟨q, rfl⟩
    obtain ⟨hv, hN1, hP⟩ := hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hN1 hP
    have hK1 : 1 ≤ K := hK.ne_zero (fun h => hN1 (by
      have := congrArg List.head? h; simp [start, mk] at this; exact this))
    have hq := hv.1
    simp only [List.length_nil, zero_add] at hq
    have hP' : q ≠ .E := by
      intro h; apply hP; rw [h]; rfl
    have hpsi : Psi 1 (PC 1 [q]) ≤ 1 := by
      cases q with
      | N1 => exact absurd rfl hN1
      | E => exact absurd rfl hP'
      | O =>
          have : PC 1 [Peg.O] = tat 2 1 0 := rfl
          rw [this]; unfold Psi
          simp [d3_self, anc]
      | N2 =>
          have : PC 1 [Peg.N2] = tat 1 2 0 := rfl
          rw [this]; unfold Psi
          simp [d3_self, anc]
    omega

/-- **Proposition 10.1 of proof.md**, for every `m ≥ 1`. -/
theorem anchor : ∀ m, 1 ≤ m → AnchorP m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
      rcases k with _ | k
      · exact anchor_one
      · exact anchor_step k (ih (by omega))

/-- `B_m ≥ β_m` for all `m`. -/
theorem beta_le_B (m : ℕ) : beta m ≤ B m := by
  rcases m with _ | m
  · simp [beta, anc]
  · exact (anchor (m + 1) (by omega)).1 _ (reach_B _)

end Mehiri
