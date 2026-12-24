/-
  Conjecture 2 of Mehiri (arXiv:2510.22361) from the three lower bounds
  `b_n ≤ B_n` (all n), `c_n ≤ C_n` (n odd), `d_n ≤ D_n` (n even).

  The remaining cases are Theorem G of proof.md (Section 7):
  * (c), n = 2k + 2:  C_n ≥ B_{n-1} + 2^k = b_{n-1} + 2^k = c_n;
  * (d), n = 2k + 1:  D_n ≥ B_{n-1} + 2^k = b_{n-1} + 2^k = d_n;
  (a) is Theorem H (`thmH`), and the upper bounds are `A_le`, `B_le`, `C_le`, `D_le`.
-/
import Mehiri.ThmI

namespace Mehiri

/-- `c_{2k+2} = b_{2k+1} + 2^k` (equation (5) of the paper, n even). -/
theorem c_even_pow (k : ℕ) : c (2 * k + 1 + 1) = b (2 * k + 1) + 2 ^ k := by
  have h : (2 * k + 1) / 2 = k := by omega
  rw [show 2 * k + 1 + 1 = 2 * k + 2 from rfl, c, if_pos (by omega), h, ← h3_add_one, add_assoc]

/-- `d_{2k+1} = b_{2k} + 2^k` (equation (6) of the paper, n odd; also `d_1 = b_0 + 1`). -/
theorem d_odd_pow (k : ℕ) : d (2 * k + 1) = b (2 * k) + 2 ^ k := by
  rcases k with _ | k
  · decide
  · have h : (2 * k + 2) / 2 = k + 1 := by omega
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 from by ring, d, if_neg (by omega),
      show 2 * k + 1 + 1 = 2 * (k + 1) from by ring, show 2 * (k + 1) / 2 = k + 1 by omega,
      ← h3_add_one, add_assoc]

/-- Theorem G.1, lower bound: `B_{2k+1} + 2^k ≤ C_{2k+2}`. -/
theorem C_even_ge (k : ℕ) : B (2 * k + 1) + 2 ^ k ≤ C (2 * k + 1 + 1) := by
  have hK := reach_C (2 * k + 1 + 1)
  rw [start_succ, tgtC_even] at hK
  obtain ⟨K', t, hKK, hn⟩ := reach_norm atMostThree_allowed hK
  rcases hn.cases_ne (by decide) with ⟨z, k₁, k₂, hl, h1, h2, rfl⟩ |
    ⟨r, z₁, z₂, k₁, k₂, k₃, hl1, hl2, h1, h2, h3, rfl⟩
  · have lz : z.length = 2 * k + 1 := h1.length_eq.trans (length_start _)
    have e := gate_sep (h1.valid (valid_start _)) hl.2.2.2.1 hl.2.2.2.2
    rw [lz] at e; subst e
    have hb : B (2 * k + 1) ≤ k₁ := dist_le h1
    have s2 := splitm (2 * k + 1) h2 (valid_sep _)
    have eT : PO (2 * k + 1) (tgtC (2 * k + 1)) = rep ((2 * k + 1) / 2) 2 :=
      PO_mk (2 * k + 1) (f := fun L => if L % 2 = 1 then .O else .N2)
        (fun L hL => by rw [if_neg (by omega)]; rfl)
    rw [PO_sep', eT, tw _ (by decide), show (2 * k + 1) / 2 = k by omega] at s2
    have := Nat.one_le_two_pow (n := k)
    omega
  · have := detC_even k (Norm.det r hl1 hl2 (by decide) h1 h2 h3)
    omega

/-- Theorem G.2, lower bound: `B_{2k} + 2^k ≤ D_{2k+1}`. -/
theorem D_odd_ge (k : ℕ) : B (2 * k) + 2 ^ k ≤ D (2 * k + 1) := by
  have hK := reach_D (2 * k + 1)
  rw [start_succ, tgtD_odd] at hK
  obtain ⟨K', t, hKK, hn⟩ := reach_norm atMostThree_allowed hK
  rcases hn.cases_ne (by decide) with ⟨z, k₁, k₂, hl, h1, h2, rfl⟩ |
    ⟨r, z₁, z₂, k₁, k₂, k₃, hl1, hl2, h1, h2, h3, rfl⟩
  · have lz : z.length = 2 * k := h1.length_eq.trans (length_start _)
    have e := gate_sep (h1.valid (valid_start _)) hl.2.2.2.1 hl.2.2.2.2
    rw [lz] at e; subst e
    have hb : B (2 * k) ≤ k₁ := dist_le h1
    have s2 := splitm (2 * k) h2 (valid_sep _)
    have eT : PO (2 * k) (tgtD (2 * k)) = rep (2 * k / 2) 2 :=
      PO_mk (2 * k) (f := fun L => if L % 2 = 1 then .N2 else .E)
        (fun L hL => by rw [if_pos (by omega)]; rfl)
    rw [PO_sep', eT, tw _ (by decide), show 2 * k / 2 = k by omega] at s2
    have := Nat.one_le_two_pow (n := k)
    omega
  · have := detD_odd k (Norm.det r hl1 hl2 (by decide) h1 h2 h3)
    omega

/-- **Conjecture 2 of Mehiri from the three remaining lower bounds.** -/
theorem conj2_of_lower (hB : ∀ n, b n ≤ B n) (hC : ∀ n, n % 2 = 1 → c n ≤ C n)
    (hD : ∀ n, n % 2 = 0 → d n ≤ D n) : Conjecture2 := by
  have hBn : ∀ n, B n = b n := fun n => le_antisymm (B_le n) (hB n)
  intro n
  refine ⟨?_, hBn n, ?_, ?_⟩
  · rcases n with _ | m
    · exact Nat.le_zero.mp (A_le 0)
    · exact (conj2a_iff_conj2b m).2 (hBn m)
  · apply le_antisymm (C_le n)
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases k with _ | k
      · exact Nat.zero_le _
      · rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, c_even_pow]
        have := C_even_ge k
        rw [hBn] at this
        exact this
    · exact hC _ (by omega)
  · apply le_antisymm (D_le n)
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact hD _ (by omega)
    · rw [d_odd_pow]
      have := D_odd_ge k
      rw [hBn] at this
      exact this

end Mehiri
