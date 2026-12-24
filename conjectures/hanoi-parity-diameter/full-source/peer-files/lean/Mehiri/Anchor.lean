/-
  Proposition 10.1 of proof.md (the anchor bound): for every `m ≥ 1`, `B_m ≥ β_m` and
  `d(0^m, z) ≥ Ψ_m(z_φ)` for every `z ∈ 𝒯_m`.
-/
import Mehiri.Upper
import Mehiri.AnchorArith

namespace Mehiri

/-- `𝒯_m = G_m(c, 2)`: valid, no disc on `N1`, no disc on the parity peg of the class `c` of
`m + 1` (so the class-`c` discs are on `N2` and the others on `N2` or their parity peg). -/
def Tgate (m : ℕ) (z : List Peg) : Prop := Valid allowed z ∧ Peg.N1 ∉ z ∧ parPeg (m + 1) ∉ z

/-- Projection to the class of `m` (`φ`), and to the other class (`c`). -/
syntax "PC" term:max term:max : term
syntax "PO" term:max term:max : term
macro_rules
  | `(PC $m $z) => `(proj (fun L => L % 2 = $m % 2) pf $z)
macro_rules
  | `(PO $m $z) => `(proj (fun L => ¬ L % 2 = $m % 2) pf $z)

/-- `Ψ_m` of Proposition 10.1 (four anchors `T2@1, T1@2, T0@2, T0@1` with `⌈m/2⌉` discs). -/
noncomputable def Psi (m : ℕ) (w : List (Fin 3)) : ℕ :=
  min (min ((anc m).U + d3 (tat 2 1 ((m + 1) / 2 - 1)) w)
           ((anc m).W + d3 (tat 1 2 ((m + 1) / 2 - 1)) w))
      (min ((anc m).Y + d3 (tat 0 2 ((m + 1) / 2 - 1)) w)
           ((anc m).Z + d3 (tat 0 1 ((m + 1) / 2 - 1)) w))

/-- The statement of Proposition 10.1 at level `m`. -/
def AnchorP (m : ℕ) : Prop :=
  (∀ k, Reach allowed (start m) (sep m) k → beta m ≤ k) ∧
  (∀ z, z.length = m → Tgate m z → ∀ k, Reach allowed (start m) z k → Psi m (PC m z) ≤ k)

/-! ### Small facts -/

theorem allowed_cases {L : ℕ} {r : Peg} (h : allowed L r) :
    r = .N1 ∨ r = .N2 ∨ r = parPeg L := by
  unfold parPeg; cases r <;> simp_all [allowed]

theorem parPeg_succ_ne (L : ℕ) : parPeg (L + 1) ≠ parPeg L := by
  unfold parPeg; split_ifs <;> simp_all <;> omega

theorem parPeg_add_two (L : ℕ) : parPeg (L + 2) = parPeg L := by
  unfold parPeg; split_ifs <;> first | rfl | omega

theorem parPeg_ne_N1 (L : ℕ) : parPeg L ≠ .N1 := by unfold parPeg; split_ifs <;> simp
theorem parPeg_ne_N2 (L : ℕ) : parPeg L ≠ .N2 := by unfold parPeg; split_ifs <;> simp
theorem pf_parPeg (L : ℕ) : pf (parPeg L) = 1 := by unfold parPeg; split_ifs <;> rfl

theorem gate_sep : ∀ {w : List Peg}, Valid allowed w → Peg.N1 ∉ w → Peg.N2 ∉ w →
    w = sep w.length
  | [], _, _, _ => rfl
  | p :: t, hv, h1, h2 => by
      simp only [List.mem_cons, not_or] at h1 h2
      rcases allowed_cases hv.1 with h | h | h
      · exact absurd h.symm h1.1
      · exact absurd h.symm h2.1
      · rw [List.length_cons, sep_succ, ← h, ← gate_sep hv.2 h1.2 h2.2]

theorem allowed_par_class {L m : ℕ} (h : ¬ L % 2 = m % 2) : allowed L (parPeg (m + 1)) := by
  have : parPeg (m + 1) = parPeg L := by unfold parPeg; split_ifs <;> first | rfl | omega
  rw [this]; exact allowed_parPeg L

theorem allowed_par_class' {L m : ℕ} (h : L % 2 = m % 2) : allowed L (parPeg (m + 2)) := by
  rw [parPeg_add_two]
  have : parPeg m = parPeg L := by unfold parPeg; split_ifs <;> first | rfl | omega
  rw [this]; exact allowed_parPeg L

theorem length_PC (k : ℕ) {w : List Peg} (hw : w.length = k + 1) :
    (PC (k + 1) w).length = k / 2 + 1 := by
  rw [length_proj, hw, cnt_self]; omega

theorem length_PO (k : ℕ) {w : List Peg} (hw : w.length = k + 1) :
    (PO (k + 1) w).length = (k + 1) / 2 := by
  rw [length_proj, hw, cnt_other]

theorem PC_sep (k : ℕ) : PC (k + 1) (sep (k + 1)) = rep (k / 2 + 1) 1 := by
  unfold sep; rw [proj_mk (fun L _ => pf_parPeg L), cnt_self]; congr 1; omega

theorem PO_sep (k : ℕ) : PO (k + 1) (sep (k + 1)) = rep ((k + 1) / 2) 1 := by
  unfold sep; rw [proj_mk (fun L _ => pf_parPeg L), cnt_other]

/-- A three-peg projection avoiding two values is a tower. -/
theorem proj_tower {cl : ℕ → Prop} [DecidablePred cl] {z : List Peg} {X Y : Peg} {c : Fin 3}
    (hv : Valid allowed z) (hX : ∀ L, cl L → allowed L X) (hY : ∀ L, cl L → allowed L Y)
    (hXz : X ∉ z) (hYz : Y ∉ z) (hXY : pf X ≠ pf Y) (hcX : c ≠ pf X) (hcY : c ≠ pf Y) :
    proj cl pf z = rep (proj cl pf z).length c :=
  eq_rep_of_avoid hXY hcX hcY (notMem_proj hX hv hXz) (notMem_proj hY hv hYz)

/-! ### Three-peg bounds used in the anchor step (`g` smaller discs, `x = 2^g`) -/

theorem len_tat (j q : Fin 3) (g : ℕ) : (tat j q g).length = g + 1 := by simp

theorem lb21_2 (g : ℕ) : 2 * 2 ^ g - 1 ≤ d3 (tat 2 1 g) (rep (g + 1) 2) :=
  le_d3 (by simp) (fun _ h => tat_same_lb (by decide) h)
theorem lb12_2 (g : ℕ) : 2 ^ g - 1 ≤ d3 (tat 1 2 g) (rep (g + 1) 2) :=
  le_d3 (by simp) (fun _ h => by
    have := tat_tat_lb (j' := 2) (q' := 2) (by simpa [List.replicate_succ] using h); simpa using this)
theorem lb02_2 (g : ℕ) : 2 ^ g - 1 ≤ d3 (tat 0 2 g) (rep (g + 1) 2) :=
  le_d3 (by simp) (fun _ h => by
    have := tat_tat_lb (j' := 2) (q' := 2) (by simpa [List.replicate_succ] using h); simpa using this)
theorem lb01_2 (g : ℕ) : 2 ^ g ≤ d3 (tat 0 1 g) (rep (g + 1) 2) :=
  le_d3 (by simp) (fun _ h => to_tower_lb (by decide) h)
theorem lb21_1 (g : ℕ) : 2 ^ g - 1 ≤ d3 (tat 2 1 g) (rep (g + 1) 1) :=
  le_d3 (by simp) (fun _ h => by
    have := tat_tat_lb (j' := 1) (q' := 1) (by simpa [List.replicate_succ] using h); simpa using this)
theorem lb12_1 (g : ℕ) : 2 * 2 ^ g - 1 ≤ d3 (tat 1 2 g) (rep (g + 1) 1) :=
  le_d3 (by simp) (fun _ h => tat_same_lb (by decide) h)
theorem lb02_1 (g : ℕ) : 2 ^ g ≤ d3 (tat 0 2 g) (rep (g + 1) 1) :=
  le_d3 (by simp) (fun _ h => to_tower_lb (by decide) h)
theorem lb01_1 (g : ℕ) : 2 ^ g - 1 ≤ d3 (tat 0 1 g) (rep (g + 1) 1) :=
  le_d3 (by simp) (fun _ h => by
    have := tat_tat_lb (j' := 1) (q' := 1) (by simpa [List.replicate_succ] using h); simpa using this)

/-- (F4) -/
theorem lbF4 {g : ℕ} {w : List (Fin 3)} (hw : w.length = g + 1) (h2 : (2 : Fin 3) ∉ w) :
    2 ^ g ≤ d3 w (rep (g + 1) 2) := by
  obtain ⟨p, w', rfl⟩ : ∃ p w', w = p :: w' := by
    cases w with
    | nil => simp at hw
    | cons p w' => exact ⟨p, w', rfl⟩
  exact le_d3 (by simpa using hw) (fun _ h => to_tower_lb (fun e => h2 (by subst e; exact List.mem_cons_self ..)) h)

theorem tri {u v w : List (Fin 3)} (h₁ : u.length = v.length) (h₂ : v.length = w.length) :
    d3 u w ≤ d3 u v + d3 v w := d3_triangle h₁ h₂

theorem d3_self (u : List (Fin 3)) : d3 u u = 0 := Nat.le_zero.mp (d3_le (Reach.refl u))

/-! ### The anchor inequalities at the old level `k + 1` (`g = k/2`, `x = 2^g`) -/

theorem psi_unfold (k : ℕ) (w : List (Fin 3)) : Psi (k + 1) w =
    min (min ((anc (k + 1)).U + d3 (tat 2 1 (k / 2)) w) ((anc (k + 1)).W + d3 (tat 1 2 (k / 2)) w))
      (min ((anc (k + 1)).Y + d3 (tat 0 2 (k / 2)) w) ((anc (k + 1)).Z + d3 (tat 0 1 (k / 2)) w)) := by
  have : (k + 1 + 1) / 2 - 1 = k / 2 := by omega
  simp only [Psi, this]

theorem psi_to2 (k : ℕ) {w : List (Fin 3)} (hw : w.length = k / 2 + 1) {k₁ : ℕ}
    (h : Psi (k + 1) w ≤ k₁) :
    min (min ((anc (k + 1)).U + 2 * 2 ^ (k / 2) - 1) ((anc (k + 1)).W + 2 ^ (k / 2) - 1))
      (min ((anc (k + 1)).Y + 2 ^ (k / 2) - 1) ((anc (k + 1)).Z + 2 ^ (k / 2))) ≤
      k₁ + d3 w (rep (k / 2 + 1) 2) := by
  rw [psi_unfold] at h
  have l1 := lb21_2 (k / 2); have l2 := lb12_2 (k / 2)
  have l3 := lb02_2 (k / 2); have l4 := lb01_2 (k / 2)
  have t1 := tri (u := tat 2 1 (k / 2)) (v := w) (w := rep (k / 2 + 1) 2) (by simp [hw]) (by simp [hw])
  have t2 := tri (u := tat 1 2 (k / 2)) (v := w) (w := rep (k / 2 + 1) 2) (by simp [hw]) (by simp [hw])
  have t3 := tri (u := tat 0 2 (k / 2)) (v := w) (w := rep (k / 2 + 1) 2) (by simp [hw]) (by simp [hw])
  have t4 := tri (u := tat 0 1 (k / 2)) (v := w) (w := rep (k / 2 + 1) 2) (by simp [hw]) (by simp [hw])
  have : 1 ≤ 2 ^ (k / 2) := Nat.one_le_two_pow
  omega

theorem psi_to1 (k : ℕ) {w : List (Fin 3)} (hw : w.length = k / 2 + 1) {k₁ : ℕ}
    (h : Psi (k + 1) w ≤ k₁) :
    min (min ((anc (k + 1)).U + 2 ^ (k / 2) - 1) ((anc (k + 1)).W + 2 * 2 ^ (k / 2) - 1))
      (min ((anc (k + 1)).Y + 2 ^ (k / 2)) ((anc (k + 1)).Z + 2 ^ (k / 2) - 1)) ≤
      k₁ + d3 w (rep (k / 2 + 1) 1) := by
  rw [psi_unfold] at h
  have l1 := lb21_1 (k / 2); have l2 := lb12_1 (k / 2)
  have l3 := lb02_1 (k / 2); have l4 := lb01_1 (k / 2)
  have t1 := tri (u := tat 2 1 (k / 2)) (v := w) (w := rep (k / 2 + 1) 1) (by simp [hw]) (by simp [hw])
  have t2 := tri (u := tat 1 2 (k / 2)) (v := w) (w := rep (k / 2 + 1) 1) (by simp [hw]) (by simp [hw])
  have t3 := tri (u := tat 0 2 (k / 2)) (v := w) (w := rep (k / 2 + 1) 1) (by simp [hw]) (by simp [hw])
  have t4 := tri (u := tat 0 1 (k / 2)) (v := w) (w := rep (k / 2 + 1) 1) (by simp [hw]) (by simp [hw])
  have : 1 ≤ 2 ^ (k / 2) := Nat.one_le_two_pow
  omega

theorem psi_to2_F4 (k : ℕ) {w w₂ : List (Fin 3)} (hw : w.length = k / 2 + 1)
    (hw₂ : w₂.length = k / 2 + 1) (h2 : (2 : Fin 3) ∉ w₂) {k₁ : ℕ} (h : Psi (k + 1) w ≤ k₁) :
    min (min ((anc (k + 1)).U + 2 * 2 ^ (k / 2) - 1) ((anc (k + 1)).W + 2 ^ (k / 2)))
      (min ((anc (k + 1)).Y + 2 ^ (k / 2)) ((anc (k + 1)).Z + 2 ^ (k / 2))) ≤
      k₁ + d3 w w₂ + d3 w₂ (rep (k / 2 + 1) 2) := by
  rw [psi_unfold] at h
  have l1 := lb21_2 (k / 2); have l2 := lb12_2 (k / 2)
  have l3 := lb02_2 (k / 2); have l4 := lb01_2 (k / 2)
  have f4 := lbF4 hw₂ h2
  have s := tri (u := w) (v := w₂) (w := rep (k / 2 + 1) 2) (by simp [hw, hw₂]) (by simp [hw₂])
  have t1 := tri (u := tat 2 1 (k / 2)) (v := w) (w := rep (k / 2 + 1) 2) (by simp [hw]) (by simp [hw])
  have t2 := tri (u := tat 1 2 (k / 2)) (v := w) (w := rep (k / 2 + 1) 2) (by simp [hw]) (by simp [hw])
  have t3 := tri (u := tat 0 2 (k / 2)) (v := w) (w := rep (k / 2 + 1) 2) (by simp [hw]) (by simp [hw])
  have t4 := tri (u := tat 0 1 (k / 2)) (v := w) (w := rep (k / 2 + 1) 2) (by simp [hw]) (by simp [hw])
  have : 1 ≤ 2 ^ (k / 2) := Nat.one_le_two_pow
  omega

end Mehiri
