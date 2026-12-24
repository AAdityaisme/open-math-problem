/-
  Facts about the classical three-peg puzzle used in proof.md Section 10.1 (F1–F4) and
  Proposition 10.2.  `rep g j` is the tower of `g` discs on peg `j`; `tat j q g` is
  "`Tj@q`": the largest of `g + 1` discs on `q`, the `g` smaller ones on `j`.
-/
import Mehiri.Puzzle

namespace Mehiri

/-- Tower of `g` discs on peg `j`. -/
abbrev rep (g : ℕ) (j : Fin 3) : List (Fin 3) := List.replicate g j

/-- `Tj@q` with `g + 1` discs. -/
abbrev tat (j q : Fin 3) (g : ℕ) : List (Fin 3) := q :: List.replicate g j

theorem atMostThree_al3 : AtMostThree al3 := by
  intro _ a b c d _ _ _ _ h1 h2 h3 h4 h5 h6
  have : ∀ a b c d : Fin 3, a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by decide
  rcases this a b c d with h | h | h | h | h | h <;> contradiction

theorem fin3_third {a b e : Fin 3} (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) :
    ∀ c : Fin 3, c ≠ a → c ≠ b → e = c := by
  revert a b e; decide

/-- The gate of a three-peg move `a → b`: the smaller discs form the tower on the third peg. -/
theorem gate3 {a b c : Fin 3} {z : List (Fin 3)} (h : HeadLegal al3 a b z) (hca : c ≠ a)
    (hcb : c ≠ b) : z = rep z.length c := by
  apply List.eq_replicate_iff.mpr ⟨rfl, ?_⟩
  intro e he
  exact fin3_third h.1 (fun h' => h.2.2.2.1 (h' ▸ he)) (fun h' => h.2.2.2.2 (h' ▸ he)) c hca hcb

theorem headLegal_rep {a b c : Fin 3} (g : ℕ) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    HeadLegal al3 a b (rep g c) :=
  ⟨hab, trivial, trivial, fun h => hca (List.eq_of_mem_replicate h).symm,
    fun h => hcb (List.eq_of_mem_replicate h).symm⟩

theorem exists_third (a b : Fin 3) : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  revert a b; decide

/-! ### Connectivity, so that `d3` is a metric -/

theorem reach3_rep : ∀ (u : List (Fin 3)) (r : Fin 3), ∃ k, Reach al3 u (rep u.length r) k
  | [], r => ⟨0, Reach.refl _⟩
  | p :: t, r => by
      by_cases hpr : p = r
      · subst hpr
        obtain ⟨k, hk⟩ := reach3_rep t p
        exact ⟨k, by simpa [List.replicate_succ] using hk.lift p⟩
      · obtain ⟨s, hsp, hsr⟩ := exists_third p r
        obtain ⟨k₁, h₁⟩ := reach3_rep t s
        obtain ⟨k₂, h₂⟩ := reach3_rep t r
        refine ⟨k₁ + (k₁ + k₂ + 1), ?_⟩
        have hm : Reach al3 (p :: rep t.length s) (r :: rep t.length s) 1 :=
          Reach.single (Step.head (headLegal_rep _ hpr hsp hsr))
        have := (h₁.lift p).trans (hm.trans ((h₁.symm.trans h₂).lift r))
        show Reach al3 (p :: t) (List.replicate (t.length + 1) r) _
        rw [List.replicate_succ]
        convert this using 1; omega

theorem reach3_conn {u v : List (Fin 3)} (h : u.length = v.length) : ∃ k, Reach al3 u v k := by
  obtain ⟨k₁, h₁⟩ := reach3_rep u 0
  obtain ⟨k₂, h₂⟩ := reach3_rep v 0
  rw [h] at h₁
  exact ⟨_, h₁.trans h₂.symm⟩

theorem d3_le {u v : List (Fin 3)} {k : ℕ} (h : Reach al3 u v k) : d3 u v ≤ k := dist_le h

theorem d3_triangle {u v w : List (Fin 3)} (h₁ : u.length = v.length) (h₂ : v.length = w.length) :
    d3 u w ≤ d3 u v + d3 v w := by
  obtain ⟨_, a⟩ := reach3_conn h₁
  obtain ⟨_, b⟩ := reach3_conn h₂
  exact dist_triangle a b

theorem d3_symm (u v : List (Fin 3)) : d3 u v = d3 v u := dist_symm

theorem d3_reach {u v : List (Fin 3)} (h : u.length = v.length) : Reach al3 u v (d3 u v) := by
  obtain ⟨_, a⟩ := reach3_conn h
  exact reach_dist a

/-- A lower bound for all paths is a lower bound for `d3`. -/
theorem le_d3 {u v : List (Fin 3)} {L : ℕ} (h : u.length = v.length)
    (hL : ∀ k, Reach al3 u v k → L ≤ k) : L ≤ d3 u v := hL _ (d3_reach h)

/-- (F1, easy direction) lifting: a larger disc fixed at the same peg. -/
theorem d3_cons_le (q : Fin 3) {u v : List (Fin 3)} (h : u.length = v.length) :
    d3 (q :: u) (q :: v) ≤ d3 u v := d3_le ((d3_reach h).lift q)

/-- Deletion of the largest disc: `d3 (p::u) (q::v) ≥ [p ≠ q] + d3 u v`. -/
theorem reach3_cons_lb {p q : Fin 3} {u v : List (Fin 3)} {k : ℕ}
    (h : Reach al3 (p :: u) (q :: v) k) : (if p = q then 0 else 1) + d3 u v ≤ k := by
  obtain ⟨j, hj, hk⟩ := reach_cons_delete h
  have := d3_le hj
  omega

/-! ### Towers -/

theorem tower_lb : ∀ (g : ℕ) {a b : Fin 3}, a ≠ b → ∀ k, Reach al3 (rep g a) (rep g b) k →
    2 ^ g - 1 ≤ k
  | 0, _, _, _, _, _ => by simp
  | g + 1, a, b, hab, k, h => by
      simp only [List.replicate_succ] at h
      obtain ⟨k', t, hk, hn⟩ := reach_norm atMostThree_al3 h
      cases hn with
      | stay _ => exact absurd rfl hab
      | dir hl h1 h2 =>
          obtain ⟨c, hca, hcb⟩ := exists_third a b
          have hz := gate3 hl hca hcb
          have hlen := h1.length_eq
          simp only [List.length_replicate] at hlen
          rw [hz, hlen] at h1 h2
          have := tower_lb g (Ne.symm hca) _ h1
          have := tower_lb g hcb _ h2
          rw [pow_succ]; omega
      | det r hl1 hl2 _ h1 h2 h3 =>
          have hz1 := gate3 hl1 hab.symm hl2.1.symm
          have hlen := h1.length_eq
          simp only [List.length_replicate] at hlen
          rw [hz1, hlen] at h1 h2
          have := tower_lb g hab _ h1
          have := tower_lb g hab.symm _ (show Reach al3 (rep g b) (rep g a) _ by
            have hz2 := gate3 hl2 hl1.1 hab
            have hlen2 := h2.length_eq
            simp only [List.length_replicate] at hlen2
            rw [hz2, hlen2] at h2
            exact h2)
          rw [pow_succ]; omega

theorem tower_reach : ∀ (g : ℕ) {a b : Fin 3}, a ≠ b → Reach al3 (rep g a) (rep g b) (2 ^ g - 1)
  | 0, _, _, _ => by simpa using Reach.refl _
  | g + 1, a, b, hab => by
      obtain ⟨c, hca, hcb⟩ := exists_third a b
      have h1 := (tower_reach g (Ne.symm hca)).lift a
      have hm : Reach al3 (a :: rep g c) (b :: rep g c) 1 :=
        Reach.single (Step.head (headLegal_rep _ hab hca hcb))
      have h2 := (tower_reach g hcb).lift b
      have := h1.trans (hm.trans h2)
      have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
      have e : 2 ^ (g + 1) - 1 = 2 ^ g - 1 + (1 + (2 ^ g - 1)) := by rw [pow_succ]; omega
      simp only [List.replicate_succ]
      rw [e]; assumption

theorem d3_tower {g : ℕ} {a b : Fin 3} (hab : a ≠ b) : d3 (rep g a) (rep g b) = 2 ^ g - 1 :=
  le_antisymm (d3_le (tower_reach g hab)) (tower_lb g hab _ (d3_reach (by simp)))

/-- (F4 and its variants) if the largest disc is not on `r`, at least `2^g` moves are needed to
reach the tower on `r` (`g + 1` discs). -/
theorem to_tower_lb {g : ℕ} {p r : Fin 3} (hpr : p ≠ r) {w : List (Fin 3)} {k : ℕ}
    (h : Reach al3 (p :: w) (rep (g + 1) r) k) : 2 ^ g ≤ k := by
  simp only [List.replicate_succ] at h
  have hlen := h.length_eq
  simp only [List.length_cons, List.length_replicate] at hlen
  obtain ⟨k', t, hk, hn⟩ := reach_norm atMostThree_al3 h
  cases hn with
  | stay _ => exact absurd rfl hpr
  | dir hl h1 h2 =>
      obtain ⟨c, hcp, hcr⟩ := exists_third p r
      have hz := gate3 hl hcp hcr
      have hl2 := h2.length_eq
      simp only [List.length_replicate] at hl2
      rw [hz, ← hl2] at h2
      have := tower_lb g hcr _ h2
      have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
      omega
  | det s hl1 hl2 _ h1 h2 h3 =>
      have hz := gate3 hl2 hl1.1 hpr
      have hl3 := h3.length_eq
      simp only [List.length_replicate] at hl3
      rw [hz, ← hl3] at h3
      have := tower_lb g hpr _ h3
      have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
      omega

/-- `Tj@q → T_r` with `j = r ≠ q`: at least `2·2^g − 1` moves (F2-type bound). -/
theorem tat_same_lb {g : ℕ} {q r : Fin 3} (hqr : q ≠ r) {k : ℕ}
    (h : Reach al3 (tat r q g) (rep (g + 1) r) k) : 2 * 2 ^ g - 1 ≤ k := by
  simp only [List.replicate_succ] at h
  obtain ⟨k', t, hk, hn⟩ := reach_norm atMostThree_al3 h
  cases hn with
  | stay _ => exact absurd rfl hqr
  | dir hl h1 h2 =>
      obtain ⟨c, hcq, hcr⟩ := exists_third q r
      have hz := gate3 hl hcq hcr
      have hlen := h1.length_eq
      simp only [List.length_replicate] at hlen
      rw [hz, hlen] at h1 h2
      have := tower_lb g (Ne.symm hcr) _ h1
      have := tower_lb g hcr _ h2
      omega
  | det s hl1 hl2 _ h1 h2 h3 =>
      have hz := gate3 hl2 hl1.1 hqr
      have hl3 := h3.length_eq
      simp only [List.length_replicate] at hl3
      have hlen1 := h1.length_eq
      have hlen2 := h2.length_eq
      simp only [List.length_replicate] at hlen1
      rw [hz, ← hl3] at h3 h2
      have := tower_lb g hqr _ h3
      -- the smaller discs go from the tower on `r` to the tower on `q` in `h1 ++ h2`
      have h12 := h1.trans h2
      have := tower_lb g (Ne.symm hqr) _ h12
      omega

/-- Lower bounds between two `T·@·` configurations (deletion). -/
theorem tat_tat_lb {g : ℕ} {j q j' q' : Fin 3} {k : ℕ} (h : Reach al3 (tat j q g) (tat j' q' g) k) :
    (if q = q' then 0 else 1) + (if j = j' then 0 else 2 ^ g - 1) ≤ k := by
  have h1 := reach3_cons_lb h
  have h2 : (if j = j' then 0 else 2 ^ g - 1) ≤ d3 (List.replicate g j) (List.replicate g j') := by
    split_ifs with hj
    · exact Nat.zero_le _
    · rw [d3_tower hj]
  omega

/-! ### The mirror `0 ↔ 2` -/

/-- Exchange pegs 0 and 2. -/
def sw3 (e : Fin 3) : Fin 3 := 2 - e

theorem sw3_sw3 (e : Fin 3) : sw3 (sw3 e) = e := by revert e; decide

theorem sw3_inj : Function.Injective sw3 := fun a b h => by
  rw [← sw3_sw3 a, h, sw3_sw3]

theorem reach3_sw {u v : List (Fin 3)} {k : ℕ} (h : Reach al3 u v k) :
    Reach al3 (u.map sw3) (v.map sw3) k :=
  h.map sw3 sw3_inj (fun _ _ _ => trivial)

theorem d3_sw (u v : List (Fin 3)) (h : u.length = v.length) :
    d3 (u.map sw3) (v.map sw3) = d3 u v := by
  apply le_antisymm
  · exact d3_le (reach3_sw (d3_reach h))
  · have := d3_le (reach3_sw (d3_reach (u := u.map sw3) (v := v.map sw3) (by simpa using h)))
    simpa [List.map_map, Function.comp_def, sw3_sw3] using this

end Mehiri
