/-
  Basic facts about the parity-constrained puzzle: at most three pegs per disc, class
  projection to the three-peg puzzle, projections of the special states, the mirror N1 ↔ N2.
-/
import Mehiri.Defs
import Mehiri.ThreePeg

namespace Mehiri

theorem atMostThree_allowed : AtMostThree allowed := by
  intro L a b c d ha hb hc hd h1 h2 h3 h4 h5 h6
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [allowed]

/-- Reading a peg as a three-peg position: `N1 ↦ 0`, parity peg `↦ 1`, `N2 ↦ 2`. -/
def pf : Peg → Fin 3
  | .N1 => 0
  | .E => 1
  | .O => 1
  | .N2 => 2

theorem pf_inj_of_allowed {L : ℕ} {r X : Peg} (hr : allowed L r) (hX : allowed L X)
    (h : pf r = pf X) : r = X := by
  cases r <;> cases X <;> simp_all [pf, allowed]

theorem classInj (s : ℕ) : ClassInj (fun L => L % 2 = s) pf allowed := by
  intro L L' x y h1 h2 hx hy he
  cases x <;> cases y <;> simp_all [pf, allowed]

theorem classInj' (s : ℕ) (hs : s < 2) : ClassInj (fun L => ¬ L % 2 = s) pf allowed := by
  intro L L' x y h1 h2 hx hy he
  cases x <;> cases y <;> simp_all [pf, allowed] <;> omega

theorem allowed_parPeg (L : ℕ) : allowed L (parPeg L) := by
  unfold parPeg; split_ifs with h
  · exact h
  · show L % 2 = 0; omega

theorem length_mk (f : ℕ → Peg) : ∀ n, (mk f n).length = n
  | 0 => rfl
  | n + 1 => by simp [mk, length_mk f n]

theorem valid_mk {f : ℕ → Peg} (hf : ∀ L, allowed L (f L)) : ∀ n, Valid allowed (mk f n)
  | 0 => trivial
  | n + 1 => ⟨by rw [length_mk]; exact hf _, valid_mk hf n⟩

theorem valid_start (n : ℕ) : Valid allowed (start n) := valid_mk (fun _ => by simp [allowed]) n
theorem valid_tgtA (n : ℕ) : Valid allowed (tgtA n) := valid_mk (fun _ => by simp [allowed]) n
theorem valid_sep (n : ℕ) : Valid allowed (sep n) := valid_mk allowed_parPeg n
theorem valid_tgtC (n : ℕ) : Valid allowed (tgtC n) := valid_mk (fun L => by
  split_ifs with h
  · exact h
  · trivial) n
theorem valid_tgtD (n : ℕ) : Valid allowed (tgtD n) := valid_mk (fun L => by
  split_ifs with h
  · trivial
  · show L % 2 = 0; omega) n

theorem Valid.tail {p : Peg} {t : List Peg} (h : Valid allowed (p :: t)) : Valid allowed t := h.2

/-! ### Counting discs of a class -/

def cnt (cl : ℕ → Prop) [DecidablePred cl] : ℕ → ℕ
  | 0 => 0
  | n + 1 => cnt cl n + if cl (n + 1) then 1 else 0

theorem cnt_mod (r : ℕ) (hr : r < 2) : ∀ n, cnt (fun L => L % 2 = r) n = (n + r) / 2
  | 0 => by simp [cnt]; omega
  | n + 1 => by
      simp only [cnt, cnt_mod r hr n]
      split_ifs <;> omega

theorem cnt_mod' (r : ℕ) (hr : r < 2) : ∀ n, cnt (fun L => ¬ L % 2 = r) n = n - (n + r) / 2
  | 0 => by simp [cnt]
  | n + 1 => by
      simp only [cnt, cnt_mod' r hr n]
      split_ifs <;> omega

theorem cnt_self (m : ℕ) : cnt (fun L => L % 2 = m % 2) m = (m + 1) / 2 := by
  rw [cnt_mod _ (Nat.mod_lt _ (by norm_num))]; omega

theorem cnt_other (m : ℕ) : cnt (fun L => ¬ L % 2 = m % 2) m = m / 2 := by
  rw [cnt_mod' _ (Nat.mod_lt _ (by norm_num))]; omega

theorem length_proj (cl : ℕ → Prop) [DecidablePred cl] (φ : Peg → Fin 3) :
    ∀ z : List Peg, (proj cl φ z).length = cnt cl z.length
  | [] => rfl
  | p :: t => by
      simp only [proj, List.length_cons, cnt]
      split_ifs <;> simp [length_proj cl φ t]

theorem proj_congr {cl cl' : ℕ → Prop} [DecidablePred cl] [DecidablePred cl']
    (h : ∀ L, cl L ↔ cl' L) (φ : Peg → Fin 3) : ∀ z : List Peg, proj cl φ z = proj cl' φ z
  | [] => rfl
  | p :: t => by
      simp only [proj, h, proj_congr h φ t]

theorem proj_mk {cl : ℕ → Prop} [DecidablePred cl] {f : ℕ → Peg} {j : Fin 3}
    (h : ∀ L, cl L → pf (f L) = j) : ∀ n, proj cl pf (mk f n) = rep (cnt cl n) j
  | 0 => rfl
  | n + 1 => by
      simp only [mk, proj, length_mk, cnt]
      split_ifs with hc
      · rw [h _ hc, proj_mk h n]; simp [List.replicate_succ]
      · rw [proj_mk h n]; simp

/-! ### Avoidance: a peg missing from the state is missing from the projection -/

theorem notMem_proj {cl : ℕ → Prop} [DecidablePred cl] {X : Peg} (hX : ∀ L, cl L → allowed L X)
    {z : List Peg} (hv : Valid allowed z) (hz : X ∉ z) : pf X ∉ proj cl pf z := by
  intro hm
  obtain ⟨L, r, h1, h2, h3, h4⟩ := mem_proj hv hm
  exact hz (pf_inj_of_allowed h2 (hX L h1) h4 ▸ h3)

theorem eq_rep_of_avoid {u : List (Fin 3)} {a b c : Fin 3} (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) (ha : a ∉ u) (hb : b ∉ u) : u = rep u.length c := by
  apply List.eq_replicate_iff.mpr ⟨rfl, ?_⟩
  intro e he
  exact fin3_third hab (fun h => ha (h ▸ he)) (fun h => hb (h ▸ he)) c hca hcb

/-! ### The mirror `N1 ↔ N2` (Lemma 2.5) -/

def swP : Peg → Peg
  | .N1 => .N2
  | .N2 => .N1
  | p => p

theorem swP_swP (p : Peg) : swP (swP p) = p := by cases p <;> rfl

theorem swP_inj : Function.Injective swP := fun a b h => by rw [← swP_swP a, h, swP_swP]

theorem allowed_swP {L : ℕ} {p : Peg} (h : allowed L p) : allowed L (swP p) := by
  cases p <;> simp_all [swP, allowed]

theorem reach_swP {x y : List Peg} {k : ℕ} (h : Reach allowed x y k) :
    Reach allowed (x.map swP) (y.map swP) k :=
  h.map (al' := allowed) swP swP_inj (fun _ _ => allowed_swP)

theorem map_swP_mk (f : ℕ → Peg) : ∀ n, (mk f n).map swP = mk (fun L => swP (f L)) n
  | 0 => rfl
  | n + 1 => by simp [mk, map_swP_mk f n]

theorem swP_start (n : ℕ) : (start n).map swP = tgtA n := by
  simp [start, tgtA, map_swP_mk, swP]

theorem swP_tgtA (n : ℕ) : (tgtA n).map swP = start n := by
  simp [start, tgtA, map_swP_mk, swP]

theorem swP_sep (n : ℕ) : (sep n).map swP = sep n := by
  unfold sep; rw [map_swP_mk]; congr 1; funext L; unfold parPeg; split_ifs <;> rfl

theorem pf_swP (p : Peg) : pf (swP p) = sw3 (pf p) := by cases p <;> decide

theorem proj_swP (cl : ℕ → Prop) [DecidablePred cl] :
    ∀ z : List Peg, proj cl pf (z.map swP) = (proj cl pf z).map sw3
  | [] => rfl
  | p :: t => by
      simp only [List.map_cons, proj, List.length_map]
      split_ifs <;> simp [proj_swP cl t, pf_swP]

theorem valid_swP {z : List Peg} : Valid allowed z → Valid allowed (z.map swP) := by
  induction z with
  | nil => exact id
  | cons p t ih => exact fun h => ⟨by simpa using allowed_swP h.1, ih h.2⟩

theorem mem_swP {X : Peg} {z : List Peg} : X ∈ z.map swP ↔ swP X ∈ z := by
  constructor
  · intro h; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h; rwa [swP_swP]
  · intro h; exact List.mem_map.mpr ⟨_, h, swP_swP X⟩

/-! ### Class projections of a path, specialised -/

/-- (2.1) of proof.md for the parity classes. -/
theorem reach_split (s : ℕ) (hs : s < 2) {x y : List Peg} {k : ℕ} (h : Reach allowed x y k)
    (hv : Valid allowed x) :
    ∃ k₁ k₂, k₁ + k₂ = k ∧
      d3 (proj (fun L => L % 2 = s) pf x) (proj (fun L => L % 2 = s) pf y) ≤ k₁ ∧
      d3 (proj (fun L => ¬ L % 2 = s) pf x) (proj (fun L => ¬ L % 2 = s) pf y) ≤ k₂ := by
  obtain ⟨k₁, k₂, he, h1, h2⟩ := h.proj2 (classInj s) (classInj' s hs) hv
  exact ⟨k₁, k₂, he, d3_le h1, d3_le h2⟩

end Mehiri
