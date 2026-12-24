/-
  Gates (Corollary 2.2 of proof.md): the configuration of the smaller discs at a move of the disc
  `lo + w + 1` matches a node of `gate lo w (pf P) (pf Q)`; the third peg of a two-move detour.
-/
import Mehiri2.E3a

namespace Mehiri

/-! ## Peg facts -/

theorem pf_ne_of_ne {L : ℕ} {P Q : Peg} (hP : allowed L P) (hQ : allowed L Q) (h : P ≠ Q) :
    pf P ≠ pf Q := fun e => h (pf_inj_of_allowed hP hQ e)

/-- the third peg of a detour `P → R → Q` of one disc -/
theorem pf_third {L : ℕ} {P Q R : Peg} (hP : allowed L P) (hQ : allowed L Q) (hR : allowed L R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) : pf R = third (pf P) (pf Q) := by
  cases P <;> cases Q <;> cases R <;> simp_all [allowed, pf, third] <;> decide

theorem gate_peg_sep {L : ℕ} {P Q r : Peg} (hr : allowed L r) (hrP : r ≠ P) (hrQ : r ≠ Q)
    (h02 : (pf P = 0 ∧ pf Q = 2) ∨ (pf P = 2 ∧ pf Q = 0)) : pf r = 1 := by
  cases P <;> cases Q <;> cases r <;> simp_all [allowed, pf]

/-- the digit of a smaller disc at a move `P ↔ Q` with one end on the parity peg -/
theorem gate_peg {M L : ℕ} {P Q r : Peg} (hP : allowed M P) (hQ : allowed M Q) (hr : allowed L r)
    (hrP : r ≠ P) (hrQ : r ≠ Q) (hPQ : P ≠ Q)
    (h02 : ¬((pf P = 0 ∧ pf Q = 2) ∨ (pf P = 2 ∧ pf Q = 0))) :
    if L % 2 = M % 2 then pf r = sw3 (if pf Q = 1 then pf P else pf Q)
    else pf r ≠ sw3 (sw3 (if pf Q = 1 then pf P else pf Q)) := by
  split_ifs with h1 h2 h2 <;>
    cases P <;> cases Q <;> cases r <;> simp_all [allowed, pf, sw3]

/-! ## Pointwise conditions on the discs of a state -/

/-- `g L r` for every disc `L` (on peg `r`) of the state -/
def PW (g : ℕ → Peg → Prop) : List Peg → Prop
  | [] => True
  | r :: s => g (s.length + 1) r ∧ PW g s

theorem PW_of {g : ℕ → Peg → Prop} {P Q : Peg}
    (hg : ∀ L r, allowed L r → r ≠ P → r ≠ Q → g L r) :
    ∀ t : List Peg, Valid allowed t → P ∉ t → Q ∉ t → PW g t
  | [], _, _, _ => trivial
  | r :: s, hv, hP, hQ => by
    simp only [List.mem_cons, not_or] at hP hQ
    exact ⟨hg _ _ hv.1 (fun e => hP.1 e.symm) (fun e => hQ.1 e.symm), PW_of hg s hv.2 hP.2 hQ.2⟩

theorem PW_append_right {g : ℕ → Peg → Prop} : ∀ (a b : List Peg), PW g (a ++ b) → PW g b
  | [], _, h => h
  | _ :: a, b, h => PW_append_right a b h.2

theorem PW_mem {g : ℕ → Peg → Prop} : ∀ {t : List Peg} {r : Peg}, PW g t → r ∈ t → ∃ L, g L r
  | [], _, _, h => by simp at h
  | p :: s, r, h, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_, h.1⟩
    · exact PW_mem h.2 hm

theorem PW_proj {g : ℕ → Peg → Prop} {cl : ℕ → Prop} [DecidablePred cl] :
    ∀ {t : List Peg} {x : Fin 3}, PW g t → x ∈ proj cl pf t → ∃ L r, cl L ∧ g L r ∧ pf r = x
  | [], _, _, h => by simp [proj] at h
  | p :: s, x, h, hm => by
    unfold proj at hm
    split_ifs at hm with hc
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨_, p, hc, h.1, rfl⟩
      · exact PW_proj h.2 hm
    · exact PW_proj h.2 hm

theorem fin3_cases {j x : Fin 3} (hj : j ≠ 1) (hx : x ≠ sw3 j) : x = j ∨ x = 1 := by
  revert j x; decide

/-- the gate predicate: class `c` on digit `j`, the other class avoiding `sw3 j` -/
def gG (c : ℕ) (j : Fin 3) (L : ℕ) (r : Peg) : Prop :=
  if L % 2 = c then pf r = j else pf r ≠ sw3 j

theorem digs_succ (lo X : ℕ) (j : Fin 3) (w : ℕ) :
    digs lo X j (w + 1) = if (lo + w + 1) % 2 = X then (digs lo X j w).map (j :: ·)
      else (digs lo X j w).flatMap (fun d => [j :: d, 1 :: d]) := rfl

theorem mem_digs {lo X : ℕ} {j : Fin 3} (hj : j ≠ 1) : ∀ (a b : List Peg), b.length = lo →
    PW (gG X j) (a ++ b) → a.map pf ∈ digs lo X j a.length
  | [], _, _, _ => by simp [digs]
  | r :: a, b, hb, h => by
    have ih := mem_digs hj a b hb h.2
    have hr : gG X j (lo + a.length + 1) r := by
      have := h.1
      rwa [show (a.append b).length + 1 = lo + a.length + 1 by simp [hb]; omega] at this
    simp only [gG] at hr
    rw [List.length_cons, digs_succ, List.map_cons]
    split_ifs at hr ⊢ with hc
    · rw [hr]; exact List.mem_map.mpr ⟨_, ih, rfl⟩
    · refine List.mem_flatMap.mpr ⟨_, ih, ?_⟩
      have : pf r = j ∨ pf r = 1 := fin3_cases hj hr
      rcases this with e | e <;> simp [e]

/-! ## The gate lemma -/

theorem sw3_ne_one {x : Fin 3} (h : x ≠ 1) : sw3 x ≠ 1 := by revert x; decide

theorem prX_length {X lo : ℕ} {z : List Peg} (h : z.length = lo) : (prX X z).length = ndc X lo := by
  simp [prX, ndc, length_proj, h]

theorem gate_kind {lo w : ℕ} {p q : Fin 3} {U : Node} (hU : U ∈ gate lo w p q) : KindOK U := by
  intro X' j hk
  unfold gate at hU
  split_ifs at hU
  · simp [sepNode] at hU; subst hU; simp at hk
  all_goals
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hU
    simp only [Kind.g.injEq] at hk
    rw [← hk.1]; exact Nat.mod_lt _ (by norm_num)

/-- **Gate lemma** (Corollary 2.2 of proof.md): the smaller discs at a move `P → Q` of the disc
`lo + w + 1` match a node of `gate lo w (pf P) (pf Q)` (of level `lo + w`). -/
theorem gate_mem {lo w : ℕ} {P Q : Peg} {t : List Peg} (hl : HeadLegal allowed P Q t)
    (hv : Valid allowed t) (ht : t.length = lo + w) :
    ∃ U ∈ gate lo w (pf P) (pf Q), Match lo U t ∧ U.dig.length = w := by
  obtain ⟨hPQ, hP, hQ, hPt, hQt⟩ := hl
  have htd : t.take w ++ t.drop w = t := List.take_append_drop w t
  have hlt : (t.take w).length = w := by simp; omega
  have hld : (t.drop w).length = lo := by simp; omega
  by_cases h02 : (pf P = 0 ∧ pf Q = 2) ∨ (pf P = 2 ∧ pf Q = 0)
  · rw [gate, if_pos h02]
    refine ⟨sepNode w, List.mem_singleton_self _, ?_, by simp [sepNode]⟩
    have hpw : PW (fun _ r => pf r = 1) t :=
      PW_of (fun L r hr hrP hrQ => gate_peg_sep hr hrP hrQ h02) t hv hPt hQt
    have hall : ∀ r ∈ t, pf r = 1 := fun r hr => (PW_mem hpw hr).choose_spec
    have hd : PW (fun _ r => pf r = 1) (t.drop w) := PW_append_right _ _ (htd.symm ▸ hpw)
    have hrep : ∀ (X : ℕ), prX X (t.drop w) = rep (prX X (t.drop w)).length 1 := by
      intro X
      apply List.eq_replicate_iff.mpr ⟨rfl, ?_⟩
      intro x hx
      obtain ⟨L, r, -, h1, h2⟩ := PW_proj hd hx
      rw [← h2, h1]
    refine ⟨by simp [sepNode, ht], ?_, ?_⟩
    · simp only [sepNode, List.length_replicate]
      apply List.eq_replicate_iff.mpr ⟨by rw [List.length_map, hlt], ?_⟩
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact hall r (List.mem_of_mem_take hr)
    · simp only [sepNode, List.length_replicate, KindW]
      exact ⟨hrep 0, hrep 1⟩
  · rw [gate, if_neg h02]
    set c := (lo + w + 1) % 2 with hc
    set j := sw3 (if pf Q = 1 then pf P else pf Q) with hj
    have hpq : pf P ≠ pf Q := pf_ne_of_ne hP hQ hPQ
    have hj1 : j ≠ 1 := by
      rw [hj]; split_ifs with h
      · exact sw3_ne_one (fun e => hpq (e.trans h.symm))
      · exact sw3_ne_one h
    have hpw : PW (gG c j) t := by
      refine PW_of (fun L r hr hrP hrQ => ?_) t hv hPt hQt
      have := gate_peg hP hQ hr hrP hrQ hPQ h02
      rw [ht, ← hc, ← hj] at this
      exact this
    have hd : PW (gG c j) (t.drop w) := PW_append_right _ _ (htd.symm ▸ hpw)
    have hdig : (t.take w).map pf ∈ digs lo c j w := by
      have := mem_digs hj1 (t.take w) (t.drop w) hld (htd.symm ▸ hpw)
      rwa [hlt] at this
    refine ⟨⟨.g c j, (t.take w).map pf⟩, List.mem_map.mpr ⟨_, hdig, rfl⟩, ?_, by rw [List.length_map, hlt]⟩
    have hc2 : c < 2 := Nat.mod_lt _ (by norm_num)
    refine ⟨by simp [hlt, ht], by simp [hlt], ?_⟩
    simp only [List.length_map, hlt, KindW, InG]
    constructor
    · apply List.eq_replicate_iff.mpr ⟨rfl, ?_⟩
      intro x hx
      obtain ⟨L, r, h1, h2, h3⟩ := PW_proj hd hx
      simp only [gG, h1, if_true] at h2
      rw [← h3, h2]
    · intro hx
      obtain ⟨L, r, h1, h2, h3⟩ := PW_proj hd hx
      have h1' : ¬ L % 2 = c := by omega
      simp only [gG, h1', if_false] at h2
      exact h2 h3

end Mehiri
