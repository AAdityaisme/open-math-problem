/-
Copyright 2026 The crx-erdos-881 Authors.
SPDX-License-Identifier: Apache-2.0

Adapted for general `w ≥ 5` from `Erdos881/Core_stage*.lean` and Section `sec:stage` of
`lower-orders-proof.tex`.
-/
module

public import Erdos881Five.Run
public import Erdos881Five.Plant

/-!
# Stage state, CRT heads, avoidance sets `F`, `H`, `T_stage`, and `R4` helpers

This module formalizes Definition `def:state` (`State`, `IsState`) and the preparatory
constructions for Proposition `prop:stage`:
- sequential CRT heads `Heads` preserving `B2` and `Bsh`;
- the filter set `F` and avoidance sets `H`, `T_stage`;
- Lemma `lem:trap` (`stage_lem_trap`);
- Case I and Case II cancellation lemmas for Lemma `lem:R4`.
-/

@[expose] public section

open Finset Erdos881No

namespace Erdos881Low.Five

/-! ## Stage state (`def:state`) and basic consequences -/

/-- A stage state `(O, v, b, Q, ia, Pc)`. -/
structure State (w : ℕ) where
  O : Finset ℕ
  v : ℕ
  b : ℕ
  Q : ℕ
  ia : ℕ
  Pc : Finset (ℕ × ℕ)

/-- State invariants `(S1)`–`(S9)` with basis threshold `T0`. -/
structure IsState (w T0 : ℕ) (s : State w) : Prop where
  zero : 0 ∈ s.O
  sub : ∀ x ∈ s.O, x ≤ s.v
  b2 : B2 (s.O : Set ℕ)
  bsh : Bsh (s.O : Set ℕ) (s.Pc : Set (ℕ × ℕ))
  cover : ∀ g, T0 ≤ g → g ≤ s.v → IsSum (w + 1) (s.O : Set ℕ) g
  b_mem : s.b ∈ s.O
  b_pos : 0 < s.b
  b_lt : s.b < s.Q
  b_class : ∀ x ∈ s.O, x ≡ s.b [MOD s.Q] → x = s.b
  pc_mem : ∀ p ∈ s.Pc, 0 < p.1 ∧ p.1 < p.2 ∧ p.1 ∈ s.O ∧ p.2 ∈ s.O
  pc_small : ∀ p ∈ s.Pc, 4 * p.1 ≤ s.v ∧ 4 * p.2 ≤ s.v
  pc_rich : ∀ r < s.Q, r ≠ s.b → ∃ p ∈ s.Pc, p.1 % s.Q = r ∧ p.2 % s.Q = r
  pc_card : #s.Pc ≤ s.Q - 1
  Q_ge : 1024 ≤ s.Q
  lo_le : 4 * s.Q * lo w s.ia ≤ 3 * s.v
  v_le : 3 * s.v ≤ 6 * Lambda w * s.Q * lo w s.ia
  card : 4 * #s.O ≤ 2048 ^ s.ia
  C1_le : C1 w ≤ 2 ^ s.ia

lemma isState_i0_le {w T0 : ℕ} {s : State w} (hs : IsState w T0 s) : i0 w ≤ s.ia :=
  (C1_le_nu_iff w s.ia).mp hs.C1_le

lemma isState_Q_pos {w T0 : ℕ} {s : State w} (hs : IsState w T0 s) : 0 < s.Q := by
  have := hs.Q_ge; omega

lemma isState_lo_pos {w T0 : ℕ} {s : State w} (_hs : IsState w T0 s) : 0 < lo w s.ia := by
  unfold lo Lambda; positivity

lemma isState_16Q_le_3v {w T0 : ℕ} {s : State w} (hw : w = 4) (hs : IsState w T0 s) :
    16 * s.Q ≤ 3 * s.v := by
  have hlo : 4 ≤ lo w s.ia := by
    have h1 := C1_le_lo hw (isState_i0_le hs)
    have h2 : 4 ≤ C1 w := by
      unfold C1 i0
      exact le_trans (by norm_num : 4 ≤ 2 ^ 20) (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have h1 : 16 * s.Q ≤ 4 * s.Q * lo w s.ia := by nlinarith
  exact h1.trans hs.lo_le

lemma isState_4b_lt_v {w T0 : ℕ} {s : State w} (hw : w = 4) (hs : IsState w T0 s) :
    4 * s.b < s.v := by
  have h1 := isState_16Q_le_3v hw hs
  have h2 := hs.b_lt
  omega

lemma isState_lo_le_v {w T0 : ℕ} {s : State w} (hs : IsState w T0 s) : lo w s.ia ≤ s.v := by
  have hQ : 1 ≤ s.Q := by have := hs.Q_ge; omega
  have h1 := hs.lo_le
  nlinarith

lemma isState_v_le_hi {w T0 : ℕ} {s : State w} (hs : IsState w T0 s) :
    s.v ≤ 2 * s.Q * hi w s.ia := by
  have h1 := hs.v_le
  rw [hi_eq_Lambda_lo]
  have e : 6 * Lambda w * s.Q * lo w s.ia = 3 * (2 * s.Q * (Lambda w * lo w s.ia)) := by ring
  omega

lemma isState_O_nonempty {w T0 : ℕ} {s : State w} (hs : IsState w T0 s) : 1 ≤ #s.O :=
  Finset.card_pos.mpr ⟨0, hs.zero⟩

lemma isState_Q_prime {w T0 : ℕ} {s : State w} (hw : w = 4) (hs : IsState w T0 s) {b' : ℕ}
    (hb' : b' ∈ s.O) :
    Nat.Coprime s.Q (s.v * s.Q + 1) ∧ 1024 ≤ s.v * s.Q + 1 ∧ s.v < s.v * s.Q + 1 ∧
      b' < s.v * s.Q + 1 := by
  have h16 := isState_16Q_le_3v hw hs
  have hQ := hs.Q_ge
  have hcop : Nat.Coprime s.Q (s.v * s.Q + 1) := by
    rw [add_comm (s.v * s.Q) 1, Nat.coprime_add_mul_right_right s.Q 1 s.v]
    exact Nat.coprime_one_right s.Q
  have hvpos : 1 ≤ s.v := by omega
  have hvs : s.v < s.v * s.Q + 1 := by nlinarith
  have hQ' : 1024 ≤ s.v * s.Q + 1 := by nlinarith
  have hb'v : b' ≤ s.v := hs.sub b' hb'
  exact ⟨hcop, hQ', hvs, by omega⟩

lemma isState_card_ge {w T0 : ℕ} {s : State w} (hs : IsState w T0 s) :
    2 * (s.Q - 1) + 1 ≤ #s.O := by
  classical
  let R : Finset ℕ := (range s.Q).erase s.b
  have hbR : s.b ∈ range s.Q := mem_range.mpr hs.b_lt
  have hRcard : #R = s.Q - 1 := by
    rw [card_erase_of_mem hbR, card_range]
  have hRmem : ∀ r ∈ R, r < s.Q ∧ r ≠ s.b := fun r hr => by
    simp only [R, mem_erase, mem_range] at hr
    exact ⟨hr.2, hr.1⟩
  let pick : ↥R → ℕ × ℕ := fun r => (hs.pc_rich r.1 (hRmem r.1 r.2).1 (hRmem r.1 r.2).2).choose
  have hpick : ∀ r : ↥R, pick r ∈ s.Pc ∧ (pick r).1 % s.Q = r.1 ∧ (pick r).2 % s.Q = r.1 :=
    fun r => (hs.pc_rich r.1 (hRmem r.1 r.2).1 (hRmem r.1 r.2).2).choose_spec
  let f : (↥R ⊕ ↥R ⊕ Unit) → {x // x ∈ s.O} :=
    Sum.elim (fun r => ⟨(pick r).1, (hs.pc_mem _ (hpick r).1).2.2.1⟩)
      (Sum.elim (fun r => ⟨(pick r).2, (hs.pc_mem _ (hpick r).1).2.2.2⟩)
        (fun _ => ⟨s.b, hs.b_mem⟩))
  have hf_inj : Function.Injective f := by
    intro a c hac
    have hval : (f a : ℕ) = (f c : ℕ) := congrArg Subtype.val hac
    rcases a with r₁ | (r₁ | ⟨⟩) <;> rcases c with r₂ | (r₂ | ⟨⟩) <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr] at hval
    · have hm : r₁.1 = r₂.1 := by
        rw [← (hpick r₁).2.1, ← (hpick r₂).2.1, hval]
      exact congrArg Sum.inl (Subtype.ext hm)
    · have hm : r₁.1 = r₂.1 := by
        rw [← (hpick r₁).2.1, ← (hpick r₂).2.2, hval]
      have hr : r₁ = r₂ := Subtype.ext hm
      subst hr
      exact absurd hval (hs.pc_mem _ (hpick r₁).1).2.1.ne
    · exfalso
      have hm : r₁.1 = s.b := by
        rw [← (hpick r₁).2.1, hval, Nat.mod_eq_of_lt hs.b_lt]
      exact (hRmem r₁.1 r₁.2).2 hm
    · have hm : r₁.1 = r₂.1 := by
        rw [← (hpick r₁).2.2, ← (hpick r₂).2.1, hval]
      have hr : r₁ = r₂ := Subtype.ext hm
      subst hr
      exact absurd hval (hs.pc_mem _ (hpick r₁).1).2.1.ne'
    · have hm : r₁.1 = r₂.1 := by
        rw [← (hpick r₁).2.2, ← (hpick r₂).2.2, hval]
      exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext hm)
    · exfalso
      have hm : r₁.1 = s.b := by
        rw [← (hpick r₁).2.2, hval, Nat.mod_eq_of_lt hs.b_lt]
      exact (hRmem r₁.1 r₁.2).2 hm
    · exfalso
      have hm : s.b = r₂.1 := by
        rw [← (hpick r₂).2.1, ← hval, Nat.mod_eq_of_lt hs.b_lt]
      exact (hRmem r₂.1 r₂.2).2 hm.symm
    · exfalso
      have hm : s.b = r₂.1 := by
        rw [← (hpick r₂).2.2, ← hval, Nat.mod_eq_of_lt hs.b_lt]
      exact (hRmem r₂.1 r₂.2).2 hm.symm
    · rfl
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_unique] at hcard
  omega

/-! ## Sequential CRT fresh heads -/

private lemma stage_heads_ind {Q Q' b b' M0 : ℕ} (hQ : 1024 ≤ Q) (hcop : Nat.Coprime Q Q')
    (hQ' : 1024 ≤ Q') (hb'Q' : b' < Q') (Old : Finset ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, r < Q ∧ r ≠ b) :
    ∃ Heads : Finset ℕ,
      (∀ h ∈ Heads, 0 < h ∧ h % Q ≠ b ∧ h % Q' ≠ b' ∧ 6 * M0 < h ∧
        (∀ y ∈ Old, 6 * y < h) ∧ (∀ h' ∈ Heads, h' < h → 6 * h' < h)) ∧
      (∀ r ∈ R, ∃ h ∈ Heads, h % Q = r) ∧
      (∀ h ∈ Heads, h % Q ∈ R) ∧
      (∀ h₁ ∈ Heads, ∀ h₂ ∈ Heads, h₁ % Q = h₂ % Q → h₁ = h₂) ∧
      #Heads = #R := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    exact ⟨∅, by simp, by simp, by simp, by simp, by simp⟩
  | insert r R' hr ih =>
    have hR' : ∀ r' ∈ R', r' < Q ∧ r' ≠ b := fun r' hr' => hR r' (mem_insert_of_mem hr')
    obtain ⟨Heads', hH', hcov', hres', hunq', hcard'⟩ := ih hR'
    obtain ⟨hrQ, hrb⟩ := hR r (mem_insert_self r R')
    let mx := max M0 ((Old ∪ Heads').sup id)
    let u := (Nat.chineseRemainder hcop r ((b' + 1) % Q')).1
    have huQ : u ≡ r [MOD Q] := (Nat.chineseRemainder hcop r ((b' + 1) % Q')).2.1
    have huQ' : u ≡ (b' + 1) % Q' [MOD Q'] := (Nat.chineseRemainder hcop r ((b' + 1) % Q')).2.2
    let h := u + Q * Q' * (6 * mx + 1)
    have hQQ' : 6 * mx + 1 ≤ Q * Q' * (6 * mx + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have hh_gt : 6 * mx < h := by omega
    have hh_pos : 0 < h := by omega
    have hh_modQ : h % Q = r := by
      have e : h = u + Q * (Q' * (6 * mx + 1)) := by simp only [h]; ring
      calc h % Q = (u + Q * (Q' * (6 * mx + 1))) % Q := by rw [e]
        _ = u % Q := Nat.add_mul_mod_self_left _ _ _
        _ = r % Q := huQ
        _ = r := Nat.mod_eq_of_lt hrQ
    have hh_modQ' : h % Q' ≠ b' := by
      have e : h = u + Q' * (Q * (6 * mx + 1)) := by simp only [h]; ring
      rw [e, Nat.add_mul_mod_self_left]
      have h1 : u % Q' = ((b' + 1) % Q') % Q' := huQ'
      rw [h1, Nat.mod_mod]
      have h2 := Nat.mod_add_div (b' + 1) Q'
      rcases lt_or_ge (b' + 1) Q' with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]
        omega
      · have heq : b' + 1 = Q' := by omega
        rw [heq, Nat.mod_self]
        omega
    have hh_not : h ∉ Heads' := fun hh => by
      have hle : h ≤ (Old ∪ Heads').sup id := le_sup (f := id) (mem_union_right _ hh)
      omega
    refine ⟨insert h Heads', ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · refine ⟨hh_pos, hh_modQ ▸ hrb, hh_modQ', by omega, fun y hy => ?_, fun h' hh' hlt => ?_⟩
        · have hle : y ≤ (Old ∪ Heads').sup id := le_sup (f := id) (mem_union_left _ hy)
          omega
        · rcases mem_insert.mp hh' with rfl | hh'
          · exact absurd hlt (lt_irrefl _)
          · have hle : h' ≤ (Old ∪ Heads').sup id := le_sup (f := id) (mem_union_right _ hh')
            omega
      · obtain ⟨hx0, hxb, hxb', hxM, hxO, hxH⟩ := hH' x hx
        refine ⟨hx0, hxb, hxb', hxM, hxO, fun h' hh' hlt => ?_⟩
        rcases mem_insert.mp hh' with rfl | hh'
        · have hle : x ≤ (Old ∪ Heads').sup id := le_sup (f := id) (mem_union_right _ hx)
          omega
        · exact hxH h' hh' hlt
    · intro r' hr'
      rcases mem_insert.mp hr' with rfl | hr'
      · exact ⟨h, mem_insert_self _ _, hh_modQ⟩
      · obtain ⟨g, hg, hgm⟩ := hcov' r' hr'
        exact ⟨g, mem_insert_of_mem hg, hgm⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rw [hh_modQ]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (hres' x hx)
    · intro h₁ hh₁ h₂ hh₂ hmod
      rcases mem_insert.mp hh₁ with rfl | hh₁ <;> rcases mem_insert.mp hh₂ with rfl | hh₂
      · rfl
      · exfalso
        have hmem := hres' h₂ hh₂
        rw [← hmod, hh_modQ] at hmem
        exact hr hmem
      · exfalso
        have hmem := hres' h₁ hh₁
        rw [hmod, hh_modQ] at hmem
        exact hr hmem
      · exact hunq' h₁ hh₁ h₂ hh₂ hmod
    · rw [card_insert_of_notMem hh_not, card_insert_of_notMem hr, hcard']

/-- Existence of a batch of `Q - 1` sequential CRT fresh heads preserving `B2`. -/
theorem stage_heads_exists {Q Q' b b' M0 : ℕ} (hQ : 1024 ≤ Q) (hcop : Nat.Coprime Q Q')
    (hQ' : 1024 ≤ Q') (hbQ : b < Q) (hb'Q' : b' < Q')
    (Old : Finset ℕ) (hOldB2 : B2 (Old : Set ℕ)) :
    ∃ Heads : Finset ℕ,
      (∀ h ∈ Heads, 0 < h ∧ h % Q ≠ b ∧ h % Q' ≠ b' ∧ 6 * M0 < h ∧
        (∀ y ∈ Old, 6 * y < h) ∧ (∀ h' ∈ Heads, h' < h → 6 * h' < h)) ∧
      (∀ r < Q, r ≠ b → ∃ h ∈ Heads, h % Q = r) ∧
      (∀ h₁ ∈ Heads, ∀ h₂ ∈ Heads, h₁ % Q = h₂ % Q → h₁ = h₂) ∧
      #Heads = Q - 1 ∧
      B2 ((Old ∪ Heads : Finset ℕ) : Set ℕ) := by
  let R : Finset ℕ := (range Q).erase b
  have hbR : b ∈ range Q := mem_range.mpr hbQ
  have hRcard : #R = Q - 1 := by rw [card_erase_of_mem hbR, card_range]
  have hR : ∀ r ∈ R, r < Q ∧ r ≠ b := fun r hr => by
    simp only [R, mem_erase, mem_range] at hr
    exact ⟨hr.2, hr.1⟩
  obtain ⟨Heads, h1, h2, _, h4, h5⟩ := stage_heads_ind (M0 := M0) hQ hcop hQ' hb'Q' Old R hR
  have hlac : ∀ h ∈ Heads, 0 < h ∧ (∀ y ∈ Old, 5 * y < h) ∧
      (∀ h' ∈ Heads, h' < h → 5 * h' < h) := fun h hh => by
    obtain ⟨h0, _, _, _, hy, hh'⟩ := h1 h hh
    exact ⟨h0, fun y hyO => by have := hy y hyO; omega,
      fun h' hh'm hlt => by have := hh' h' hh'm hlt; omega⟩
  obtain ⟨hB2, -⟩ := bsh_of_lac_translators hOldB2 hlac (Pc := ∅) (by simp)
  refine ⟨Heads, h1, fun r hr hrb => h2 r (mem_erase.mpr ⟨hrb, mem_range.mpr hr⟩), h4,
    h5.trans hRcard, hB2⟩

/-- Adding lacunary heads above `6 * v` preserves `Bsh(·, Pc)` when pairs have `4 * p ≤ v`. -/
theorem stage_heads_bsh {O Heads : Finset ℕ} {Pc : Finset (ℕ × ℕ)} {v : ℕ}
    (hOB2 : B2 (O : Set ℕ)) (hOBsh : Bsh (O : Set ℕ) (Pc : Set (ℕ × ℕ)))
    (hPc : ∀ p ∈ Pc, 0 < p.1 ∧ p.1 < p.2 ∧ 4 * p.1 ≤ v ∧ 4 * p.2 ≤ v ∧ p.1 ∈ O ∧ p.2 ∈ O)
    (hlac : ∀ h ∈ Heads, 0 < h ∧ 6 * v < h ∧ (∀ y ∈ O, 6 * y < h) ∧
      (∀ h' ∈ Heads, h' < h → 6 * h' < h)) :
    Bsh ((O ∪ Heads : Finset ℕ) : Set ℕ) (Pc : Set (ℕ × ℕ)) := by
  intro c c' hcc' c₁ hc₁ c₂ hc₂ c₃ hc₃ c₄ hc₄ hsum
  obtain ⟨hc0, hclt, hc4, hc'4, hcO, hc'O⟩ := hPc (c, c') hcc'
  let s : Multiset ℕ := {c₁, c₂, c'}
  let t' : Multiset ℕ := {c₃, c₄, c}
  have hlac3 : ∀ h ∈ Heads, 0 < h ∧ (∀ y ∈ (O : Set ℕ), 3 * y < h) ∧
      (∀ h' ∈ Heads, h' < h → 3 * h' < h) := fun h hh => by
    obtain ⟨h0, _, hyO, hh'⟩ := hlac h hh
    exact ⟨h0, fun y hy => by have := hyO y (mem_coe.mp hy); omega,
      fun h' hh'm hlt => by have := hh' h' hh'm hlt; omega⟩
  have hcHeads : c ∉ Heads := fun hcH => by
    have := (hlac c hcH).2.1
    omega
  have hc'Heads : c' ∉ Heads := fun hc'H => by
    have := (hlac c' hc'H).2.1
    omega
  have hs_mem : ∀ x ∈ s, x ∈ (O : Set ℕ) ∪ (Heads : Set ℕ) := fun x hx => by
    simp only [s, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simpa [coe_union] using hc₁
    · simpa [coe_union] using hc₂
    · exact Or.inl (mem_coe.mpr hc'O)
  have ht'_mem : ∀ x ∈ t', x ∈ (O : Set ℕ) ∪ (Heads : Set ℕ) := fun x hx => by
    simp only [t', Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simpa [coe_union] using hc₃
    · simpa [coe_union] using hc₄
    · exact Or.inl (mem_coe.mpr hcO)
  have hst_sum : s.sum = t'.sum := by
    simp only [s, t', Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    omega
  obtain ⟨_, hH_eq, hsO, htO, hs0_sum, hcard_diff⟩ :=
    lac_cancel (by norm_num : 1 ≤ 3) hlac3 hs_mem ht'_mem (by simp [s]) (by simp [t']) hst_sum
  set s₀ := s.filter (· ∉ Heads)
  set t'₀ := t'.filter (· ∉ Heads)
  have hcard_eq : s₀.card = t'₀.card := by
    have hs3 : s.card = 3 := by simp [s]
    have ht3 : t'.card = 3 := by simp [t']
    omega
  have hc's₀ : c' ∈ s₀ := Multiset.mem_filter.mpr ⟨by simp [s], hc'Heads⟩
  have hct'₀ : c ∈ t'₀ := Multiset.mem_filter.mpr ⟨by simp [t'], hcHeads⟩
  have hs₀_le : s₀.card ≤ 3 := (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp [s])
  have hs₀_pos : 1 ≤ s₀.card :=
    Nat.succ_le_of_lt (Multiset.card_pos.mpr fun h => by simp [h] at hc's₀)
  have hs₀_eq : s₀ = t'₀ := by
    interval_cases hm : s₀.card
    · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hm
      obtain ⟨d, hd⟩ := Multiset.card_eq_one.mp (show t'₀.card = 1 by omega)
      have hac' : a = c' := by rw [ha] at hc's₀; exact (Multiset.mem_singleton.mp hc's₀).symm
      have hdc : d = c := by rw [hd] at hct'₀; exact (Multiset.mem_singleton.mp hct'₀).symm
      subst hac'; subst hdc
      rw [ha, hd] at hs0_sum
      simp only [Multiset.sum_singleton] at hs0_sum
      exact absurd hs0_sum hclt.ne'
    · obtain ⟨a, d, had⟩ := Multiset.card_eq_two.mp hm
      obtain ⟨e, f, hef⟩ := Multiset.card_eq_two.mp (show t'₀.card = 2 by omega)
      have ha_in : c' ∈ ({a, d} : Multiset ℕ) := had ▸ hc's₀
      have he_in : c ∈ ({e, f} : Multiset ℕ) := hef ▸ hct'₀
      have extract_other : ∀ {x y z : ℕ}, ({x, y} : Multiset ℕ).count z ≥ 1 →
          ∃ w, ({x, y} : Multiset ℕ) = {z, w} := by
        intro x y z hz
        have hz_mem : z ∈ ({x, y} : Multiset ℕ) := Multiset.count_pos.mp (by omega)
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz_mem
        rcases hz_mem with hzx | hzy
        · exact ⟨y, by rw [hzx]⟩
        · exact ⟨x, by rw [hzy]; exact Multiset.cons_swap _ _ 0⟩
      obtain ⟨s₂, hs₂⟩ := extract_other (Multiset.count_pos.mpr ha_in)
      obtain ⟨s₁, hs₁⟩ := extract_other (Multiset.count_pos.mpr he_in)
      have hs₂O : s₂ ∈ (O : Set ℕ) := hsO s₂ (had ▸ hs₂ ▸ by simp)
      have hs₁O : s₁ ∈ (O : Set ℕ) := htO s₁ (hef ▸ hs₁ ▸ by simp)
      have hsum2 : c' + s₂ = c + s₁ := by
        have e1 := congrArg Multiset.sum (had.trans hs₂)
        have e2 := congrArg Multiset.sum (hef.trans hs₁)
        simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at e1 e2
        omega
      by_cases hs₁0 : s₁ = 0
      · exfalso; omega
      · by_cases hs₂0 : s₂ = 0
        · exfalso
          have heq : ({s₁, c} : Multiset ℕ) = {c'} := by
            refine hOB2 {s₁, c} {c'} ?_ ?_ (by simp) (by simp) ?_
            · intro x hx
              simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact ⟨hs₁O, hs₁0⟩
              · exact ⟨mem_coe.mpr hcO, hc0.ne'⟩
            · intro x hx
              simp only [Multiset.mem_singleton] at hx
              subst hx
              exact ⟨mem_coe.mpr hc'O, by omega⟩
            · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
              omega
          have hc2 := congrArg Multiset.card heq
          simp at hc2
        · have heq : ({s₁, c} : Multiset ℕ) = {s₂, c'} := by
            refine hOB2 {s₁, c} {s₂, c'} ?_ ?_ (by simp) (by simp) ?_
            · intro x hx
              simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact ⟨hs₁O, hs₁0⟩
              · exact ⟨mem_coe.mpr hcO, hc0.ne'⟩
            · intro x hx
              simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact ⟨hs₂O, hs₂0⟩
              · exact ⟨mem_coe.mpr hc'O, by omega⟩
            · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
              omega
          have hmem : c ∈ ({s₂, c'} : Multiset ℕ) := heq ▸ (by simp)
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · have hs₁c' : s₁ = c' := by omega
            rw [had, hs₂, hef, hs₁, hs₁c']
            exact Multiset.cons_swap c' c 0
          · exact absurd rfl hclt.ne
    · have hs₀_all : s₀ = s := by
        have hsub : s₀ ≤ s := Multiset.filter_le _ _
        exact Multiset.eq_of_le_of_card_le hsub (by simp [s, hm])
      have ht'₀_all : t'₀ = t' := by
        have hsub : t'₀ ≤ t' := Multiset.filter_le _ _
        exact Multiset.eq_of_le_of_card_le hsub (by simp [t']; omega)
      have hc1O : c₁ ∈ (O : Set ℕ) := hsO c₁ (hs₀_all ▸ by simp [s])
      have hc2O : c₂ ∈ (O : Set ℕ) := hsO c₂ (hs₀_all ▸ by simp [s])
      have hc3O : c₃ ∈ (O : Set ℕ) := htO c₃ (ht'₀_all ▸ by simp [t'])
      have hc4O : c₄ ∈ (O : Set ℕ) := htO c₄ (ht'₀_all ▸ by simp [t'])
      rw [hs₀_all, ht'₀_all]
      exact hOBsh hcc' c₁ hc1O c₂ hc2O c₃ hc3O c₄ hc4O hsum
  show s = t'
  rw [← Multiset.filter_add_not (· ∈ Heads) s, ← Multiset.filter_add_not (· ∈ Heads) t', hH_eq]
  exact congrArg (fun m => t'.filter (· ∈ Heads) + m) hs₀_eq

/-- Choose distinct heads `h₁*, h₂* ∈ Heads` with `(h₁* + h₂*) % Q = b`. -/
lemma stage_pick_star_heads {Q b : ℕ} (hQ : 1024 ≤ Q) (hb0 : 0 < b) (hbQ : b < Q)
    (Heads : Finset ℕ) (hcov : ∀ r < Q, r ≠ b → ∃ h ∈ Heads, h % Q = r) :
    ∃ h1 h2, h1 ∈ Heads ∧ h2 ∈ Heads ∧ h1 ≠ h2 ∧ (h1 + h2) % Q = b := by
  have hr1 : ∃ r1 ∈ ({1, 2, 3} : Finset ℕ), r1 ≠ b ∧ (2 * r1) % Q ≠ b := by
    by_contra hcon
    push Not at hcon
    have h1 := hcon 1 (by simp)
    have h2 := hcon 2 (by simp)
    have h3 := hcon 3 (by simp)
    rw [Nat.mod_eq_of_lt (by omega : 2 * 1 < Q)] at h1
    rw [Nat.mod_eq_of_lt (by omega : 2 * 2 < Q)] at h2
    rw [Nat.mod_eq_of_lt (by omega : 2 * 3 < Q)] at h3
    by_cases hb1 : 1 = b
    · have : 2 = b := by omega
      omega
    · have := h1 hb1; omega
  obtain ⟨r1, hr1m, hr1b, h2r1b⟩ := hr1
  have hr1Q : r1 < Q := by
    simp only [mem_insert, mem_singleton] at hr1m
    rcases hr1m with rfl | rfl | rfl <;> omega
  have hr1pos : 0 < r1 := by
    simp only [mem_insert, mem_singleton] at hr1m
    rcases hr1m with rfl | rfl | rfl <;> omega
  let r2 := (b + Q - r1) % Q
  have hr2Q : r2 < Q := Nat.mod_lt _ (by omega)
  have hr2b : r2 ≠ b := by
    intro heq
    have hmod : (b + Q - r1) % Q = b := heq
    rcases le_or_gt r1 b with hle | hgt
    · have e : b + Q - r1 = (b - r1) + Q * 1 := by omega
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · have e : b + Q - r1 < Q := by omega
      rw [Nat.mod_eq_of_lt e] at hmod
      omega
  have hr12 : r1 ≠ r2 := by
    intro heq
    have hmod : (2 * r1) % Q = b := by
      have hr2_add : (r1 + (b + Q - r1)) % Q = b := by
        rw [show r1 + (b + Q - r1) = b + Q * 1 by omega, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hbQ]
      have e : (r1 + r2) % Q = b := by
        simpa [r2, Nat.add_mod_mod] using hr2_add
      rwa [← heq, show r1 + r1 = 2 * r1 by ring] at e
    exact h2r1b hmod
  obtain ⟨h1, hh1, hh1m⟩ := hcov r1 hr1Q hr1b
  obtain ⟨h2, hh2, hh2m⟩ := hcov r2 hr2Q hr2b
  have hne : h1 ≠ h2 := fun heq => hr12 (by rw [← hh1m, ← hh2m, heq])
  have hsum : (h1 + h2) % Q = b := by
    rw [Nat.add_mod, hh1m, hh2m, Nat.add_mod_mod]
    have e : r1 + (b + Q - r1) = b + Q * 1 := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbQ]
  exact ⟨h1, h2, hh1, hh2, hne, hsum⟩

/-- Choose the compensating head `h(c) ∈ Heads` for `(c + b) % Q ≠ 0`. -/
lemma stage_pick_head {Q b : ℕ} (hQ : 0 < Q) (_hb0 : 0 < b) (_hbQ : b < Q)
    (Heads : Finset ℕ) (hcov : ∀ r < Q, r ≠ b → ∃ h ∈ Heads, h % Q = r)
    {c : ℕ} (hc : (c + b) % Q ≠ 0) :
    ∃ h ∈ Heads, (c + h) % Q = 0 := by
  let r := (Q - c % Q) % Q
  have hrQ : r < Q := Nat.mod_lt _ hQ
  have hcr : (c + r) % Q = 0 := by
    have hm := Nat.mod_lt c hQ
    calc (c + r) % Q = (c % Q + r % Q) % Q := Nat.add_mod c r Q
      _ = (c % Q + (Q - c % Q) % Q) % Q := by rw [Nat.mod_eq_of_lt hrQ]
      _ = (c % Q + (Q - c % Q)) % Q := by rw [Nat.add_mod_mod]
      _ = Q % Q := by rw [Nat.add_sub_of_le hm.le]
      _ = 0 := Nat.mod_self Q
  have hrb : r ≠ b := by
    intro heq
    have h0 := hcr
    rw [heq] at h0
    exact hc h0
  obtain ⟨h, hh, hhm⟩ := hcov r hrQ hrb
  refine ⟨h, hh, ?_⟩
  calc (c + h) % Q = (c % Q + h % Q) % Q := Nat.add_mod c h Q
    _ = (c % Q + r % Q) % Q := by rw [hhm, Nat.mod_eq_of_lt hrQ]
    _ = (c + r) % Q := (Nat.add_mod c r Q).symm
    _ = 0 := hcr

/-! ## Filter set `F`, `H`, `T_stage`, and Lemma `lem:trap` -/

/-- Definition and bounds for the stage filter `F` used in levels `m0 + 1 .. m`. -/
theorem stage_F_exists {w Q b m0 : ℕ} (hQ : 1024 ≤ Q) (O_ext : Finset ℕ) (hO_ge : Q ≤ #O_ext)
    (hfn : ℕ → ℕ) (h1s h2s : ℕ) :
    ∃ F : Finset ℕ,
      #F ≤ #O_ext ^ 5 ∧
      (∀ y ∈ F, 2 * w * hi w m0 < y) ∧
      (∀ c ∈ O_ext.erase b, ∀ f1 ∈ O_ext.erase b, ∀ f2 ∈ O_ext.erase b, ∀ y,
        (c + b) % Q ≠ 0 → 2 * w * hi w m0 < y → Q * y + f1 + f2 = b + c + hfn c → y ∈ F) ∧
      (∀ c ∈ O_ext.erase b, ∀ f1 ∈ O_ext.erase b, ∀ f2 ∈ O_ext.erase b, ∀ f3 ∈ O_ext.erase b,
        ∀ y, (c + b) % Q = 0 → 2 * w * hi w m0 < y →
        Q * y + f1 + f2 + f3 = b + c + h1s + h2s → y ∈ F) ∧
      (∀ c ∈ O_ext.erase b, ∀ f1 ∈ O_ext.erase b, ∀ f2 ∈ O_ext.erase b, ∀ y,
        (c + b) % Q = 0 → 2 * w * hi w m0 < y →
        Q * y + f1 + f2 = b + c + h1s + h2s → y ∈ F) ∧
      (∀ c1 ∈ O_ext.erase b, ∀ c2 ∈ O_ext.erase b, ∀ f1 ∈ O_ext.erase b, ∀ f2 ∈ O_ext.erase b,
        ∀ y, (c1 + c2) % Q = b → 2 * w * hi w m0 < y →
        Q * y + b + f1 + f2 = c1 + c2 + h1s + h2s → y ∈ F) := by
  classical
  let O' := O_ext.erase b
  have hO' : #O' ≤ #O_ext := card_erase_le
  let M := 2 * w * hi w m0
  let q := fun num den : ℕ => (num - den) / Q
  let F1 := ((O' ×ˢ O' ×ˢ O').filter fun p =>
    (p.1 + b) % Q ≠ 0 ∧ p.2.1 + p.2.2 ≤ b + p.1 + hfn p.1 ∧
    Q ∣ b + p.1 + hfn p.1 - (p.2.1 + p.2.2) ∧
    M < q (b + p.1 + hfn p.1) (p.2.1 + p.2.2)).image
      fun p => q (b + p.1 + hfn p.1) (p.2.1 + p.2.2)
  let F2a := ((O' ×ˢ O' ×ˢ O' ×ˢ O').filter fun p =>
    (p.1 + b) % Q = 0 ∧ p.2.1 + p.2.2.1 + p.2.2.2 ≤ b + p.1 + h1s + h2s ∧
    Q ∣ b + p.1 + h1s + h2s - (p.2.1 + p.2.2.1 + p.2.2.2) ∧
    M < q (b + p.1 + h1s + h2s) (p.2.1 + p.2.2.1 + p.2.2.2)).image
      fun p => q (b + p.1 + h1s + h2s) (p.2.1 + p.2.2.1 + p.2.2.2)
  let F2b := ((O' ×ˢ O' ×ˢ O').filter fun p =>
    (p.1 + b) % Q = 0 ∧ p.2.1 + p.2.2 ≤ b + p.1 + h1s + h2s ∧
    Q ∣ b + p.1 + h1s + h2s - (p.2.1 + p.2.2) ∧
    M < q (b + p.1 + h1s + h2s) (p.2.1 + p.2.2)).image
      fun p => q (b + p.1 + h1s + h2s) (p.2.1 + p.2.2)
  let F3 := ((O' ×ˢ O' ×ˢ O' ×ˢ O').filter fun p =>
    (p.1 + p.2.1) % Q = b ∧ b + p.2.2.1 + p.2.2.2 ≤ p.1 + p.2.1 + h1s + h2s ∧
    Q ∣ p.1 + p.2.1 + h1s + h2s - (b + p.2.2.1 + p.2.2.2) ∧
    M < q (p.1 + p.2.1 + h1s + h2s) (b + p.2.2.1 + p.2.2.2)).image
      fun p => q (p.1 + p.2.1 + h1s + h2s) (b + p.2.2.1 + p.2.2.2)
  let F := F1 ∪ F2a ∪ F2b ∪ F3
  have hQ0 : 0 < Q := by omega
  have hF1_c : #F1 ≤ #O_ext ^ 3 := by
    refine card_image_le.trans ((card_le_card (filter_subset _ _)).trans ?_)
    simp only [card_product]
    have h1 : #O' * (#O' * #O') ≤ #O_ext * (#O_ext * #O_ext) :=
      Nat.mul_le_mul hO' (Nat.mul_le_mul hO' hO')
    nlinarith
  have hF2a_c : #F2a ≤ #O_ext ^ 4 := by
    refine card_image_le.trans ((card_le_card (filter_subset _ _)).trans ?_)
    simp only [card_product]
    have h1 : #O' * (#O' * (#O' * #O')) ≤ #O_ext * (#O_ext * (#O_ext * #O_ext)) :=
      Nat.mul_le_mul hO' (Nat.mul_le_mul hO' (Nat.mul_le_mul hO' hO'))
    calc #O' * (#O' * (#O' * #O')) ≤ #O_ext * (#O_ext * (#O_ext * #O_ext)) := h1
      _ = #O_ext ^ 4 := by ring
  have hF2b_c : #F2b ≤ #O_ext ^ 3 := by
    refine card_image_le.trans ((card_le_card (filter_subset _ _)).trans ?_)
    simp only [card_product]
    have h1 : #O' * (#O' * #O') ≤ #O_ext * (#O_ext * #O_ext) :=
      Nat.mul_le_mul hO' (Nat.mul_le_mul hO' hO')
    nlinarith
  have hF3_c : #F3 ≤ #O_ext ^ 4 := by
    refine card_image_le.trans ((card_le_card (filter_subset _ _)).trans ?_)
    simp only [card_product]
    have h1 : #O' * (#O' * (#O' * #O')) ≤ #O_ext * (#O_ext * (#O_ext * #O_ext)) :=
      Nat.mul_le_mul hO' (Nat.mul_le_mul hO' (Nat.mul_le_mul hO' hO'))
    calc #O' * (#O' * (#O' * #O')) ≤ #O_ext * (#O_ext * (#O_ext * #O_ext)) := h1
      _ = #O_ext ^ 4 := by ring
  have hF_c : #F ≤ #O_ext ^ 5 := by
    have hc1 := card_union_le (F1 ∪ F2a ∪ F2b) F3
    have hc2 := card_union_le (F1 ∪ F2a) F2b
    have hc3 := card_union_le F1 F2a
    have h34 : #O_ext ^ 3 ≤ #O_ext ^ 4 := by
      have : #O_ext ^ 4 = #O_ext * #O_ext ^ 3 := by ring
      nlinarith
    have h45 : 4 * #O_ext ^ 4 ≤ #O_ext ^ 5 := by
      have : #O_ext ^ 5 = #O_ext * #O_ext ^ 4 := by ring
      nlinarith
    have hsum : #F ≤ #F1 + #F2a + #F2b + #F3 := by
      change #(F1 ∪ F2a ∪ F2b ∪ F3) ≤ #F1 + #F2a + #F2b + #F3
      omega
    omega
  refine ⟨F, hF_c, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases mem_union.mp hy with hy | hy
    · rcases mem_union.mp hy with hy | hy
      · rcases mem_union.mp hy with hy | hy
        · obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
          exact (mem_filter.mp hp).2.2.2.2
        · obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
          exact (mem_filter.mp hp).2.2.2.2
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
        exact (mem_filter.mp hp).2.2.2.2
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hp).2.2.2.2
  · intro c hc f1 hf1 f2 hf2 y hmod hyM heq
    refine mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image.mpr ?_)))
    have e : q (b + c + hfn c) (f1 + f2) = y := by
      change (b + c + hfn c - (f1 + f2)) / Q = y
      rw [show b + c + hfn c - (f1 + f2) = Q * y by omega, Nat.mul_div_cancel_left _ hQ0]
    refine ⟨(c, f1, f2), mem_filter.mpr ⟨mem_product.mpr ⟨hc, mem_product.mpr ⟨hf1, hf2⟩⟩, ?_⟩, e⟩
    dsimp only
    exact ⟨hmod, by omega, ⟨y, by omega⟩, by simpa only [e] using hyM⟩
  · intro c hc f1 hf1 f2 hf2 f3 hf3 y hmod hyM heq
    refine mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ?_)))
    have e : q (b + c + h1s + h2s) (f1 + f2 + f3) = y := by
      change (b + c + h1s + h2s - (f1 + f2 + f3)) / Q = y
      rw [show b + c + h1s + h2s - (f1 + f2 + f3) = Q * y by omega,
        Nat.mul_div_cancel_left _ hQ0]
    refine ⟨(c, f1, f2, f3), mem_filter.mpr ⟨mem_product.mpr ⟨hc, mem_product.mpr ⟨hf1,
      mem_product.mpr ⟨hf2, hf3⟩⟩⟩, ?_⟩, e⟩
    dsimp only
    exact ⟨hmod, by omega, ⟨y, by omega⟩, by simpa only [e] using hyM⟩
  · intro c hc f1 hf1 f2 hf2 y hmod hyM heq
    refine mem_union_left _ (mem_union_right _ (mem_image.mpr ?_))
    have e : q (b + c + h1s + h2s) (f1 + f2) = y := by
      change (b + c + h1s + h2s - (f1 + f2)) / Q = y
      rw [show b + c + h1s + h2s - (f1 + f2) = Q * y by omega, Nat.mul_div_cancel_left _ hQ0]
    refine ⟨(c, f1, f2), mem_filter.mpr ⟨mem_product.mpr ⟨hc, mem_product.mpr ⟨hf1, hf2⟩⟩, ?_⟩, e⟩
    dsimp only
    exact ⟨hmod, by omega, ⟨y, by omega⟩, by simpa only [e] using hyM⟩
  · intro c1 hc1 c2 hc2 f1 hf1 f2 hf2 y hmod hyM heq
    refine mem_union_right _ (mem_image.mpr ?_)
    have e : q (c1 + c2 + h1s + h2s) (b + f1 + f2) = y := by
      change (c1 + c2 + h1s + h2s - (b + f1 + f2)) / Q = y
      rw [show c1 + c2 + h1s + h2s - (b + f1 + f2) = Q * y by omega,
        Nat.mul_div_cancel_left _ hQ0]
    refine ⟨(c1, c2, f1, f2), mem_filter.mpr ⟨mem_product.mpr ⟨hc1, mem_product.mpr ⟨hc2,
      mem_product.mpr ⟨hf1, hf2⟩⟩⟩, ?_⟩, e⟩
    dsimp only
    exact ⟨hmod, by omega, ⟨y, by omega⟩, by simpa only [e] using hyM⟩

/-- The avoidance set `H = {y | ∃ c₁, c₂ ∈ O_ext', Q * y + c₁ + c₂ = n_b}`. -/
lemma stage_H_exists {Q n b : ℕ} (hQ : 0 < Q) (O_ext : Finset ℕ) :
    ∃ H : Finset ℕ, #H ≤ #O_ext ^ 2 ∧
      (∀ y, y ∈ H ↔ ∃ c1 ∈ O_ext, ∃ c2 ∈ O_ext, c1 ≠ b ∧ c2 ≠ b ∧ Q * y + c1 + c2 = n) := by
  classical
  let H := ((O_ext ×ˢ O_ext).filter fun p =>
    p.1 ≠ b ∧ p.2 ≠ b ∧ ∃ y, Q * y + p.1 + p.2 = n).image fun p => (n - p.1 - p.2) / Q
  refine ⟨H, ?_, ?_⟩
  · refine card_image_le.trans ((card_le_card (filter_subset _ _)).trans ?_)
    rw [card_product, sq]
  · intro y
    simp only [H, mem_image, mem_filter, mem_product, Prod.exists]
    constructor
    · rintro ⟨c1, c2, ⟨⟨h1, h2⟩, hb1, hb2, y', hy'⟩, rfl⟩
      have e : (n - c1 - c2) / Q = y' := by
        rw [show n - c1 - c2 = Q * y' by omega, Nat.mul_div_cancel_left _ hQ]
      exact ⟨c1, h1, c2, h2, hb1, hb2, by rw [e]; exact hy'⟩
    · rintro ⟨c1, h1, c2, h2, hb1, hb2, h⟩
      refine ⟨c1, c2, ⟨⟨h1, h2⟩, hb1, hb2, y, h⟩, ?_⟩
      rw [show n - c1 - c2 = Q * y by omega, Nat.mul_div_cancel_left _ hQ]

private lemma stage_exists_fin {α : Type*} (m : ℕ) (u : Multiset α) (h : u.card = m) :
    ∃ a : Fin m → α, (univ : Finset (Fin m)).val.map a = u := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep u
  have hl : l.length = m := h
  subst hl
  refine ⟨l.get, ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get]
  rfl

/-- The avoidance set `T_stage = {y | ∃ t ∈ (w + 2) O_ext, Q * y + t = n_b}`. -/
lemma stage_T_exists {w Q n : ℕ} (hQ : 0 < Q) (O_ext : Finset ℕ) (h0 : 0 ∈ O_ext) :
    ∃ Ts : Finset ℕ, #Ts ≤ #O_ext ^ (w + 2) ∧
      (∀ (y : ℕ) (Γ : Multiset ℕ), Γ.card ≤ w + 2 → (∀ c ∈ Γ, c ∈ O_ext) →
        Q * y + Γ.sum = n → y ∈ Ts) ∧
      ∀ y ∈ Ts, ∃ t : Fin (w + 2) → ℕ, (∀ r, t r ∈ O_ext) ∧ Q * y + ∑ r, t r = n := by
  classical
  let Ts := ((Fintype.piFinset fun _ : Fin (w + 2) => O_ext).filter fun g =>
    ∑ r, g r ≤ n ∧ Q ∣ n - ∑ r, g r).image fun g => (n - ∑ r, g r) / Q
  refine ⟨Ts, ?_, ?_, ?_⟩
  · refine card_image_le.trans ((card_le_card (filter_subset _ _)).trans ?_)
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  · intro y Γ hcard hΓ hsum
    obtain ⟨g, hg⟩ := stage_exists_fin (w + 2) (Γ + Multiset.replicate (w + 2 - Γ.card) 0)
      (by simp only [Multiset.card_add, Multiset.card_replicate]; omega)
    have hsg : ∑ r, g r = Γ.sum := by
      have : ∑ r, g r = ((univ : Finset (Fin (w + 2))).val.map g).sum := rfl
      rw [this, hg]; simp
    refine mem_image.mpr ⟨g, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r => ?_, ?_⟩, ?_⟩
    · have : g r ∈ Γ + Multiset.replicate (w + 2 - Γ.card) 0 := by
        rw [← hg]; exact Multiset.mem_map_of_mem g (mem_univ r)
      rcases Multiset.mem_add.mp this with h1 | h1
      · exact hΓ _ h1
      · rw [Multiset.eq_of_mem_replicate h1]; exact h0
    · exact ⟨by omega, ⟨y, by omega⟩⟩
    · rw [hsg, show n - Γ.sum = Q * y by omega, Nat.mul_div_cancel_left _ hQ]
  · intro y hy
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hy
    obtain ⟨hgO, hle, hdvd⟩ := mem_filter.mp hg
    refine ⟨g, Fintype.mem_piFinset.mp hgO, ?_⟩
    rw [Nat.mul_div_cancel' hdvd]
    omega

/-- Lemma `lem:trap`: `n_b ∉ (w + 2)(S_2 \ {b})`. -/
theorem stage_lem_trap {w Q b n hmax : ℕ} (hb0 : 0 < b) (hbQ : b < Q)
    (O_ext X H Ts : Finset ℕ) (hnb : n % Q = b)
    (hO : ∀ x ∈ O_ext, x ≤ hmax)
    (huniq : ∀ x ∈ O_ext, x ≡ b [MOD Q] → x = b)
    (hn_big : (w + 2) * hmax < n)
    (hFF : FF w H Ts X)
    (hH : ∀ y, ∀ c1 ∈ O_ext, ∀ c2 ∈ O_ext, c1 ≠ b → c2 ≠ b → Q * y + c1 + c2 = n → y ∈ H)
    (hTs : ∀ (y : ℕ) (Γ : Multiset ℕ), Γ.card ≤ w + 2 → (∀ c ∈ Γ, c ∈ O_ext) →
      Q * y + Γ.sum = n → y ∈ Ts) :
    ¬ IsSum (w + 2) ((oldU Q O_ext X : Set ℕ) \ {b}) n := by
  classical
  rintro ⟨f, hf, hsum⟩
  have hz : ∀ r, ∃ z, f r ∉ O_ext → z ∈ X ∧ Q * z = f r := by
    intro r
    by_cases hr : f r ∈ O_ext
    · exact ⟨0, fun h => absurd hr h⟩
    · rcases mem_union.mp (mem_coe.mp (hf r).1) with h | h
      · exact absurd h hr
      · obtain ⟨z, hzX, hzq⟩ := mem_image.mp h
        exact ⟨z, fun _ => ⟨hzX, hzq⟩⟩
  choose z hz using hz
  let I : Finset (Fin (w + 2)) := univ.filter fun r => f r ∈ O_ext
  let J : Finset (Fin (w + 2)) := univ.filter fun r => ¬ f r ∈ O_ext
  have hcard : #I + #J = w + 2 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (w + 2)))) fun r =>
      f r ∈ O_ext
    simpa [I, J] using this
  have hsplit : ∑ r ∈ I, f r + ∑ r ∈ J, f r = n := by
    rw [← hsum]; exact sum_filter_add_sum_filter_not univ _ _
  let Γ : Multiset ℕ := I.val.map f
  let u : Multiset ℕ := J.val.map z
  have hΓsum : Γ.sum = ∑ r ∈ I, f r := rfl
  have husum : Q * u.sum = ∑ r ∈ J, f r := by
    have : u.sum = ∑ r ∈ J, z r := rfl
    rw [this, mul_sum]
    exact sum_congr rfl fun r hr => (hz r (mem_filter.mp hr).2).2
  have hΓcard : Γ.card = #I := Multiset.card_map _ _
  have hucard : u.card = #J := Multiset.card_map _ _
  have hΓmem : ∀ c ∈ Γ, c ∈ O_ext ∧ c ≠ b := by
    intro c hc
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hc
    exact ⟨(mem_filter.mp (mem_def.mpr hr)).2, fun h => (hf r).2 (by simp [h])⟩
  have humem : ∀ x ∈ u, x ∈ X := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    exact (hz r (mem_filter.mp (mem_def.mpr hr)).2).1
  have hmain : Q * u.sum + Γ.sum = n := by rw [husum, hΓsum, add_comm]; exact hsplit
  rcases Nat.lt_or_ge Γ.card 3 with h3 | h3
  · interval_cases hc : Γ.card
    · have h0 : Γ = 0 := Multiset.card_eq_zero.mp hc
      rw [h0, Multiset.sum_zero, add_zero] at hmain
      have hd : Q ∣ n := hmain ▸ Dvd.intro u.sum rfl
      have : n % Q = 0 := Nat.mod_eq_zero_of_dvd hd
      omega
    · obtain ⟨c, hcΓ⟩ := Multiset.card_eq_one.mp hc
      have hcm := hΓmem c (hcΓ ▸ Multiset.mem_singleton_self c)
      rw [hcΓ, Multiset.sum_singleton] at hmain
      have hmod : c ≡ b [MOD Q] := by
        have h1 : n % Q = (Q * u.sum + c) % Q := congrArg (· % Q) hmain.symm
        rw [hnb, Nat.mul_add_mod_self_left] at h1
        exact h1.symm.trans (Nat.mod_eq_of_lt hbQ).symm
      exact hcm.2 (huniq c hcm.1 hmod)
    · obtain ⟨c1, c2, hcΓ⟩ := Multiset.card_eq_two.mp hc
      have h1 := hΓmem c1 (hcΓ ▸ by simp)
      have h2 := hΓmem c2 (hcΓ ▸ by simp)
      have huw : u.card = w := by omega
      refine (hFF u humem).2 huw (hH u.sum c1 h1.1 c2 h2.1 h1.2 h2.2 ?_)
      rw [hcΓ] at hmain
      simpa [add_assoc] using hmain
  · by_cases hu0 : u = 0
    · have hle : Γ.sum ≤ Γ.card • hmax :=
        Multiset.sum_le_card_nsmul Γ hmax fun c hc => hO c (hΓmem c hc).1
      rw [hu0, Multiset.sum_zero, mul_zero, zero_add] at hmain
      rw [smul_eq_mul] at hle
      have : Γ.card * hmax ≤ (w + 2) * hmax := Nat.mul_le_mul_right hmax (by omega)
      omega
    · exact (hFF u humem).1 hu0 (by omega) (hTs u.sum Γ (by omega) (fun c hc => (hΓmem c hc).1)
        hmain)

/-! ## Case I and Case II cancellation lemmas for Lemma `lem:R4` -/

/-- Case I of Lemma `lem:R4`: cancelling heads from two `≤ 4`-term multisets in `B ∪ Heads` leaves
a `≤ 2`-term identity in the `B2` set `B` that contradicts `b ∉ L₀`. -/
lemma stage_R4_caseI {B : Finset ℕ} {Heads : Finset ℕ} {b : ℕ}
    (hBB2 : B2 (B : Set ℕ)) (hb0 : 0 < b) (hbH : b ∉ Heads)
    (hlac : ∀ h ∈ Heads, 0 < h ∧ (∀ y ∈ B, 6 * y < h) ∧ (∀ h' ∈ Heads, h' < h → 6 * h' < h))
    {L R : Multiset ℕ} (hL : ∀ x ∈ L, x ∈ (B : Set ℕ) ∪ (Heads : Set ℕ))
    (hR : ∀ x ∈ R, x ∈ (B : Set ℕ) ∪ (Heads : Set ℕ))
    (hLc : L.card ≤ 4) (hRc : R.card ≤ 4) (hcard : L.card = R.card)
    (hRn : (R.filter (· ∉ Heads)).card ≤ 2) (hsum : L.sum = R.sum)
    (hbL : b ∉ L) (hbR : b ∈ R) : False := by
  have hlac4 : ∀ h ∈ Heads, 0 < h ∧ (∀ y ∈ (B : Set ℕ), 4 * y < h) ∧
      (∀ h' ∈ Heads, h' < h → 4 * h' < h) := fun h hh => by
    obtain ⟨h0, hyB, hh'⟩ := hlac h hh
    exact ⟨h0, fun y hy => by have := hyB y (mem_coe.mp hy); omega,
      fun h' hh'm hlt => by have := hh' h' hh'm hlt; omega⟩
  obtain ⟨_, hHeq, hsB, htB, hs_sum, hcard_diff⟩ :=
    lac_cancel (by norm_num : 1 ≤ 4) hlac4 hL hR hLc hRc hsum
  have hLc2 : (L.filter (· ∉ Heads)).card ≤ 2 := by omega
  have hbR0 : b ∈ R.filter (· ∉ Heads) := Multiset.mem_filter.mpr ⟨hbR, hbH⟩
  have hb_in_L0 : b ∈ L.filter (· ∉ Heads) :=
    b2_mem_of_sum_eq hBB2 hsB htB hLc2 hRn hs_sum hb0.ne' hbR0
  exact hbL (Multiset.mem_filter.mp hb_in_L0).1

private lemma mul_sum_le_card_mul (k B : ℕ) (s : Multiset ℕ) (hs : ∀ x ∈ s, k * x ≤ B) :
    k * s.sum ≤ s.card * B := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.mul_add, Nat.add_mul, one_mul,
      Nat.add_comm (s.card * B) B]
    exact Nat.add_le_add (hs a (Multiset.mem_cons_self _ _))
      (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))

/-- Case II of Lemma `lem:R4`: comparing heads in `Q * y + L.sum = R.sum` where `2 * v < Q * y`
and `R` has at most two non-head terms forces `2 * w * hi w m0 < y`. -/
lemma stage_R4_caseII {w v Q m0 y : ℕ} (B Heads : Finset ℕ) (_hQ : 0 < Q)
    (hB : ∀ x ∈ B, x ≤ v)
    (hlac : ∀ h ∈ Heads, 0 < h ∧ 6 * w * Q * hi w m0 < h ∧
      (∀ x ∈ B, 6 * x < h) ∧ (∀ h' ∈ Heads, h' < h → 6 * h' < h))
    {L R : Multiset ℕ} (hL : ∀ x ∈ L, x ∈ (B : Set ℕ) ∪ (Heads : Set ℕ))
    (hR : ∀ x ∈ R, x ∈ (B : Set ℕ) ∪ (Heads : Set ℕ))
    (hLc : L.card ≤ 4) (hRc : R.card ≤ 4) (hRn : (R.filter (· ∉ Heads)).card ≤ 2)
    (hyv : 2 * v < Q * y) (heq : Q * y + L.sum = R.sum) :
    2 * w * hi w m0 < y := by
  classical
  let D : Finset ℕ := (L.toFinset ∪ R.toFinset).filter fun h => h ∈ Heads ∧ L.count h ≠ R.count h
  by_cases hD : D.Nonempty
  · let hmax := D.max' hD
    have hhmax : hmax ∈ D := max'_mem D hD
    have hhmaxH : hmax ∈ Heads := (mem_filter.mp hhmax).2.1
    have hhmax_ne : L.count hmax ≠ R.count hmax := (mem_filter.mp hhmax).2.2
    have habove : ∀ h ∈ Heads, hmax < h → L.count h = R.count h := by
      intro h hhH hgt
      by_contra hne
      have hmem : h ∈ D := by
        refine mem_filter.mpr ⟨mem_union.mpr ?_, hhH, hne⟩
        by_cases hcL : 0 < L.count h
        · exact Or.inl (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hcL))
        · have hcR : 0 < R.count h := by omega
          exact Or.inr (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hcR))
      have hle := le_max' D h hmem
      omega
    have hsplit : ∀ u : Multiset ℕ,
        u.sum = u.count hmax * hmax + (u.filter (· < hmax)).sum + (u.filter (hmax < ·)).sum := by
      intro u
      have h1 : u = u.filter (· ≤ hmax) + u.filter (hmax < ·) := by
        simpa [not_le] using (Multiset.filter_add_not (· ≤ hmax) u).symm
      have h2 : (u.filter (· ≤ hmax)).count hmax = u.count hmax := by simp
      have h3 : (u.filter (· ≤ hmax)).filter (· ≠ hmax) = u.filter (· < hmax) := by
        ext x
        simp only [Multiset.count_filter]
        split_ifs <;> first | rfl | omega
      have hsum1 := congrArg Multiset.sum h1
      rw [Multiset.sum_add] at hsum1
      have hsum2 := sum_eq_count_add hmax (u.filter (· ≤ hmax))
      rw [h2, h3] at hsum2
      rw [hsum1, hsum2]
    have hgt_eq : L.filter (hmax < ·) = R.filter (hmax < ·) := by
      ext x
      simp only [Multiset.count_filter]
      split_ifs with hx
      · by_cases hmem : x ∈ L ∨ x ∈ R
        · rcases hmem.elim (hL x) (hR x) with hxB | hxH
          · exfalso
            have := (hlac hmax hhmaxH).2.2.1 x (mem_coe.mp hxB)
            omega
          · exact habove x (mem_coe.mp hxH) hx
        · push Not at hmem
          rw [Multiset.count_eq_zero_of_notMem hmem.1, Multiset.count_eq_zero_of_notMem hmem.2]
      · rfl
    have hLsmall : 6 * (L.filter (· < hmax)).sum ≤ 4 * (hmax - 1) := by
      have hc : (L.filter (· < hmax)).card ≤ 4 :=
        (Multiset.card_le_card (Multiset.filter_le _ _)).trans hLc
      have hm := mul_sum_le_card_mul 6 (hmax - 1) (L.filter (· < hmax)) fun x hx => by
        obtain ⟨hxL, hxlt⟩ := Multiset.mem_filter.mp hx
        rcases hL x hxL with hxB | hxH
        · have := (hlac hmax hhmaxH).2.2.1 x (mem_coe.mp hxB); omega
        · have := (hlac hmax hhmaxH).2.2.2 x (mem_coe.mp hxH) hxlt; omega
      exact hm.trans (Nat.mul_le_mul_right _ hc)
    have hRsmall : 6 * (R.filter (· < hmax)).sum ≤ 4 * (hmax - 1) := by
      have hc : (R.filter (· < hmax)).card ≤ 4 :=
        (Multiset.card_le_card (Multiset.filter_le _ _)).trans hRc
      have hm := mul_sum_le_card_mul 6 (hmax - 1) (R.filter (· < hmax)) fun x hx => by
        obtain ⟨hxR, hxlt⟩ := Multiset.mem_filter.mp hx
        rcases hR x hxR with hxB | hxH
        · have := (hlac hmax hhmaxH).2.2.1 x (mem_coe.mp hxB); omega
        · have := (hlac hmax hhmaxH).2.2.2 x (mem_coe.mp hxH) hxlt; omega
      exact hm.trans (Nat.mul_le_mul_right _ hc)
    have hLs := hsplit L
    have hRs := hsplit R
    rw [hgt_eq] at hLs
    have hh0 := (hlac hmax hhmaxH).1
    have hhm0 := (hlac hmax hhmaxH).2.1
    rcases lt_or_gt_of_ne hhmax_ne with hlt | hgt
    · have hge : L.count hmax * hmax + hmax ≤ R.count hmax * hmax := by
        calc L.count hmax * hmax + hmax = (L.count hmax + 1) * hmax := by ring
          _ ≤ R.count hmax * hmax := Nat.mul_le_mul_right hmax hlt
      have h2m : 2 * hmax ≤ 6 * (Q * y) := by omega
      have e1 : 6 * (Q * y) = 2 * ((3 * Q) * y) := by ring
      have e2 : 2 * (6 * w * Q * hi w m0) = 2 * ((3 * Q) * (2 * w * hi w m0)) := by ring
      have h1 : (3 * Q) * (2 * w * hi w m0) < (3 * Q) * y := by omega
      exact Nat.lt_of_mul_lt_mul_left h1
    · exfalso
      have hge : R.count hmax * hmax + hmax ≤ L.count hmax * hmax := by
        calc R.count hmax * hmax + hmax = (R.count hmax + 1) * hmax := by ring
          _ ≤ L.count hmax * hmax := Nat.mul_le_mul_right hmax hgt
      omega
  · exfalso
    have hcnt : ∀ h ∈ Heads, L.count h = R.count h := by
      intro h hhH
      by_contra hne
      apply hD
      refine ⟨h, mem_filter.mpr ⟨mem_union.mpr ?_, hhH, hne⟩⟩
      by_cases hcL : 0 < L.count h
      · exact Or.inl (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hcL))
      · have hcR : 0 < R.count h := by omega
        exact Or.inr (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hcR))
    have hHeq : L.filter (· ∈ Heads) = R.filter (· ∈ Heads) := by
      ext x
      simp only [Multiset.count_filter]
      split_ifs with hx
      · exact hcnt x hx
      · rfl
    have eL := congrArg Multiset.sum (Multiset.filter_add_not (· ∈ Heads) L)
    have eR := congrArg Multiset.sum (Multiset.filter_add_not (· ∈ Heads) R)
    rw [Multiset.sum_add] at eL eR
    rw [hHeq] at eL
    have hRle : (R.filter (· ∉ Heads)).sum ≤ 2 * v := by
      calc (R.filter (· ∉ Heads)).sum
          ≤ (R.filter (· ∉ Heads)).card • v := Multiset.sum_le_card_nsmul _ _ fun x hx => by
            obtain ⟨hxR, hxH⟩ := Multiset.mem_filter.mp hx
            exact hB x (mem_coe.mp ((hR x hxR).resolve_right fun h => hxH (mem_coe.mp h)))
        _ ≤ 2 * v := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hRn
    omega

end Erdos881Low.Five

end
