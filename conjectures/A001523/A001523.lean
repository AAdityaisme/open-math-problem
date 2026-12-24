-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

namespace A001523

/-- A unimodal (stack) composition: weakly increasing up to some point, weakly decreasing after. -/
def Unimodal (l : List ℕ) : Prop :=
  ∃ k ≤ l.length, (l.take k).Pairwise (· ≤ ·) ∧ (l.drop k).Pairwise (· ≥ ·)

instance (l : List ℕ) : Decidable (Unimodal l) := by unfold Unimodal; infer_instance

/-- Parts in odd positions weakly decrease and parts in even positions weakly decrease:
`l[i+2] ≤ l[i]` for every valid `i`. -/
def AltDec (l : List ℕ) : Prop :=
  ∀ i (h : i < l.length - 2), l[i + 2]'(by omega) ≤ l[i]'(by omega)

instance (l : List ℕ) : Decidable (AltDec l) := by unfold AltDec; infer_instance

/-- A001523(n): number of unimodal compositions (stacks) of n. -/
def a001523 (n : ℕ) : ℕ := (Finset.univ.filter fun c : Composition n => Unimodal c.blocks).card

/-- A342528(n): number of compositions of n whose alternating parts are weakly decreasing. -/
def a342528 (n : ℕ) : ℕ := (Finset.univ.filter fun c : Composition n => AltDec c.blocks).card

/-! ### A computable enumeration of compositions, used only to evaluate terms -/

def step : List ℕ → List (List ℕ)
  | [] => [[1]]
  | a :: t => [1 :: a :: t, (a + 1) :: t]

def comps : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (comps n).flatMap step

def pred : List ℕ → List ℕ
  | [] => []
  | x :: t => if x = 1 then t else (x - 1) :: t

lemma pred_step {l z : List ℕ} (hl : ∀ x ∈ l, 0 < x) (hz : z ∈ step l) : pred z = l := by
  rcases l with _ | ⟨a, t⟩
  · simp [step] at hz; subst hz; rfl
  · have ha := hl a (by simp)
    simp [step] at hz
    rcases hz with rfl | rfl
    · simp [pred]
    · simp [pred]; omega

lemma mem_comps {n : ℕ} {l : List ℕ} : l ∈ comps n ↔ (∀ x ∈ l, 0 < x) ∧ l.sum = n := by
  induction n generalizing l with
  | zero =>
    simp only [comps, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hp, hs⟩
      rcases l with _ | ⟨a, t⟩
      · rfl
      · have := hp a (by simp); simp at hs; omega
  | succ n ih =>
    simp only [comps, List.mem_flatMap]
    constructor
    · rintro ⟨l', hl', hz⟩
      obtain ⟨hp, hs⟩ := ih.1 hl'
      rcases l' with _ | ⟨a, t⟩
      · simp [step] at hz; subst hz; simp at hs ⊢; omega
      · simp [step] at hz
        rcases hz with rfl | rfl
        · refine ⟨?_, ?_⟩
          · intro x hx; simp at hx; rcases hx with rfl | hx
            · omega
            · exact hp x (by simp [hx])
          · simp at hs ⊢; omega
        · refine ⟨?_, ?_⟩
          · intro x hx; simp at hx; rcases hx with rfl | hx
            · omega
            · exact hp x (by simp [hx])
          · simp at hs ⊢; omega
    · rintro ⟨hp, hs⟩
      rcases l with _ | ⟨a, t⟩
      · simp at hs
      · have ha := hp a (by simp)
        have ht : ∀ x ∈ t, 0 < x := fun x hx => hp x (by simp [hx])
        simp at hs
        by_cases h1 : a = 1
        · subst h1
          refine ⟨t, ih.2 ⟨ht, by omega⟩, ?_⟩
          rcases t with _ | ⟨b, t'⟩ <;> simp [step]
        · refine ⟨(a - 1) :: t, ih.2 ⟨?_, ?_⟩, ?_⟩
          · intro x hx; simp at hx; rcases hx with rfl | hx
            · omega
            · exact ht x hx
          · simp; omega
          · simp [step]; omega

lemma nodup_comps (n : ℕ) : (comps n).Nodup := by
  induction n with
  | zero => simp [comps]
  | succ n ih =>
    rw [comps, List.nodup_flatMap]
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases l with _ | ⟨a, t⟩
      · simp [step]
      · simp [step]
    · refine ih.imp_of_mem (fun {l l'} hl hl' hne => ?_)
      rw [Function.onFun, List.disjoint_left]
      intro z hz hz'
      exact hne ((pred_step (mem_comps.1 hl).1 hz).symm.trans (pred_step (mem_comps.1 hl').1 hz'))

lemma card_eq_length (n : ℕ) (P : List ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun c : Composition n => P c.blocks).card = ((comps n).filter P).length := by
  rw [← List.toFinset_card_of_nodup ((nodup_comps n).filter _)]
  refine Finset.card_bij (fun c _ => c.blocks) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨mem_comps.2 ⟨fun x hx => c.blocks_pos hx, c.blocks_sum⟩, hc⟩
  · intro c _ c' _ h; exact Composition.ext h
  · intro l hl
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hl
    obtain ⟨hp, hs⟩ := mem_comps.1 hl.1
    have hP := hl.2
    exact ⟨⟨l, fun {i} hi => hp i hi, hs⟩, by simpa using hP, rfl⟩

lemma card_eq_ncard (n : ℕ) (P : List ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun c : Composition n => P c.blocks).card =
      {l : List ℕ | (∀ x ∈ l, 0 < x) ∧ l.sum = n ∧ P l}.ncard := by
  rw [card_eq_length, ← List.toFinset_card_of_nodup ((nodup_comps n).filter _),
    ← Set.ncard_coe_finset]
  congr 1
  ext l
  simp [mem_comps, and_assoc]

example : a001523 0 = 1 := by rw [a001523, card_eq_length]; decide
set_option maxRecDepth 100000 in
example : a001523 9 = 130 := by rw [a001523, card_eq_length]; decide +kernel
set_option maxRecDepth 100000 in
example : a342528 9 = 79 := by rw [a342528, card_eq_length]; decide +kernel

/-! ### Pairs of partitions -/

/-- A partition written as a weakly decreasing list of positive parts. -/
def IsPart (l : List ℕ) : Prop := l.Pairwise (· ≥ ·) ∧ ∀ x ∈ l, 0 < x

/-- Pairs of partitions with total size `m`. -/
def S (m : ℕ) : Set (List ℕ × List ℕ) :=
  {p | IsPart p.1 ∧ IsPart p.2 ∧ p.1.sum + p.2.sum = m}

lemma le_headD {b : List ℕ} (hb : b.Pairwise (· ≥ ·)) {x : ℕ} (hx : x ∈ b) : x ≤ b.headD 0 := by
  rcases b with _ | ⟨y, t⟩
  · simp at hx
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · exact (List.pairwise_cons.1 hb).1 x hx

lemma headD_tail_le {b : List ℕ} (hb : b.Pairwise (· ≥ ·)) : b.tail.headD 0 ≤ b.headD 0 := by
  rcases b with _ | ⟨y, t⟩
  · simp
  · rcases t with _ | ⟨z, t⟩
    · simp
    · exact (List.pairwise_cons.1 hb).1 z (by simp)

lemma headD_pos {b : List ℕ} (hb : ∀ x ∈ b, 0 < x) (hne : b ≠ []) : 0 < b.headD 0 := by
  rcases b with _ | ⟨y, t⟩
  · exact absurd rfl hne
  · exact hb y (by simp)

/-- Uniqueness of the split of a stack. -/
lemma split_unique {a b b' c a' : List ℕ} (hb' : b'.Pairwise (· ≥ ·))
    (h1 : b'.reverse = b.reverse ++ c) (h2 : a = c ++ a') (hlt : a.headD 0 < b.headD 0) :
    c = [] := by
  rcases c with _ | ⟨z, c⟩
  · rfl
  exfalso
  rcases b with _ | ⟨y, b0⟩
  · simp at hlt
  have hr : b'.reverse.Pairwise (· ≤ ·) := List.pairwise_reverse.2 hb'
  rw [h1, List.pairwise_append] at hr
  have := hr.2.2 y (by simp) z (by simp)
  subst h2
  simp at hlt
  omega

/-- Step 1: stacks of `n ≥ 1` are pairs `(a, b)` of partitions with `max a < max b`,
via `(a, b) ↦ reverse b ++ a`. -/
lemma stacks_eq_pairs {n : ℕ} (hn : 1 ≤ n) :
    {p ∈ S n | p.1.headD 0 < p.2.headD 0}.ncard =
      {l : List ℕ | (∀ x ∈ l, 0 < x) ∧ l.sum = n ∧ Unimodal l}.ncard := by
  refine Set.ncard_congr (fun p _ => p.2.reverse ++ p.1) ?_ ?_ ?_
  · rintro ⟨a, b⟩ ⟨⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hs⟩, hlt⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_reverse] at hx
      rcases hx with hx | hx
      · exact hb' x hx
      · exact ha' x hx
    · simp only [List.sum_append, List.sum_reverse]; simp at hs; omega
    · refine ⟨b.length, by simp, ?_, ?_⟩
      · rw [List.take_left' (by simp)]
        exact List.pairwise_reverse.2 hb
      · rw [List.drop_left' (by simp)]
        exact ha
  · rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨⟨_, ⟨hb, _⟩, _⟩, hlt⟩ ⟨⟨_, ⟨hb2, _⟩, _⟩, hlt'⟩ h
    simp only at h hlt hlt' ⊢
    rcases List.append_eq_append_iff.1 h with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
    · obtain rfl := split_unique hb2 h1 h2 hlt
      simp at h1 h2
      rw [h1, h2]
    · obtain rfl := split_unique hb h1 h2 hlt'
      simp at h1 h2
      rw [h1, h2]
  · rintro l ⟨hp, hs, hu⟩
    classical
    let P : ℕ → Prop := fun k => (l.take k).Pairwise (· ≤ ·) ∧ (l.drop k).Pairwise (· ≥ ·)
    obtain ⟨k0, hk0, hP0⟩ := hu
    set k := Nat.findGreatest P l.length with hk
    have hPk : P k := Nat.findGreatest_spec (P := P) hk0 hP0
    have hkle : k ≤ l.length := Nat.findGreatest_le _
    have hmax : ¬ P (k + 1) ∨ l.length < k + 1 := by
      by_cases h : k + 1 ≤ l.length
      · exact Or.inl (Nat.findGreatest_is_greatest (by omega) h)
      · exact Or.inr (by omega)
    have hl : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
    refine ⟨(l.drop k, (l.take k).reverse), ⟨⟨⟨hPk.2, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact fun x hx => hp x (List.mem_of_mem_drop hx)
    · exact List.pairwise_reverse.2 hPk.1
    · intro x hx
      exact hp x (List.mem_of_mem_take (List.mem_reverse.1 hx))
    · simp only [List.sum_reverse]
      rw [← hs, add_comm, ← List.sum_append, List.take_append_drop]
    · simp only
      have hbdesc : ((l.take k).reverse).Pairwise (· ≥ ·) := List.pairwise_reverse.2 hPk.1
      rcases hd : l.drop k with _ | ⟨z, a'⟩
      · have hne : (l.take k).reverse ≠ [] := by
          intro h0
          simp only [List.reverse_eq_nil_iff] at h0
          rw [h0, hd] at hl
          simp at hl
          subst hl
          simp at hs
          omega
        simpa using headD_pos (fun x hx => hp x (List.mem_of_mem_take (List.mem_reverse.1 hx))) hne
      · by_contra hge
        push Not at hge
        simp only [List.headD_cons] at hge
        have hz : l[k]? = some z := by
          rw [← List.head?_drop, hd]; rfl
        have hP1 : P (k + 1) := by
          constructor
          · rw [List.take_add_one, hz]
            simp only [Option.toList_some]
            rw [List.pairwise_append]
            refine ⟨hPk.1, by simp, ?_⟩
            intro x hx y hy
            simp at hy
            subst hy
            exact (le_headD hbdesc (List.mem_reverse.2 hx)).trans hge
          · rw [List.drop_add_one_eq_tail_drop, hd]
            have := hPk.2
            rw [hd] at this
            exact (List.pairwise_cons.1 this).2
        rcases hmax with h | h
        · exact h hP1
        · have : k < l.length := by
            by_contra hc
            rw [List.drop_eq_nil_of_le (by omega)] at hd
            simp at hd
          omega
    · simp

lemma eq_nil_of_headD {b : List ℕ} (hb : ∀ x ∈ b, 0 < x) (h0 : b.headD 0 = 0) : b = [] := by
  rcases b with _ | ⟨y, t⟩
  · rfl
  · have := hb y (by simp); simp at h0; omega

lemma sum_eq_headD_add {b : List ℕ} : b.sum = b.headD 0 + b.tail.sum := by
  rcases b with _ | ⟨y, t⟩ <;> simp

/-- Step 2: pairs of total `m + 1` with `max a < max b` correspond to pairs of total `m` with
`max λ ≤ max μ + 1`, via `(λ, μ) ↦ (tail μ, (max μ + 1) :: λ)`. -/
lemma shift (m : ℕ) :
    {p ∈ S m | p.1.headD 0 ≤ p.2.headD 0 + 1}.ncard =
      {p ∈ S (m + 1) | p.1.headD 0 < p.2.headD 0}.ncard := by
  refine Set.ncard_congr (fun p _ => (p.2.tail, (p.2.headD 0 + 1) :: p.1)) ?_ ?_ ?_
  · rintro ⟨l, u⟩ ⟨⟨⟨hl, hl'⟩, ⟨hu, hu'⟩, hs⟩, hle⟩
    dsimp only at hs hle ⊢
    refine ⟨⟨⟨hu.sublist (List.tail_sublist _), fun x hx => hu' x (List.mem_of_mem_tail hx)⟩,
      ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · refine List.pairwise_cons.2 ⟨fun x hx => ?_, hl⟩
      exact (le_headD hl hx).trans hle
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact hl' x hx
    · simp only [List.sum_cons]
      have := (sum_eq_headD_add (b := u))
      omega
    · show u.tail.headD 0 < u.headD 0 + 1
      have := headD_tail_le hu
      dsimp only at this
      omega
  · rintro ⟨l, u⟩ ⟨l', u'⟩ ⟨⟨_, ⟨_, hu'⟩, _⟩, _⟩ ⟨⟨_, ⟨_, hu2'⟩, _⟩, _⟩ h
    simp only [Prod.mk.injEq, List.cons.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hh : u.headD 0 = u'.headD 0 := by omega
    simp only [Prod.mk.injEq]
    refine ⟨h3, ?_⟩
    rcases u with _ | ⟨y, t⟩ <;> rcases u' with _ | ⟨y', t'⟩
    · rfl
    · exact absurd (eq_nil_of_headD hu2' hh.symm) (by simp)
    · exact absurd (eq_nil_of_headD hu' hh) (by simp)
    · simp at hh h1; rw [hh, h1]
  · rintro ⟨a, b⟩ ⟨⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hs⟩, hlt⟩
    dsimp only at hs hlt
    rcases b with _ | ⟨y, t⟩
    · simp at hlt
    simp only [List.headD_cons] at hlt
    have hy := hb' y (by simp)
    have ht : ∀ x ∈ t, x ≤ y := fun x hx => (List.pairwise_cons.1 hb).1 x hx
    by_cases hy1 : y = 1
    · subst hy1
      have ha0 : a = [] := eq_nil_of_headD ha' (by omega)
      subst ha0
      refine ⟨(t, []), ⟨⟨⟨(List.pairwise_cons.1 hb).2, fun x hx => hb' x (by simp [hx])⟩,
        ⟨by simp, by simp⟩, ?_⟩, ?_⟩, ?_⟩
      · simp at hs ⊢; omega
      · simp only [List.headD_nil]
        rcases t with _ | ⟨z, t⟩
        · simp
        · simpa using ht z (by simp)
      · simp
    · refine ⟨(t, (y - 1) :: a), ⟨⟨⟨(List.pairwise_cons.1 hb).2, fun x hx => hb' x (by simp [hx])⟩,
        ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact List.pairwise_cons.2 ⟨fun x hx => by have := le_headD ha hx; dsimp only at this; omega, ha⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact ha' x hx
      · simp at hs ⊢; omega
      · simp only [List.headD_cons]
        rcases t with _ | ⟨z, t⟩
        · simp
        · have := ht z (by simp); simp; omega
      · simp only [List.tail_cons, List.headD_cons, Prod.mk.injEq, List.cons.injEq, and_true,
          true_and]
        omega

/-! ### Conjugation, via Mathlib's transpose of Young diagrams -/

lemma rowLens_headD (μ : YoungDiagram) : μ.rowLens.headD 0 = μ.rowLen 0 := by
  rcases h : μ.colLen 0 with _ | k
  · have hr : μ.rowLens = [] := by simp [YoungDiagram.rowLens, h]
    rw [hr]
    by_contra hne
    have : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.2 (by simp at hne ⊢; omega)
    rw [YoungDiagram.mem_iff_lt_colLen, h] at this
    omega
  · simp [YoungDiagram.rowLens, h, List.range_succ_eq_map]

/-- Conjugate of a partition given as a weakly decreasing list. -/
noncomputable def cj (l : List ℕ) : List ℕ :=
  if h : l.Pairwise (· ≥ ·) then (YoungDiagram.ofRowLens l h.sortedGE).transpose.rowLens else []

lemma cj_spec {l : List ℕ} (hl : IsPart l) :
    IsPart (cj l) ∧ (cj l).sum = l.sum ∧ (cj l).length = l.headD 0 ∧
      (cj l).headD 0 = l.length ∧ cj (cj l) = l := by
  set μ := YoungDiagram.ofRowLens l hl.1.sortedGE
  have hμ : μ.rowLens = l := YoungDiagram.rowLens_ofRowLens_eq_self hl.2
  have hc : cj l = μ.transpose.rowLens := by simp [cj, hl.1, μ]
  have hpart : IsPart (cj l) := by
    rw [hc]
    exact ⟨μ.transpose.rowLens_sorted.pairwise, μ.transpose.pos_of_mem_rowLens⟩
  refine ⟨hpart, ?_, ?_, ?_, ?_⟩
  · rw [hc, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_transpose, ← hμ,
      YoungDiagram.sum_rowLens_eq_card]
  · rw [hc, YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose, ← rowLens_headD, hμ]
  · rw [hc, rowLens_headD, YoungDiagram.rowLen_transpose, ← YoungDiagram.length_rowLens, hμ]
  · have h2 : YoungDiagram.ofRowLens (cj l) hpart.1.sortedGE = μ.transpose := by
      simp only [hc]
      exact YoungDiagram.ofRowLens_to_rowLens_eq_self
    have h3 : cj (cj l) = (YoungDiagram.ofRowLens (cj l) hpart.1.sortedGE).transpose.rowLens := by
      rw [cj, dite_eq_left_of_eq_true (eq_true hpart.1)]
    rw [h3, h2, YoungDiagram.transpose_transpose, hμ]

/-- Step 3: conjugating both partitions turns a condition on maxima into one on lengths. -/
lemma conj_pairs (m : ℕ) :
    {p ∈ S m | p.2.headD 0 ≤ p.1.headD 0 ∧ p.1.headD 0 ≤ p.2.headD 0 + 1}.ncard =
      {p ∈ S m | p.2.length ≤ p.1.length ∧ p.1.length ≤ p.2.length + 1}.ncard := by
  refine Set.ncard_congr (fun p _ => (cj p.1, cj p.2)) ?_ ?_ ?_
  · rintro ⟨l, u⟩ ⟨⟨hl, hu, hs⟩, h⟩
    dsimp only at hl hu hs h ⊢
    obtain ⟨hl1, hl2, hl3, -, -⟩ := cj_spec hl
    obtain ⟨hu1, hu2, hu3, -, -⟩ := cj_spec hu
    refine ⟨⟨hl1, hu1, ?_⟩, ?_⟩ <;> dsimp only <;> omega
  · rintro ⟨l, u⟩ ⟨l', u'⟩ ⟨⟨hl, hu, -⟩, -⟩ ⟨⟨hl', hu', -⟩, -⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    have e1 := (cj_spec hl).2.2.2.2
    have e2 := (cj_spec hu).2.2.2.2
    have e3 := (cj_spec hl').2.2.2.2
    have e4 := (cj_spec hu').2.2.2.2
    dsimp only at e1 e2 e3 e4
    exact ⟨by rw [← e1, ← e3, h.1], by rw [← e2, ← e4, h.2]⟩
  · rintro ⟨l, u⟩ ⟨⟨hl, hu, hs⟩, h⟩
    dsimp only at hl hu hs h
    obtain ⟨hl1, hl2, -, hl4, hl5⟩ := cj_spec hl
    obtain ⟨hu1, hu2, -, hu4, hu5⟩ := cj_spec hu
    have hl3 := (cj_spec hl1).2.2.1
    have hu3 := (cj_spec hu1).2.2.1
    refine ⟨(cj l, cj u), ⟨⟨hl1, hu1, by dsimp only; omega⟩, by dsimp only; omega⟩, ?_⟩
    simp [hl5, hu5]

/-! ### Interleaving -/

/-- Riffle two lists: `x₁ y₁ x₂ y₂ …`. -/
def inter : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => x :: y :: inter xs ys
  | [], ys => ys
  | xs, [] => xs

/-- Split a list into its odd-position and even-position parts. -/
def unz : List ℕ → List ℕ × List ℕ
  | x :: y :: t => (x :: (unz t).1, y :: (unz t).2)
  | [x] => ([x], [])
  | [] => ([], [])

lemma inter_perm : ∀ (a b : List ℕ), (inter a b).Perm (a ++ b)
  | x :: xs, y :: ys => by
    simp only [inter, List.cons_append]
    exact List.Perm.cons x (((inter_perm xs ys).cons y).trans List.perm_middle.symm)
  | [], ys => by simp [inter]
  | x :: xs, [] => by simp [inter]

lemma inter_unz : ∀ l : List ℕ, inter (unz l).1 (unz l).2 = l
  | x :: y :: t => by simp [unz, inter, inter_unz t]
  | [x] => by simp [unz, inter]
  | [] => by simp [unz, inter]

lemma unz_len : ∀ l : List ℕ,
    (unz l).2.length ≤ (unz l).1.length ∧ (unz l).1.length ≤ (unz l).2.length + 1
  | x :: y :: t => by have := unz_len t; simp [unz]; omega
  | [x] => by simp [unz]
  | [] => by simp [unz]

lemma unz_inter : ∀ a b : List ℕ, b.length ≤ a.length → a.length ≤ b.length + 1 →
    unz (inter a b) = (a, b)
  | x :: xs, y :: ys, h1, h2 => by
    simp at h1 h2
    simp [inter, unz, unz_inter xs ys (by omega) (by omega)]
  | [], [], _, _ => by simp [inter, unz]
  | [], _ :: _, h1, _ => by simp at h1
  | [x], [], _, _ => by simp [inter, unz]
  | _ :: _ :: _, [], _, h2 => by simp at h2

lemma altDec_cons_cons_cons {x y z : ℕ} {t : List ℕ} :
    AltDec (x :: y :: z :: t) ↔ z ≤ x ∧ AltDec (y :: z :: t) := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i hi => ?_⟩
    have := h (i + 1) (by simp at hi ⊢; omega)
    simpa using this
  · rintro ⟨hz, h⟩ i hi
    rcases i with _ | i
    · simpa using hz
    · have := h i (by simp at hi ⊢; omega)
      simpa using this

lemma altDec_short {l : List ℕ} (h : l.length ≤ 2) : AltDec l := fun i hi => by omega

lemma headD_unz1 : ∀ t : List ℕ, (unz t).1.headD 0 = t.headD 0
  | x :: y :: t => by simp [unz]
  | [x] => by simp [unz]
  | [] => by simp [unz]

lemma headD_unz2 : ∀ t : List ℕ, (unz t).2.headD 0 = t.tail.headD 0
  | x :: y :: t => by simp [unz]
  | [x] => by simp [unz]
  | [] => by simp [unz]

lemma pairwise_cons_of_headD {x : ℕ} {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (h : l.headD 0 ≤ x) :
    (x :: l).Pairwise (· ≥ ·) :=
  List.pairwise_cons.2 ⟨fun _ hz => (le_headD hl hz).trans h, hl⟩

lemma unz_sorted : ∀ l : List ℕ, AltDec l →
    (unz l).1.Pairwise (· ≥ ·) ∧ (unz l).2.Pairwise (· ≥ ·)
  | x :: y :: t, h => by
    have ht : AltDec t := by
      intro i hi
      have := h (i + 2) (by simp at hi ⊢; omega)
      simpa using this
    obtain ⟨h1, h2⟩ := unz_sorted t ht
    simp only [unz]
    refine ⟨pairwise_cons_of_headD h1 ?_, pairwise_cons_of_headD h2 ?_⟩
    · rw [headD_unz1]
      rcases t with _ | ⟨_, t⟩
      · simp
      · simpa using h 0 (by simp)
    · rw [headD_unz2]
      rcases t with _ | ⟨_, _ | ⟨w, t⟩⟩
      · simp
      · simp
      · simpa using h 1 (by simp)
  | [x], _ => by simp [unz]
  | [], _ => by simp [unz]

lemma headD_inter (a b : List ℕ) (h : b.length ≤ a.length) : (inter a b).headD 0 = a.headD 0 := by
  rcases a with _ | ⟨x, xs⟩ <;> rcases b with _ | ⟨y, ys⟩
  · simp [inter]
  · simp at h
  · simp [inter]
  · simp [inter]

lemma altDec_inter : ∀ a b : List ℕ, a.Pairwise (· ≥ ·) → b.Pairwise (· ≥ ·) →
    b.length ≤ a.length → a.length ≤ b.length + 1 → AltDec (inter a b)
  | x :: xs, y :: ys, ha, hb, h1, h2 => by
    simp at h1 h2
    have ih := altDec_inter xs ys (List.pairwise_cons.1 ha).2 (List.pairwise_cons.1 hb).2
      (by omega) (by omega)
    simp only [inter]
    rcases xs with _ | ⟨x', xs⟩
    · rcases ys with _ | ⟨y', ys⟩
      · exact altDec_short (by simp [inter])
      · simp at h1
    · rcases ys with _ | ⟨y', ys⟩
      · rcases xs with _ | ⟨x'', xs⟩
        · simp only [inter]
          rw [altDec_cons_cons_cons]
          exact ⟨(List.pairwise_cons.1 ha).1 x' (by simp), altDec_short (by simp)⟩
        · simp at h2
      · simp only [inter] at ih ⊢
        rw [altDec_cons_cons_cons, altDec_cons_cons_cons]
        exact ⟨(List.pairwise_cons.1 ha).1 x' (by simp), (List.pairwise_cons.1 hb).1 y' (by simp), ih⟩
  | [], [], _, _, _, _ => altDec_short (by simp [inter])
  | [], _ :: _, _, _, h1, _ => by simp at h1
  | [x], [], _, _, _, _ => altDec_short (by simp [inter])
  | _ :: _ :: _, [], _, _, _, h2 => by simp at h2

/-- Step 4: alternating-decreasing compositions are interleavings of two partitions. -/
lemma alt_eq_pairs (m : ℕ) :
    {p ∈ S m | p.2.length ≤ p.1.length ∧ p.1.length ≤ p.2.length + 1}.ncard =
      {l : List ℕ | (∀ x ∈ l, 0 < x) ∧ l.sum = m ∧ AltDec l}.ncard := by
  refine Set.ncard_congr (fun p _ => inter p.1 p.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ ⟨⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hs⟩, h1, h2⟩
    dsimp only at *
    have hp := inter_perm a b
    refine ⟨fun x hx => ?_, ?_, altDec_inter a b ha hb h1 h2⟩
    · rcases List.mem_append.1 (hp.subset hx) with hx | hx
      · exact ha' x hx
      · exact hb' x hx
    · rw [hp.sum_eq, List.sum_append, hs]
  · rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨-, h1, h2⟩ ⟨-, h1', h2'⟩ h
    dsimp only at *
    rw [← unz_inter a b h1 h2, ← unz_inter a' b' h1' h2', h]
  · rintro l ⟨hp, hs, h⟩
    have hperm : ((unz l).1 ++ (unz l).2).Perm l := by
      have := inter_perm (unz l).1 (unz l).2
      rw [inter_unz] at this
      exact this.symm
    obtain ⟨s1, s2⟩ := unz_sorted l h
    refine ⟨unz l, ⟨⟨⟨s1, fun x hx => hp x (hperm.subset (by simp [hx]))⟩,
      ⟨s2, fun x hx => hp x (hperm.subset (by simp [hx]))⟩, ?_⟩, unz_len l⟩, inter_unz l⟩
    rw [← List.sum_append, hperm.sum_eq, hs]

/-! ### Assembly -/

lemma S_finite (m : ℕ) : (S m).Finite := by
  refine Set.Finite.subset
    (((List.range (m + 1)).flatMap comps).toFinset ×ˢ ((List.range (m + 1)).flatMap comps).toFinset
      : Finset _).finite_toSet ?_
  rintro ⟨a, b⟩ ⟨⟨-, ha⟩, ⟨-, hb⟩, hs⟩
  dsimp only at ha hb hs
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, List.mem_toFinset,
    List.mem_flatMap, List.mem_range, mem_comps]
  exact ⟨⟨a.sum, by omega, ha, rfl⟩, ⟨b.sum, by omega, hb, rfl⟩⟩

/-- **Chaz Reid's conjecture (OEIS A001523, 2026-11-26).** For `n ≥ 2`,
`A001523(n) - A001523(n-1) = A342528(n-1)`, stated without subtraction. -/
theorem reid (n : ℕ) (hn : 2 ≤ n) : a001523 n = a001523 (n - 1) + a342528 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [a001523, a001523, a342528, card_eq_ncard, card_eq_ncard, card_eq_ncard,
    ← stacks_eq_pairs (by omega), ← stacks_eq_pairs (by omega), ← alt_eq_pairs, ← conj_pairs,
    ← shift]
  have hsplit : {p ∈ S m | p.1.headD 0 ≤ p.2.headD 0 + 1} =
      {p ∈ S m | p.1.headD 0 < p.2.headD 0} ∪
        {p ∈ S m | p.2.headD 0 ≤ p.1.headD 0 ∧ p.1.headD 0 ≤ p.2.headD 0 + 1} := by
    ext p
    constructor
    · rintro ⟨hp, h⟩
      by_cases h' : p.1.headD 0 < p.2.headD 0
      · exact Or.inl ⟨hp, h'⟩
      · exact Or.inr ⟨hp, by omega, h⟩
    · rintro (⟨hp, h⟩ | ⟨hp, -, h⟩)
      · exact ⟨hp, by omega⟩
      · exact ⟨hp, h⟩
  have hdisj : Disjoint {p ∈ S m | p.1.headD 0 < p.2.headD 0}
      {p ∈ S m | p.2.headD 0 ≤ p.1.headD 0 ∧ p.1.headD 0 ≤ p.2.headD 0 + 1} := by
    rw [Set.disjoint_left]
    rintro p ⟨-, h1⟩ ⟨-, h2, -⟩
    omega
  rw [hsplit, Set.ncard_union_eq hdisj ((S_finite m).subset (fun p hp => hp.1))
    ((S_finite m).subset (fun p hp => hp.1))]

/-- The conjecture as stated in OEIS, with natural-number subtraction. -/
theorem reid' (n : ℕ) (hn : 2 ≤ n) : a001523 n - a001523 (n - 1) = a342528 (n - 1) := by
  rw [reid n hn]; omega

#print axioms reid'
end A001523
