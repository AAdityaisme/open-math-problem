-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
OEIS A268696 (David Seelmann, 2016) and A329981 (Remy Sigrist, 2019).

A268696: "a(1)=1; thereafter a(n+1) = floor(m/2), where m = number of occurrences of a(n) in
[a(1),...,a(n)]."
  Seelmann: "It appears that a(n) <= ceiling(sqrt(n))."
  Sloane: "it appears that a(n) <= floor(sqrt(n)) except when n belongs to the sequence
  S := [99, 120, 142, 167, 193, 222, 252, 285, 319, ...], which has second differences
  1,3,1,3,1,3,... and is the sequence {99; A035608(k)+21*k+120, k>=0}. For these values of n it
  appears that a(n) = ceiling(sqrt(n))." "The zeros occur at positions [2, 3, 8, 13, 19, 28, 38,
  51, 65, 82, 100, 121, ...], which apart from the initial terms appears to be S+1."

A329981: "a(1) = 0, and for n > 0, a(n+1) = floor(k / 3) where k is the number of terms equal to
a(n) among the first n terms."
  Sigrist: "The second difference of the positions of the zeros in the sequence appears to be
  eventually 6-periodic."

Index 0 of every sequence is a junk value.
-/
import Mathlib

namespace SelfCountFloor

open Finset

/-- `x 1 = init`, and `x (n+1) = floor(m/d)` where `m` is the number of occurrences of `x n`
among `x 1, ..., x n`; see `selfCount_succ` for the recursion in this literal form. -/
def selfCount (init d : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => init
  | n + 2 => (univ.filter fun j : Fin (n + 1) =>
      selfCount init d (j + 1) = selfCount init d (n + 1)).card / d
decreasing_by all_goals omega

/-- OEIS A268696. -/
def A268696 : ℕ → ℕ := selfCount 1 2

/-- OEIS A329981. -/
def A329981 : ℕ → ℕ := selfCount 0 3

/-- Number of occurrences of `v` in `[x 1, ..., x n]`. -/
def occ (x : ℕ → ℕ) (n v : ℕ) : ℕ := #{j ∈ Icc 1 n | x j = v}

lemma selfCount_succ (init d n : ℕ) (hn : 1 ≤ n) :
    selfCount init d (n + 1) = occ (selfCount init d) n (selfCount init d n) / d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [selfCount, occ]
  congr 1
  refine Finset.card_bij (fun j _ => (j : ℕ) + 1) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_univ, true_and, mem_Icc] at hj ⊢
    exact ⟨⟨by omega, by omega⟩, hj⟩
  · intro i _ j _ h
    exact Fin.ext (by simpa using h)
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj
    refine ⟨⟨j - 1, by omega⟩, ?_, by simp only; omega⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [Nat.sub_add_cancel hj.1.1]; exact hj.2

/-- The definition of A268696 as printed. -/
theorem A268696_def : A268696 1 = 1 ∧ ∀ n, 1 ≤ n →
    A268696 (n + 1) = #{j ∈ Icc 1 n | A268696 j = A268696 n} / 2 :=
  ⟨by rw [A268696, selfCount], fun n hn => selfCount_succ 1 2 n hn⟩

/-- The definition of A329981 as printed. -/
theorem A329981_def : A329981 1 = 0 ∧ ∀ n, 1 ≤ n →
    A329981 (n + 1) = #{j ∈ Icc 1 n | A329981 j = A329981 n} / 3 :=
  ⟨by rw [A329981, selfCount], fun n hn => selfCount_succ 0 3 n hn⟩

lemma occ_succ (x : ℕ → ℕ) (n v : ℕ) :
    occ x (n + 1) v = occ x n v + if v = x (n + 1) then 1 else 0 := by
  rw [occ, occ, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), filter_insert]
  by_cases h : x (n + 1) = v
  · rw [ite_eq_left h, ite_eq_left h.symm, card_insert_of_notMem (by simp)]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), add_zero]

/-- State after `n` terms: the current term is `A` and `C v` counts the occurrences of `v`. -/
def St (init d n A : ℕ) (C : ℕ → ℕ) : Prop :=
  selfCount init d n = A ∧ ∀ v, occ (selfCount init d) n v = C v

lemma St.step {init d n A : ℕ} {C : ℕ → ℕ} (h : St init d n A C) (hn : 1 ≤ n) (B : ℕ)
    (hB : C A / d = B) : St init d (n + 1) B (fun v => C v + if v = B then 1 else 0) := by
  have e : selfCount init d (n + 1) = B := by rw [selfCount_succ _ _ _ hn, h.1, h.2, hB]
  exact ⟨e, fun v => by rw [occ_succ, h.2, e]⟩

lemma St.congr {init d n A : ℕ} {C C' : ℕ → ℕ} (h : St init d n A C) (e : ∀ v, C v = C' v) :
    St init d n A C' := ⟨h.1, fun v => (h.2 v).trans (e v)⟩

/-- Reversed prefix `[x (n+1), ..., x 1]`, computable by the kernel. -/
def run (init d : ℕ) : ℕ → List ℕ
  | 0 => [init]
  | n + 1 => ((run init d n).count ((run init d n).headD 0) / d) :: run init d n

lemma run_spec (init d n : ℕ) : (run init d n).headD 0 = selfCount init d (n + 1) ∧
    ∀ v, (run init d n).count v = occ (selfCount init d) (n + 1) v := by
  induction n with
  | zero =>
    have e : selfCount init d 1 = init := by rw [selfCount]
    refine ⟨by rw [e]; rfl, fun v => ?_⟩
    rw [occ_succ, zero_add, e]
    by_cases h : v = init
    · subst h; simp [run, occ]
    · simp [run, occ, h, Ne.symm h]
  | succ n ih =>
    have e : (run init d n).count ((run init d n).headD 0) / d = selfCount init d (n + 2) := by
      rw [ih.2, ih.1, ← selfCount_succ _ _ _ (by omega)]
    refine ⟨by rw [← e]; rfl, fun v => ?_⟩
    rw [occ_succ, ← ih.2, ← e, run, List.count_cons]
    congr 1
    simp only [beq_iff_eq]
    exact if_congr eq_comm rfl rfl

lemma run_St (init d n A M : ℕ) (C : ℕ → ℕ) (h1 : (run init d n).headD 0 = A)
    (h2 : ∀ x ∈ run init d n, x < M) (h3 : ∀ v < M, (run init d n).count v = C v)
    (h4 : ∀ v, M ≤ v → C v = 0) : St init d (n + 1) A C := by
  refine ⟨(run_spec init d n).1.symm.trans h1, fun v => ?_⟩
  rw [← (run_spec init d n).2]
  rcases lt_or_ge v M with h | h
  · exact h3 v h
  · rw [h4 v h, List.count_eq_zero]
    exact fun hv => absurd (h2 v hv) (by omega)

/-- Positions of a predicate listed by an increasing function with no gaps are its `Nat.nth`. -/
lemma nth_eq_of_gaps (p : ℕ → Prop) (z : ℕ → ℕ) (h0 : ∀ n < z 0, ¬ p n) (hz : ∀ N, p (z N))
    (hlt : ∀ N, z N < z (N + 1)) (hgap : ∀ N n, z N < n → n < z (N + 1) → ¬ p n) :
    (∀ n, p n ↔ ∃ N, n = z N) ∧ Nat.nth p = z := by
  have hs : StrictMono z := strictMono_nat_of_lt_succ hlt
  have hr : ∀ n, p n ↔ ∃ N, n = z N := by
    refine fun n => ⟨fun hn => ?_, fun ⟨N, e⟩ => e ▸ hz N⟩
    have key : ∀ N, n < z N → ∃ N, n = z N := by
      intro N
      induction N with
      | zero => exact fun h => absurd hn (h0 n h)
      | succ N ih =>
        intro h
        rcases lt_trichotomy n (z N) with h' | h' | h'
        · exact ih h'
        · exact ⟨N, h'⟩
        · exact absurd hn (hgap N n h' h)
    exact key (n + 1) (lt_of_lt_of_le (Nat.lt_succ_self n) (hs.id_le _))
  refine ⟨hr, ?_⟩
  have hset : Set.ofPred p = Set.range z := by
    ext n; exact (hr n).trans ⟨fun ⟨N, e⟩ => ⟨N, e.symm⟩, fun ⟨N, e⟩ => ⟨N, e.symm⟩⟩
  have hinf : (Set.ofPred p).Infinite := hset ▸ Set.infinite_range_of_injective hs.injective
  refine (StrictMono.range_inj_of_wellFoundedLT (Nat.nth_strictMono hinf) hs).1 ?_
  rw [Nat.range_nth_of_infinite hinf, hset]

/-! ### A268696 -/

/-- Occurrence counts just before the zero that follows exactly `N` earlier zeros. -/
def C2 (N v : ℕ) : ℕ :=
  if v = 0 then N else if v = 1 then 2 * N else if 2 * v < N then 2 * (N - v)
  else if v + 1 < N then 2 * (N - v) - 1 else if v + 1 = N then 2 else if v = N then 1 else 0

/-- Counts at that zero (included). -/
def Z2 (N v : ℕ) : ℕ := C2 N v + if v = 0 then 1 else 0

/-- Mid-sweep counts, `N = 2m`. -/
def E2 (m l h v : ℕ) : ℕ :=
  C2 (2 * m) v + if v = 0 then 1 else if v = m then 3 else if l ≤ v ∧ v ≤ h then 2 else 0

/-- Mid-sweep counts, `N = 2m+1`. -/
def O2 (m l h v : ℕ) : ℕ :=
  C2 (2 * m + 1) v + if v = 0 then 1 else if l ≤ v ∧ v ≤ h then 2 else 0

/-- Evaluate the piecewise-linear counts by cases. -/
local macro "cnt2" : tactic => `(tactic|
  (simp only [E2, O2, Z2, C2, reduceIte] <;> (try split_ifs) <;> first | contradiction | omega))

lemma block_even (m l h n : ℕ) (hl : 2 ≤ l) (hlh : l + 1 + h = 2 * m) (hle : l + 1 ≤ m)
    (hn : 1 ≤ n) (H : St 1 2 n (l + 1) (E2 m (l + 1) h)) :
    St 1 2 (n + 4) l (E2 m l (h + 1)) ∧
      ∀ i, n < i → i ≤ n + 4 → 1 ≤ selfCount 1 2 i ∧ selfCount 1 2 i ≤ h + 1 := by
  have h1 := H.step hn (h + 1) (by cnt2)
  have h2 := h1.step (by omega) l (by cnt2)
  have h3 := h2.step (by omega) (h + 1) (by cnt2)
  have h4 := h3.step (by omega) l (by cnt2)
  refine ⟨h4.congr fun v => by cnt2, fun i hi1 hi2 => ?_⟩
  obtain rfl | rfl | rfl | rfl : i = n + 1 ∨ i = n + 1 + 1 ∨ i = n + 1 + 1 + 1 ∨
      i = n + 1 + 1 + 1 + 1 := by omega
  · rw [h1.1]; omega
  · rw [h2.1]; omega
  · rw [h3.1]; omega
  · rw [h4.1]; omega

lemma block_odd (m l h n : ℕ) (hl : 2 ≤ l) (hlh : l + h = 2 * m) (hle : l + 1 ≤ m)
    (hn : 1 ≤ n) (H : St 1 2 n (l + 1) (O2 m (l + 1) h)) :
    St 1 2 (n + 4) l (O2 m l (h + 1)) ∧
      ∀ i, n < i → i ≤ n + 4 → 1 ≤ selfCount 1 2 i ∧ selfCount 1 2 i ≤ h + 1 := by
  have h1 := H.step hn (h + 1) (by cnt2)
  have h2 := h1.step (by omega) l (by cnt2)
  have h3 := h2.step (by omega) (h + 1) (by cnt2)
  have h4 := h3.step (by omega) l (by cnt2)
  refine ⟨h4.congr fun v => by cnt2, fun i hi1 hi2 => ?_⟩
  obtain rfl | rfl | rfl | rfl : i = n + 1 ∨ i = n + 1 + 1 ∨ i = n + 1 + 1 + 1 ∨
      i = n + 1 + 1 + 1 + 1 := by omega
  · rw [h1.1]; omega
  · rw [h2.1]; omega
  · rw [h3.1]; omega
  · rw [h4.1]; omega

/-- What is known about the terms strictly between consecutive zeros at `P` and `Q`. -/
def Mid2 (N P Q : ℕ) : Prop := ∀ i, P < i → i < Q → 1 ≤ selfCount 1 2 i ∧
  ((selfCount 1 2 i + 1 ≤ N ∧ i + 1 ≠ Q) ∨ (selfCount 1 2 i = N ∧ i + 3 = Q) ∨
    (selfCount 1 2 i = N + 1 ∧ i + 1 = Q))

set_option maxHeartbeats 2000000 in
lemma finish2 (N n : ℕ) (hN : 5 ≤ N) (hn : 1 ≤ n) (C : ℕ → ℕ) (H : St 1 2 n 2 C)
    (hC : ∀ v, C v = C2 N v + if v = 0 then 1 else if v = 1 then 0 else
      C2 (N + 1) v - C2 N v - if N - 1 ≤ v ∧ v ≤ N + 1 then 1 else 0) :
    St 1 2 (n + 6) 0 (Z2 (N + 1)) ∧
    selfCount 1 2 (n + 1) = N - 1 ∧ selfCount 1 2 (n + 2) = 1 ∧ selfCount 1 2 (n + 3) = N ∧
    selfCount 1 2 (n + 4) = 1 ∧ selfCount 1 2 (n + 5) = N + 1 := by
  have h1 := H.step hn (N - 1) (by rw [hC]; cnt2)
  have h2 := h1.step (by omega) 1 (by simp only [hC]; cnt2)
  have h3 := h2.step (by omega) N (by simp only [hC]; cnt2)
  have h4 := h3.step (by omega) 1 (by simp only [hC]; cnt2)
  have h5 := h4.step (by omega) (N + 1) (by simp only [hC]; cnt2)
  have h6 := h5.step (by omega) 0 (by simp only [hC]; cnt2)
  exact ⟨h6.congr fun v => by simp only [hC]; cnt2,
    h1.1, h2.1, h3.1, h4.1, h5.1⟩

lemma mid2_of (N P n : ℕ) (hN : 5 ≤ N)
    (hb : ∀ i, P < i → i ≤ n → 1 ≤ selfCount 1 2 i ∧ selfCount 1 2 i + 1 ≤ N)
    (h1 : selfCount 1 2 (n + 1) = N - 1) (h2 : selfCount 1 2 (n + 2) = 1)
    (h3 : selfCount 1 2 (n + 3) = N) (h4 : selfCount 1 2 (n + 4) = 1)
    (h5 : selfCount 1 2 (n + 5) = N + 1) : Mid2 N P (n + 6) := by
  intro i hi1 hi2
  rcases le_or_gt i n with h | h
  · exact ⟨(hb i hi1 h).1, Or.inl ⟨(hb i hi1 h).2, by omega⟩⟩
  · obtain rfl | rfl | rfl | rfl | rfl : i = n + 1 ∨ i = n + 2 ∨ i = n + 3 ∨ i = n + 4 ∨
        i = n + 5 := by omega
    · rw [h1]; omega
    · rw [h2]; omega
    · rw [h3]; omega
    · rw [h4]; omega
    · rw [h5]; omega

lemma sweep_even (m P : ℕ) (hm : 3 ≤ m) (hP : 1 ≤ P) (H : St 1 2 P 0 (Z2 (2 * m))) :
    St 1 2 (P + 4 * m + 1) 0 (Z2 (2 * m + 1)) ∧ Mid2 (2 * m) P (P + 4 * m + 1) := by
  have key : ∀ k, k + 2 ≤ m → St 1 2 (P + 3 + 4 * k) (m - k) (E2 m (m - k) (m + k)) ∧
      ∀ i, P < i → i ≤ P + 3 + 4 * k → 1 ≤ selfCount 1 2 i ∧ selfCount 1 2 i ≤ m + k := by
    intro k
    induction k with
    | zero =>
      intro _
      have h1 := H.step hP m (by cnt2)
      have h2 := h1.step (by omega) m (by cnt2)
      have h3 := h2.step (by omega) m (by cnt2)
      refine ⟨h3.congr fun v => by cnt2,
        fun i hi1 hi2 => ?_⟩
      obtain rfl | rfl | rfl : i = P + 1 ∨ i = P + 1 + 1 ∨ i = P + 1 + 1 + 1 := by omega
      · rw [h1.1]; omega
      · rw [h2.1]; omega
      · rw [h3.1]; omega
    | succ k ih =>
      intro hk
      obtain ⟨S, B⟩ := ih (by omega)
      rw [show m - k = m - (k + 1) + 1 by omega] at S
      obtain ⟨S', B'⟩ := block_even m (m - (k + 1)) (m + k) (P + 3 + 4 * k) (by omega) (by omega)
        (by omega) (by omega) S
      refine ⟨S', fun i hi1 hi2 => ?_⟩
      rcases le_or_gt i (P + 3 + 4 * k) with h | h
      · have := B i hi1 h; omega
      · have := B' i h (by omega); omega
  obtain ⟨S, B⟩ := key (m - 2) (by omega)
  rw [show m - (m - 2) = 2 by omega] at S
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := finish2 (2 * m) (P + 3 + 4 * (m - 2)) (by omega) (by omega) _ S
    (fun v => by cnt2)
  rw [show P + 4 * m + 1 = P + 3 + 4 * (m - 2) + 6 by omega]
  exact ⟨F, mid2_of _ P _ (by omega) (fun i h1 h2 => by have := B i h1 h2; omega) f1 f2 f3 f4 f5⟩

lemma sweep_odd (m P : ℕ) (hm : 3 ≤ m) (hP : 1 ≤ P) (H : St 1 2 P 0 (Z2 (2 * m + 1))) :
    St 1 2 (P + 4 * m + 2) 0 (Z2 (2 * m + 2)) ∧ Mid2 (2 * m + 1) P (P + 4 * m + 2) := by
  have key : ∀ k, k + 2 ≤ m → St 1 2 (P + 4 + 4 * k) (m - k) (O2 m (m - k) (m + 1 + k)) ∧
      ∀ i, P < i → i ≤ P + 4 + 4 * k → 1 ≤ selfCount 1 2 i ∧ selfCount 1 2 i ≤ m + 1 + k := by
    intro k
    induction k with
    | zero =>
      intro _
      have h1 := H.step hP (m + 1) (by cnt2)
      have h2 := h1.step (by omega) m (by cnt2)
      have h3 := h2.step (by omega) (m + 1) (by cnt2)
      have h4 := h3.step (by omega) m (by cnt2)
      refine ⟨h4.congr fun v => by cnt2,
        fun i hi1 hi2 => ?_⟩
      obtain rfl | rfl | rfl | rfl : i = P + 1 ∨ i = P + 1 + 1 ∨ i = P + 1 + 1 + 1 ∨
          i = P + 1 + 1 + 1 + 1 := by omega
      · rw [h1.1]; omega
      · rw [h2.1]; omega
      · rw [h3.1]; omega
      · rw [h4.1]; omega
    | succ k ih =>
      intro hk
      obtain ⟨S, B⟩ := ih (by omega)
      rw [show m - k = m - (k + 1) + 1 by omega] at S
      obtain ⟨S', B'⟩ := block_odd m (m - (k + 1)) (m + 1 + k) (P + 4 + 4 * k) (by omega)
        (by omega) (by omega) (by omega) S
      refine ⟨S', fun i hi1 hi2 => ?_⟩
      rcases le_or_gt i (P + 4 + 4 * k) with h | h
      · have := B i hi1 h; omega
      · have := B' i h (by omega); omega
  obtain ⟨S, B⟩ := key (m - 2) (by omega)
  rw [show m - (m - 2) = 2 by omega] at S
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := finish2 (2 * m + 1) (P + 4 + 4 * (m - 2)) (by omega) (by omega)
    _ S (fun v => by cnt2)
  rw [show P + 4 * m + 2 = P + 4 + 4 * (m - 2) + 6 by omega]
  exact ⟨F, mid2_of _ P _ (by omega) (fun i h1 h2 => by have := B i h1 h2; omega) f1 f2 f3 f4 f5⟩

/-- Position of the `(N+1)`-st zero of A268696. -/
def z2 (N : ℕ) : ℕ := if N < 2 then N + 2 else N * N + 5 - N / 2

lemma z2_succ (N : ℕ) (hN : 2 ≤ N) : z2 (N + 1) = z2 N + 2 * N + (if N % 2 = 0 then 1 else 0) := by
  have h : N ≤ N * N := Nat.le_mul_self N
  rw [z2, z2, ite_eq_right (by omega), ite_eq_right (by omega),
    show (N + 1) * (N + 1) = N * N + 2 * N + 1 by ring]
  split_ifs <;> omega

lemma z2_pos (N : ℕ) : 1 ≤ z2 N := by
  have h : N ≤ N * N := Nat.le_mul_self N
  rw [z2]; split_ifs <;> omega

lemma sweep2 (N : ℕ) (hN : 6 ≤ N) (H : St 1 2 (z2 N) 0 (Z2 N)) :
    St 1 2 (z2 (N + 1)) 0 (Z2 (N + 1)) ∧ Mid2 N (z2 N) (z2 (N + 1)) := by
  rw [z2_succ N (by omega)]
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · rw [ite_eq_left (by omega), show z2 (2 * m) + 2 * (2 * m) + 1 = z2 (2 * m) + 4 * m + 1 by ring]
    exact sweep_even m _ (by omega) (z2_pos _) H
  · rw [ite_eq_right (by omega),
      show z2 (2 * m + 1) + 2 * (2 * m + 1) + 0 = z2 (2 * m + 1) + 4 * m + 2 by ring]
    exact sweep_odd m _ (by omega) (z2_pos _) H

lemma base2 : St 1 2 38 0 (Z2 6) :=
  run_St 1 2 37 0 7 (Z2 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun v hv => by cnt2)

lemma st2 (N : ℕ) (hN : 6 ≤ N) : St 1 2 (z2 N) 0 (Z2 N) := by
  induction N, hN using Nat.le_induction with
  | base => exact base2
  | succ N hN ih => exact (sweep2 N hN ih).1

lemma mid2 (N : ℕ) (hN : 6 ≤ N) : Mid2 N (z2 N) (z2 (N + 1)) := (sweep2 N hN (st2 N hN)).2

lemma small2 : ∀ i < 38, (run 1 2 i).headD 0 * (run 1 2 i).headD 0 ≤ i + 1 ∧
    ((run 1 2 i).headD 0 = 0 ↔ i + 1 ∈ [2, 3, 8, 13, 19, 28, 38]) := by decide +kernel

lemma small2' (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 38) : A268696 n * A268696 n ≤ n ∧
    (A268696 n = 0 ↔ n ∈ [2, 3, 8, 13, 19, 28, 38]) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
  have := small2 i (by omega)
  rwa [(run_spec 1 2 i).1] at this

/-- Every position beyond 38 lies in one sweep. -/
lemma locate2 (n : ℕ) (hn : 38 ≤ n) : ∃ N, 6 ≤ N ∧ z2 N ≤ n ∧ n < z2 (N + 1) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨6, le_rfl, by decide, by decide⟩
  | succ n hn ih =>
    obtain ⟨N, h1, h2, h3⟩ := ih
    by_cases h : n + 1 < z2 (N + 1)
    · exact ⟨N, h1, by omega, h⟩
    · have := z2_succ (N + 1) (by omega)
      exact ⟨N + 1, by omega, by omega, by omega⟩

/-- `A035608(k) = k^2 + floor(k/2)`; `A035608_gf` below is the generating function that defines
the entry. -/
def A035608 (k : ℕ) : ℕ := k ^ 2 + k / 2

/-- Sloane's exception sequence `{99; A035608(k) + 21*k + 120, k >= 0}`. -/
def S : ℕ → ℕ
  | 0 => 99
  | k + 1 => A035608 k + 21 * k + 120

lemma S_eq (k : ℕ) : S k + 1 = z2 (k + 10) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [S, A035608, z2, ite_eq_right (by omega),
      show (k + 1 + 10) * (k + 1 + 10) = k ^ 2 + 22 * k + 121 by ring]
    omega

/-- The full picture: either `a(n)^2 ≤ n`, or `n` is in `S` and `a(n)` is the ceiling. -/
lemma main2 (n : ℕ) (hn : 1 ≤ n) :
    (A268696 n * A268696 n ≤ n ∧ ∀ k, n ≠ S k) ∨
    ((∃ k, n = S k) ∧ ∃ M, A268696 n = M + 1 ∧ M * M < n ∧ n < (M + 1) * (M + 1)) := by
  have hS : ∀ k, 99 ≤ S k := by
    intro k; cases k with
    | zero => exact le_rfl
    | succ k => rw [S]; omega
  rcases le_or_gt n 38 with h | h
  · exact Or.inl ⟨(small2' n hn h).1, fun k => by have := hS k; omega⟩
  obtain ⟨N, hN, h1, h2⟩ := locate2 n h.le
  have hz : z2 N = N * N + 5 - N / 2 := by rw [z2, ite_eq_right (by omega)]
  have hz' := z2_succ N (by omega)
  have hNN : 6 * N ≤ N * N := Nat.mul_le_mul_right N hN
  have hmono : StrictMono fun k => z2 (k + 2) := strictMono_nat_of_lt_succ fun k => by
    have := z2_succ (k + 2) (by omega)
    change z2 (k + 2) < z2 (k + 2 + 1); omega
  have notS : n + 1 ≠ z2 (N + 1) → ∀ k, n ≠ S k := by
    intro hne k e
    have e1 := S_eq k
    have a1 : z2 (N - 2 + 2) < z2 (k + 8 + 2) := by
      rw [show N - 2 + 2 = N by omega, show k + 8 + 2 = k + 10 from rfl]; omega
    have a2 : z2 (k + 8 + 2) < z2 (N - 1 + 2) := by
      rw [show N - 1 + 2 = N + 1 by omega, show k + 8 + 2 = k + 10 from rfl]; omega
    have b1 : N - 2 < k + 8 := hmono.lt_iff_lt.1 a1
    have b2 : k + 8 < N - 1 := hmono.lt_iff_lt.1 a2
    omega
  change (selfCount 1 2 n * selfCount 1 2 n ≤ n ∧ _) ∨
    (_ ∧ ∃ M, selfCount 1 2 n = M + 1 ∧ _)
  rcases eq_or_lt_of_le h1 with h1 | h1
  · left
    rw [← h1, (st2 N hN).1]
    refine ⟨by omega, h1 ▸ notS ?_⟩
    split_ifs at hz' <;> omega
  · rcases mid2 N hN n h1 h2 with ⟨-, ⟨c, c'⟩ | ⟨c, c'⟩ | ⟨c, c'⟩⟩
    · left
      refine ⟨?_, ?_⟩
      · have : selfCount 1 2 n * selfCount 1 2 n ≤ (N - 1) * (N - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have e : (N - 1) * (N - 1) + 2 * N = N * N + 1 := by
          obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N by omega)
          simp only [Nat.add_sub_cancel]; ring
        omega
      · exact notS c'
    · left
      refine ⟨by rw [c]; split_ifs at hz' <;> omega, notS (by omega)⟩
    · by_cases h10 : 9 ≤ N
      · right
        refine ⟨⟨N - 9, ?_⟩, N, c, ?_, ?_⟩
        · have := S_eq (N - 9)
          rw [show N - 9 + 10 = N + 1 by omega] at this; omega
        · split_ifs at hz' <;> omega
        · rw [show (N + 1) * (N + 1) = N * N + 2 * N + 1 by ring]
          split_ifs at hz' <;> omega
      · left
        refine ⟨?_, fun k e => ?_⟩
        · rw [c, show (N + 1) * (N + 1) = N * N + 2 * N + 1 by ring]
          split_ifs at hz' <;> omega
        · have := hS k
          have : N * N ≤ 8 * 8 := Nat.mul_le_mul (by omega) (by omega)
          split_ifs at hz' <;> omega

/-- Seelmann's conjecture. -/
theorem A268696_le_ceil_sqrt (n : ℕ) (hn : 1 ≤ n) : A268696 n ≤ ⌈√(n : ℝ)⌉₊ := by
  rcases main2 n hn with ⟨h, -⟩ | ⟨-, M, h, h1, -⟩
  · have : A268696 n ≤ ⌊√(n : ℝ)⌋₊ := by
      rw [Real.nat_floor_real_sqrt_eq_nat_sqrt]; exact Nat.le_sqrt.2 h
    exact this.trans (Nat.floor_le_ceil _)
  · rw [h, Nat.succ_le_iff, Nat.lt_ceil]
    exact Real.lt_sqrt_of_sq_lt (by rw [pow_two]; exact_mod_cast h1)

/-- Sloane's refinement: the floor bound fails exactly on `S`. -/
theorem A268696_le_floor_sqrt_iff (n : ℕ) (hn : 1 ≤ n) :
    A268696 n ≤ ⌊√(n : ℝ)⌋₊ ↔ ¬ ∃ k, n = S k := by
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt, Nat.le_sqrt]
  rcases main2 n hn with ⟨h, h'⟩ | ⟨h, M, e, -, h2⟩
  · exact ⟨fun _ ⟨k, hk⟩ => h' k hk, fun _ => h⟩
  · rw [e]; exact ⟨fun h' => by omega, fun h' => absurd h h'⟩

/-- Sloane: on `S` the value is exactly the ceiling. -/
theorem A268696_on_S (k : ℕ) : A268696 (S k) = ⌈√(S k : ℝ)⌉₊ := by
  have hk : 1 ≤ S k := by cases k <;> simp only [S] <;> omega
  refine le_antisymm (A268696_le_ceil_sqrt _ hk) ?_
  rcases main2 (S k) hk with ⟨-, h'⟩ | ⟨-, M, e, -, h2⟩
  · exact absurd rfl (h' k)
  · rw [e, Nat.ceil_le, Real.sqrt_le_left (by positivity), pow_two]
    exact_mod_cast h2.le

/-- Sloane: the second differences of `S` are `1, 3, 1, 3, ...`. -/
theorem S_second_diff (k : ℕ) :
    (S (k + 2) : ℤ) - 2 * S (k + 1) + S k = if k % 2 = 0 then 1 else 3 := by
  have e := fun k => S_eq k
  have h1 := z2_succ (k + 10) (by omega)
  have h2 := z2_succ (k + 1 + 10) (by omega)
  have e0 := S_eq k
  have e1 := S_eq (k + 1)
  have e2 := S_eq (k + 2)
  rw [show k + 10 + 1 = k + 1 + 10 by ring] at h1
  rw [show k + 1 + 10 + 1 = k + 2 + 10 by ring] at h2
  split_ifs at * <;> omega

/-- Zeros of A268696: `2, 3, 8, 13, 19, 28, 38, 51, 65, 82`, then exactly `S + 1`. -/
theorem A268696_zero_iff (n : ℕ) (hn : 1 ≤ n) :
    A268696 n = 0 ↔ n ∈ [2, 3, 8, 13, 19, 28, 38, 51, 65, 82] ∨ ∃ k, n = S k + 1 := by
  have h38 : ∀ m, 1 ≤ m → m ≤ 38 → (A268696 m = 0 ↔ ∃ N, N < 7 ∧ m = z2 N) := by
    intro m h1 h2
    rw [(small2' m h1 h2).2]
    constructor
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
        ⟨5, by decide⟩, ⟨6, by decide⟩]
    · rintro ⟨N, hN, rfl⟩
      interval_cases N <;> decide
  have hz : A268696 n = 0 ↔ ∃ N, n = z2 N := by
    have hge : ∀ N, 7 ≤ N → 38 < z2 N := by
      intro N hN
      have : 7 * N ≤ N * N := Nat.mul_le_mul_right N hN
      rw [z2, ite_eq_right (by omega)]; omega
    rcases le_or_gt n 38 with h | h
    · rw [h38 n hn h]
      refine ⟨fun ⟨N, _, e⟩ => ⟨N, e⟩, fun ⟨N, e⟩ => ⟨N, ?_, e⟩⟩
      by_contra hc
      have := hge N (by omega); omega
    · obtain ⟨N, hN, h1, h2⟩ := locate2 n h.le
      constructor
      · intro h0
        rcases eq_or_lt_of_le h1 with h1 | h1
        · exact ⟨N, h1.symm⟩
        · have := (mid2 N hN n h1 h2).1
          change selfCount 1 2 n = 0 at h0; omega
      · rintro ⟨N', rfl⟩
        refine (st2 N' ?_).1
        by_contra hc
        have : z2 N' ≤ 38 := by
          have : N' < 6 := by omega
          interval_cases N' <;> decide
        omega
  rw [hz]
  constructor
  · rintro ⟨N, rfl⟩
    rcases lt_or_ge N 10 with h | h
    · left; interval_cases N <;> decide
    · right; exact ⟨N - 10, by rw [S_eq, Nat.sub_add_cancel h]⟩
  · rintro (h | ⟨k, rfl⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
        ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩]
    · exact ⟨k + 10, S_eq k⟩

open PowerSeries in
/-- The defining generating function of A035608: `x*(1 + 3*x)/((1 + x)*(1 - x)^3)`. -/
theorem A035608_gf :
    (PowerSeries.mk fun n => (A035608 n : ℤ)) * ((1 + X) * (1 - X) ^ 3) = X * (1 + 3 * X) := by
  set A : PowerSeries ℤ := PowerSeries.mk fun n => (A035608 n : ℤ) with hA
  have e1 : A * ((1 + X) * (1 - X) ^ 3) =
      A - (2 : ℤ) • (A * X) + (2 : ℤ) • (A * X * X * X) - A * X * X * X * X := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have e2 : (X * (1 + 3 * X) : PowerSeries ℤ) = X ^ 1 + (3 : ℤ) • X ^ 2 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [e1, e2]
  ext n
  match n with
  | 0 => simp [hA, A035608]
  | 1 => simp [hA, coeff_X, coeff_succ_mul_X, A035608]
  | 2 => simp [hA, coeff_X, coeff_X_pow, coeff_succ_mul_X, A035608]
  | 3 => simp [hA, coeff_X, coeff_X_pow, coeff_succ_mul_X, A035608]
  | n + 4 =>
    have h : (A035608 (n + 4) : ℤ) - 2 * A035608 (n + 3) + 2 * A035608 (n + 1) - A035608 n = 0 := by
      have a4 : ((n + 4) / 2 : ℕ) = n / 2 + 2 := by omega
      have a3 : ((n + 3) / 2 : ℕ) = (n + 1) / 2 + 1 := by omega
      simp only [A035608, a4, a3]; push_cast; ring
    simpa [hA, coeff_X, coeff_X_pow, coeff_succ_mul_X] using h

/-! ### A329981 -/

/-- Occurrence counts just before the zero that follows exactly `N` earlier zeros. -/
def C3 (N v : ℕ) : ℕ :=
  if v = 0 then N else if 3 * v + 2 ≤ N then 3 * ((N - v) / 2)
  else if 2 * v + 1 < N then 3 * (N - 2 * v) - 4 else if 2 * v + 1 = N then 1 else 0

/-- Counts at that zero (included). -/
def Z3 (N v : ℕ) : ℕ := C3 N v + if v = 0 then 1 else 0

/-- Mid-sweep counts: high values up to `h` and low values down to `l` have been visited three
times each (the value `(N+1)/3` four times when `N % 3 = 1`). -/
def E3 (N l h v : ℕ) : ℕ :=
  C3 N v + if v = 0 then 1
    else if (N + 1) / 3 ≤ v then (if v ≤ h then (if N % 3 = 1 ∧ v = (N + 1) / 3 then 4 else 3) else 0)
    else if l ≤ v ∧ (v + l) % 2 = 0 then 3 else 0

/-- Evaluate the piecewise-linear counts by cases. -/
local macro "cnt3" : tactic => `(tactic|
  (simp only [E3, Z3, C3, reduceIte] <;> (try split_ifs) <;> first | contradiction | omega))

/-- No zero strictly between `P` and `Q`. -/
def NZ (P Q : ℕ) : Prop := ∀ i, P < i → i < Q → selfCount 0 3 i ≠ 0

set_option maxHeartbeats 4000000 in
lemma block3 (N l h n : ℕ) (hl : 1 ≤ l) (hlh : 2 * h + l + 3 = N) (hh : (N + 1) / 3 ≤ h)
    (hn : 1 ≤ n) (H : St 0 3 n (l + 2) (E3 N (l + 2) h)) :
    St 0 3 (n + 6) l (E3 N l (h + 1)) ∧ ∀ i, n < i → i ≤ n + 6 → selfCount 0 3 i ≠ 0 := by
  have h1 := H.step hn (h + 1) (by cnt3)
  have h2 := h1.step (by omega) l (by cnt3)
  have h3 := h2.step (by omega) (h + 1) (by cnt3)
  have h4 := h3.step (by omega) l (by cnt3)
  have h5 := h4.step (by omega) (h + 1) (by cnt3)
  have h6 := h5.step (by omega) l (by cnt3)
  refine ⟨h6.congr fun v => by cnt3, fun i hi1 hi2 => ?_⟩
  obtain rfl | rfl | rfl | rfl | rfl | rfl : i = n + 1 ∨ i = n + 1 + 1 ∨ i = n + 1 + 1 + 1 ∨
      i = n + 1 + 1 + 1 + 1 ∨ i = n + 1 + 1 + 1 + 1 + 1 ∨ i = n + 1 + 1 + 1 + 1 + 1 + 1 := by omega
  · rw [h1.1]; omega
  · rw [h2.1]; omega
  · rw [h3.1]; omega
  · rw [h4.1]; omega
  · rw [h5.1]; omega
  · rw [h6.1]; omega

/-- Length of the sweep that starts at the zero preceded by `N` zeros. -/
def g3 (N : ℕ) : ℕ := 6 * ((N - 2) / 2 + 1 - (N + 1) / 3) + if N % 3 = 1 then 0 else 2

set_option maxHeartbeats 4000000 in
lemma start3 (N P : ℕ) (hN : 6 ≤ N) (hP : 1 ≤ P) (H : St 0 3 P 0 (Z3 N)) :
    ∃ n, n = P + (if N % 3 = 1 then 4 else 6) ∧
      St 0 3 n (N - 1 - 2 * ((N + 1) / 3)) (E3 N (N - 1 - 2 * ((N + 1) / 3)) ((N + 1) / 3)) ∧
      ∀ i, P < i → i ≤ n → selfCount 0 3 i ≠ 0 := by
  obtain ⟨h, hh⟩ : ∃ h, h = (N + 1) / 3 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = N - 1 - 2 * h := ⟨_, rfl⟩
  rw [← hh, ← hl]
  have h1 := H.step hP h (by cnt3)
  by_cases hm : N % 3 = 1
  · have hlh : l = h := by omega
    rw [hlh, ite_eq_left hm]
    have h2 := h1.step (by omega) h (by cnt3)
    have h3 := h2.step (by omega) h (by cnt3)
    have h4 := h3.step (by omega) h (by cnt3)
    refine ⟨P + 4, rfl, h4.congr fun v => by cnt3,
      fun i hi1 hi2 => ?_⟩
    obtain rfl | rfl | rfl | rfl : i = P + 1 ∨ i = P + 1 + 1 ∨ i = P + 1 + 1 + 1 ∨
        i = P + 1 + 1 + 1 + 1 := by omega
    · rw [h1.1]; omega
    · rw [h2.1]; omega
    · rw [h3.1]; omega
    · rw [h4.1]; omega
  · rw [ite_eq_right hm]
    have h2 := h1.step (by omega) l (by cnt3)
    have h3 := h2.step (by omega) h (by cnt3)
    have h4 := h3.step (by omega) l (by cnt3)
    have h5 := h4.step (by omega) h (by cnt3)
    have h6 := h5.step (by omega) l (by cnt3)
    refine ⟨P + 6, rfl, h6.congr fun v => by cnt3,
      fun i hi1 hi2 => ?_⟩
    obtain rfl | rfl | rfl | rfl | rfl | rfl : i = P + 1 ∨ i = P + 1 + 1 ∨ i = P + 1 + 1 + 1 ∨
        i = P + 1 + 1 + 1 + 1 ∨ i = P + 1 + 1 + 1 + 1 + 1 ∨ i = P + 1 + 1 + 1 + 1 + 1 + 1 := by
      omega
    · rw [h1.1]; omega
    · rw [h2.1]; omega
    · rw [h3.1]; omega
    · rw [h4.1]; omega
    · rw [h5.1]; omega
    · rw [h6.1]; omega

set_option maxHeartbeats 4000000 in
lemma sweep3 (N P : ℕ) (hN : 6 ≤ N) (hP : 1 ≤ P) (H : St 0 3 P 0 (Z3 N)) :
    St 0 3 (P + g3 N) 0 (Z3 (N + 1)) ∧ NZ P (P + g3 N) := by
  obtain ⟨n, hn, S0, B0⟩ := start3 N P hN hP H
  have key : ∀ k, 2 * ((N + 1) / 3 + k) + 2 ≤ N →
      St 0 3 (n + 6 * k) (N - 1 - 2 * ((N + 1) / 3 + k))
        (E3 N (N - 1 - 2 * ((N + 1) / 3 + k)) ((N + 1) / 3 + k)) ∧
      ∀ i, P < i → i ≤ n + 6 * k → selfCount 0 3 i ≠ 0 := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨S0, B0⟩
    | succ k ih =>
      intro hk
      obtain ⟨S, B⟩ := ih (by omega)
      obtain ⟨l, hl⟩ : ∃ l, l = N - 1 - 2 * ((N + 1) / 3 + (k + 1)) := ⟨_, rfl⟩
      rw [show N - 1 - 2 * ((N + 1) / 3 + k) = l + 2 by omega] at S
      rw [← hl]
      obtain ⟨S', B'⟩ := block3 N l ((N + 1) / 3 + k) (n + 6 * k) (by omega) (by omega)
        (by omega) (by omega) S
      refine ⟨S', fun i hi1 hi2 => ?_⟩
      rcases le_or_gt i (n + 6 * k) with h | h
      · exact B i hi1 h
      · exact B' i h (by omega)
  obtain ⟨S, B⟩ := key ((N - 2) / 2 - (N + 1) / 3) (by omega)
  obtain ⟨h, hh⟩ : ∃ h, h = (N - 2) / 2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = N - 1 - 2 * h := ⟨_, rfl⟩
  rw [show (N + 1) / 3 + ((N - 2) / 2 - (N + 1) / 3) = h by omega, ← hl] at S
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = n + 6 * ((N - 2) / 2 - (N + 1) / 3) := ⟨_, rfl⟩
  rw [← hQ] at S B
  have h1 := S.step (by split_ifs at hn <;> omega) (h + 1)
    (by cnt3)
  have h2 := h1.step (by omega) 0 (by cnt3)
  have e : P + g3 N = Q + 1 + 1 := by rw [g3]; split_ifs at hn ⊢ <;> omega
  rw [e]
  refine ⟨h2.congr fun v => by cnt3, fun i hi1 hi2 => ?_⟩
  rcases le_or_gt i Q with h | h
  · exact B i hi1 h
  · obtain rfl : i = Q + 1 := by omega
    rw [h1.1]; omega

/-- Position of the `(N+1)`-st zero of A329981. -/
def z3 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | N + 2 => if N = 0 then 3 else z3 (N + 1) + g3 (N + 1)

lemma z3_succ (N : ℕ) (hN : 2 ≤ N) : z3 (N + 1) = z3 N + g3 N := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hN
  change (if N + 1 = 0 then 3 else z3 (N + 2) + g3 (N + 2)) = _
  rw [ite_eq_right (by omega)]

lemma z3_pos (N : ℕ) : 1 ≤ z3 N := by
  induction N with
  | zero => exact le_rfl
  | succ N ih =>
    rcases lt_or_ge N 2 with h | h
    · interval_cases N <;> decide
    · rw [z3_succ N h]; omega

lemma base3 : St 0 3 15 0 (Z3 6) :=
  run_St 0 3 14 0 7 (Z3 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun v hv => by cnt3)

lemma st3 (N : ℕ) (hN : 6 ≤ N) : St 0 3 (z3 N) 0 (Z3 N) := by
  induction N, hN using Nat.le_induction with
  | base => exact base3
  | succ N hN ih => rw [z3_succ N (by omega)]; exact (sweep3 N _ hN (z3_pos N) ih).1

lemma small3 : ∀ i < 15, ((run 0 3 i).headD 0 = 0 ↔ i + 1 ∈ [1, 2, 3, 5, 7, 13, 15]) := by
  decide +kernel

lemma small3' (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 15) :
    A329981 n = 0 ↔ n ∈ [1, 2, 3, 5, 7, 13, 15] := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
  have := small3 i (by omega)
  rwa [(run_spec 0 3 i).1] at this

lemma zeros3 : (∀ n, (1 ≤ n ∧ A329981 n = 0) ↔ ∃ N, n = z3 N) ∧
    Nat.nth (fun n => 1 ≤ n ∧ A329981 n = 0) = z3 := by
  refine nth_eq_of_gaps _ z3 ?_ ?_ ?_ ?_
  · rintro n hn ⟨h, -⟩; change n < 1 at hn; omega
  · intro N
    refine ⟨z3_pos N, ?_⟩
    rcases lt_or_ge N 6 with h | h
    · interval_cases N <;> exact (small3' _ (by decide) (by decide)).2 (by decide)
    · exact (st3 N h).1
  · intro N
    rcases lt_or_ge N 2 with h | h
    · interval_cases N <;> decide
    · rw [z3_succ N h, g3]; split_ifs <;> omega
  · rintro N n h1 h2 ⟨h3, h4⟩
    rcases lt_or_ge N 6 with h | h
    · have hle : z3 (N + 1) ≤ 15 := by interval_cases N <;> decide
      have hmem := (small3' n h3 (by omega)).1 h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      have e : z3 0 = 1 ∧ z3 1 = 2 ∧ z3 2 = 3 ∧ z3 3 = 5 ∧ z3 4 = 7 ∧ z3 5 = 13 ∧ z3 6 = 15 := by
        decide
      obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := e
      interval_cases N <;> simp only [zero_add, Nat.reduceAdd] at h1 h2 <;> omega
    · rw [z3_succ N (by omega)] at h2
      exact (sweep3 N _ h (z3_pos N) (st3 N h)).2 n h1 h2 h4

/-- Position of the `j`-th zero of A329981, `j ≥ 1` (`zeroPos 0` is junk). -/
noncomputable def zeroPos (j : ℕ) : ℕ := Nat.nth (fun n => 1 ≤ n ∧ A329981 n = 0) (j - 1)

/-- Second difference of the zero positions. -/
noncomputable def D (j : ℕ) : ℤ := (zeroPos (j + 2) : ℤ) - 2 * zeroPos (j + 1) + zeroPos j

/-- A329981 has infinitely many zeros, so `zeroPos` does list positions of zeros. -/
theorem A329981_zeros_infinite : {n | 1 ≤ n ∧ A329981 n = 0}.Infinite := by
  have hs : StrictMono z3 := strictMono_nat_of_lt_succ fun N => by
    rcases lt_or_ge N 2 with h | h
    · interval_cases N <;> decide
    · rw [z3_succ N h, g3]; split_ifs <;> omega
  refine (Set.infinite_range_of_injective hs.injective).mono ?_
  rintro _ ⟨N, rfl⟩
  exact (zeros3.1 _).2 ⟨N, rfl⟩

/-- The second differences from the third one on: `0, 4, -4, 6, -2, 2` repeated. -/
theorem D_values (i : ℕ) : D (6 * i + 3) = 0 ∧ D (6 * i + 4) = 4 ∧ D (6 * i + 5) = -4 ∧
    D (6 * i + 6) = 6 ∧ D (6 * i + 7) = -2 ∧ D (6 * i + 8) = 2 := by
  have key : ∀ N, 2 ≤ N → D (N + 1) = (g3 (N + 1) : ℤ) - g3 N := by
    intro N hN
    simp only [D, zeroPos, zeros3.2]
    rw [show N + 1 + 2 - 1 = N + 1 + 1 by omega, show N + 1 + 1 - 1 = N + 1 by omega,
      show N + 1 - 1 = N by omega, z3_succ (N + 1) (by omega), z3_succ N hN]
    push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [key _ (by omega)] <;> simp only [g3] <;>
    split_ifs <;> omega

/-- Sigrist's conjecture: the second differences are eventually 6-periodic (from the third on). -/
theorem A329981_second_diff_periodic : ∃ J, ∀ j, J ≤ j → D (j + 6) = D j := by
  refine ⟨3, fun j hj => ?_⟩
  obtain ⟨i, r, hr, rfl⟩ : ∃ i r, r < 6 ∧ j = 6 * i + 3 + r :=
    ⟨(j - 3) / 6, (j - 3) % 6, Nat.mod_lt _ (by omega), by omega⟩
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := D_values i
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := D_values (i + 1)
  interval_cases r
  exacts [b0.trans a0.symm, b1.trans a1.symm, b2.trans a2.symm, b3.trans a3.symm,
    b4.trans a4.symm, b5.trans a5.symm]

end SelfCountFloor

#print axioms SelfCountFloor.A268696_def
#print axioms SelfCountFloor.A268696_le_ceil_sqrt
#print axioms SelfCountFloor.A268696_le_floor_sqrt_iff
#print axioms SelfCountFloor.A268696_on_S
#print axioms SelfCountFloor.S_second_diff
#print axioms SelfCountFloor.A268696_zero_iff
#print axioms SelfCountFloor.A035608_gf
#print axioms SelfCountFloor.A329981_def
#print axioms SelfCountFloor.A329981_zeros_infinite
#print axioms SelfCountFloor.D_values
#print axioms SelfCountFloor.A329981_second_diff_periodic
