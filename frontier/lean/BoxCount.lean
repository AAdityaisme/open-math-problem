-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# Counting translates of bounded patterns in a box

`P` is a translation-invariant property of `(k+1)`-tuples of points of `ℤ × ℤ`, and `S` is the
finite set of its solutions whose first point is the origin. Then the number of solutions inside
the `n × m` box `[0,n) × [0,m)` is `∑_{q ∈ S} (n - wx q)⁺ (m - wy q)⁺`, where `wx q`, `wy q` are the
widths of `q`. So the count is a polynomial of degree at most 2 in `n` once `n` is at least every
width, and on the square board it satisfies `c n = 3 c (n-1) - 3 c (n-2) + c (n-3)` from then on.

This is the one argument behind the "k-step tours of a piece on an n X n board, summed over all
starting positions" sequences of the OEIS (R. H. Hardin, 2011).
-/

namespace BoxCount

open Finset

variable {k : ℕ}

/-- Width of a nonempty tuple of integers. -/
def width (q : Fin (k + 1) → ℤ) : ℤ := univ.sup' univ_nonempty q - univ.inf' univ_nonempty q

/-- The box `[0,n) × [0,m)` of `ℤ × ℤ`. -/
def box (n m : ℤ) : Finset (ℤ × ℤ) := Ico 0 n ×ˢ Ico 0 m

def wx (q : Fin (k + 1) → ℤ × ℤ) : ℤ := width fun i => (q i).1
def wy (q : Fin (k + 1) → ℤ × ℤ) : ℤ := width fun i => (q i).2

theorem width_nonneg (q : Fin (k + 1) → ℤ) : 0 ≤ width q := by
  unfold width
  have h1 := le_sup' q (mem_univ 0)
  have h2 := inf'_le q (mem_univ 0)
  omega

/-- One dimension: the translates of `q` (with `q 0 = 0`) that fit in `[0, n)`. -/
theorem card_fit_one (q : Fin (k + 1) → ℤ) (h0 : q 0 = 0) (n : ℤ) :
    ((Ico 0 n).filter fun t => ∀ i, t + q i ∈ Ico 0 n).card = (n - width q).toNat := by
  set M := univ.sup' univ_nonempty q
  set m := univ.inf' univ_nonempty q
  have hM : ∀ i, q i ≤ M := fun i => le_sup' q (mem_univ i)
  have hm : ∀ i, m ≤ q i := fun i => inf'_le q (mem_univ i)
  obtain ⟨iM, -, hiM⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin (k + 1))) q
  obtain ⟨im, -, him⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin (k + 1))) q
  have e : ((Ico 0 n).filter fun t => ∀ i, t + q i ∈ Ico 0 n) = Ico (-m) (n - M) := by
    ext t
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨-, h⟩
      have a := h im
      have b := h iM
      rw [← him] at a
      rw [← hiM] at b
      omega
    · rintro ⟨a, b⟩
      have c := hM 0
      have d := hm 0
      refine ⟨⟨by omega, by omega⟩, fun i => ?_⟩
      have := hM i
      have := hm i
      omega
  rw [e, Int.card_Ico]
  unfold width
  congr 1
  omega

/-- The translates of `q` that fit in the box split into the two coordinates. -/
theorem card_fit (q : Fin (k + 1) → ℤ × ℤ) (h0 : q 0 = 0) (n m : ℤ) :
    ((box n m).filter fun t => ∀ i, t + q i ∈ box n m).card = (n - wx q).toNat * (m - wy q).toNat := by
  have e : ((box n m).filter fun t => ∀ i, t + q i ∈ box n m) =
      ((Ico 0 n).filter fun x => ∀ i, x + (q i).1 ∈ Ico 0 n) ×ˢ
        ((Ico 0 m).filter fun y => ∀ i, y + (q i).2 ∈ Ico 0 m) := by
    ext ⟨x, y⟩
    simp only [box, mem_filter, mem_product, Prod.fst_add, Prod.snd_add, forall_and]
    tauto
  rw [e, card_product, card_fit_one _ (by simp [h0]), card_fit_one _ (by simp [h0])]
  rfl

variable (P : (Fin (k + 1) → ℤ × ℤ) → Prop) [DecidablePred P]

/-- **Translates in a box.** For a translation-invariant `P` with normalised solution set `S`, the
number of solutions in the `n × m` box is `∑_{q ∈ S} (n - wx q)⁺ (m - wy q)⁺`. -/
theorem card_eq_sum (hP : ∀ (c : ℤ × ℤ) q, P (fun i => c + q i) ↔ P q)
    (S : Finset (Fin (k + 1) → ℤ × ℤ)) (hS : ∀ q, q ∈ S ↔ P q ∧ q 0 = 0) (n m : ℤ) :
    ((Fintype.piFinset fun _ => box n m).filter P).card =
      ∑ q ∈ S, (n - wx q).toNat * (m - wy q).toNat := by
  let f : (Fin (k + 1) → ℤ × ℤ) → (Fin (k + 1) → ℤ × ℤ) := fun p i => -p 0 + p i
  have hf : ∀ p ∈ (Fintype.piFinset fun _ => box n m).filter P, f p ∈ S := by
    intro p hp
    rw [mem_filter] at hp
    rw [hS]
    exact ⟨(hP (-p 0) p).2 hp.2, by simp [f]⟩
  rw [card_eq_sum_card_fiberwise hf]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hPq, h0⟩ := (hS q).1 hq
  rw [← card_fit q h0 n m]
  refine card_nbij' (fun p => p 0) (fun t i => t + q i) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset, mem_filter] at hp ⊢
    obtain ⟨⟨hbox, -⟩, rfl⟩ := hp
    refine ⟨hbox 0, fun i => ?_⟩
    simpa [f] using hbox i
  · intro t ht
    simp only [coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset, mem_filter] at ht ⊢
    refine ⟨⟨ht.2, (hP t q).2 hPq⟩, ?_⟩
    funext i
    simp [f, h0]
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset, mem_filter] at hp
    obtain ⟨-, rfl⟩ := hp
    funext i
    simp [f]
  · intro t ht
    simp [h0]

/-- Once `n` is at least every width, the count on the `n × n` board is the quadratic
`|S| n² - (∑ (wx + wy)) n + ∑ wx wy`. -/
theorem sum_eq_quadratic (S : Finset (Fin (k + 1) → ℤ × ℤ)) (n : ℤ)
    (hn : ∀ q ∈ S, wx q ≤ n ∧ wy q ≤ n) :
    ((∑ q ∈ S, (n - wx q).toNat * (n - wy q).toNat : ℕ) : ℤ) =
      S.card * n ^ 2 - (∑ q ∈ S, (wx q + wy q)) * n + ∑ q ∈ S, wx q * wy q := by
  push_cast
  rw [sum_congr rfl fun q hq => show ((n - wx q).toNat : ℤ) * ((n - wy q).toNat : ℤ) =
      n ^ 2 - (wx q + wy q) * n + wx q * wy q by
    rw [Int.toNat_of_nonneg (by linarith [(hn q hq).1]),
      Int.toNat_of_nonneg (by linarith [(hn q hq).2])]
    ring]
  rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_mul]
  simp

/-- The recurrence `(1 - x)^3`: on the square board the count `c` satisfies
`c n = 3 c (n-1) - 3 c (n-2) + c (n-3)` as soon as `n - 3` is at least every width. -/
theorem recurrence (S : Finset (Fin (k + 1) → ℤ × ℤ)) (D : ℤ)
    (hD : ∀ q ∈ S, wx q ≤ D ∧ wy q ≤ D) (c : ℤ → ℤ)
    (hc : ∀ n, c n = ((∑ q ∈ S, (n - wx q).toNat * (n - wy q).toNat : ℕ) : ℤ))
    (n : ℤ) (hn : D + 3 ≤ n) :
    c n = 3 * c (n - 1) - 3 * c (n - 2) + c (n - 3) := by
  have h : ∀ j, 0 ≤ j → j ≤ 3 → ∀ q ∈ S, wx q ≤ n - j ∧ wy q ≤ n - j := fun j _ hj q hq =>
    ⟨by linarith [(hD q hq).1], by linarith [(hD q hq).2]⟩
  rw [hc, hc, hc, hc, sum_eq_quadratic S n (by simpa using h 0 le_rfl (by norm_num)),
    sum_eq_quadratic S _ (h 1 (by norm_num) (by norm_num)),
    sum_eq_quadratic S _ (h 2 (by norm_num) (by norm_num)),
    sum_eq_quadratic S _ (h 3 (by norm_num) (by norm_num))]
  ring

end BoxCount

#print axioms BoxCount.card_eq_sum
#print axioms BoxCount.recurrence
