-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Conj.BoxCount

/-!
# Three-square tours on an `n × n` board

R. H. Hardin's OEIS entries "Number of 3-step ... tours on an n X n board summed over all starting
positions" count ordered triples of distinct squares of the board in which each square is reached
from the previous one by a move of the piece. Here the moves are any finite set `M` of nonzero
vectors, the count is `BoxCount`'s box count, and `count_eq` gives the closed form once `n` is at
least every width. Four instances close the empirical formulas of A187028, A187047, A187508 and
A186862.
-/

open Finset BoxCount

namespace Tours3

/-- A 3-square tour: two moves from `M`, three distinct squares. -/
def IsTour (M : Finset (ℤ × ℤ)) (q : Fin 3 → ℤ × ℤ) : Prop :=
  q 1 - q 0 ∈ M ∧ q 2 - q 1 ∈ M ∧ q 0 ≠ q 1 ∧ q 1 ≠ q 2 ∧ q 0 ≠ q 2

instance (M : Finset (ℤ × ℤ)) : DecidablePred (IsTour M) := fun q => by
  unfold IsTour; infer_instance

/-- The number of 3-square tours on the `n × n` board, over all starting squares. -/
def count (M : Finset (ℤ × ℤ)) (n : ℤ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin 3 => box n n).filter (IsTour M)).card

/-- Move pairs that give three distinct squares. -/
def T (M : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (M ×ˢ M).filter fun ab => ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ ab.1 + ab.2 ≠ 0

def emb (ab : (ℤ × ℤ) × (ℤ × ℤ)) : Fin 3 → ℤ × ℤ := ![0, ab.1, ab.1 + ab.2]

theorem emb_injective : Function.Injective emb := by
  intro x y h
  have h1 : x.1 = y.1 := by simpa [emb] using congrFun h 1
  have h2 : x.1 + x.2 = y.1 + y.2 := by simpa [emb] using congrFun h 2
  exact Prod.ext h1 (by rw [h1] at h2; exact add_left_cancel h2)

theorem mem_image_emb (M : Finset (ℤ × ℤ)) (q : Fin 3 → ℤ × ℤ) :
    q ∈ (T M).image emb ↔ IsTour M q ∧ q 0 = 0 := by
  constructor
  · rintro hq
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 hq
    simp only [T, mem_filter, mem_product] at hab
    obtain ⟨⟨ha, hb⟩, ha0, hb0, hab0⟩ := hab
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩ <;>
      simp [emb, ha, hb, eq_comm, ha0, hb0, hab0]
  · rintro ⟨⟨h1, h2, h01, h12, h02⟩, h0⟩
    refine mem_image.2 ⟨(q 1, q 2 - q 1), ?_, ?_⟩
    · simp only [T, mem_filter, mem_product]
      rw [h0, sub_zero] at h1
      refine ⟨⟨h1, h2⟩, ?_, ?_, ?_⟩
      · rw [h0] at h01; exact fun h => h01 h.symm
      · exact sub_ne_zero.2 (Ne.symm h12)
      · rw [h0] at h02; simpa using fun h => h02 h.symm
    · funext i
      fin_cases i <;> simp [emb, h0]

theorem isTour_translate (M : Finset (ℤ × ℤ)) (c : ℤ × ℤ) (q : Fin 3 → ℤ × ℤ) :
    IsTour M (fun i => c + q i) ↔ IsTour M q := by
  simp [IsTour]

/-- **Closed form.** Once `n` is at least every width, the count is
`|T| n² - (∑ (wx + wy)) n + ∑ wx wy`, all three sums over move pairs. -/
theorem count_eq (M : Finset (ℤ × ℤ)) (n : ℤ)
    (hn : ∀ ab ∈ T M, wx (emb ab) ≤ n ∧ wy (emb ab) ≤ n) :
    (count M n : ℤ) = (T M).card * n ^ 2 - (∑ ab ∈ T M, (wx (emb ab) + wy (emb ab))) * n +
      ∑ ab ∈ T M, wx (emb ab) * wy (emb ab) := by
  have hS := mem_image_emb M
  rw [count, card_eq_sum (IsTour M) (isTour_translate M) ((T M).image emb) hS n n,
    sum_eq_quadratic _ n (fun q hq => by obtain ⟨ab, hab, rfl⟩ := mem_image.1 hq; exact hn ab hab), card_image_of_injective _ emb_injective,
    sum_image (fun x _ y _ h => emb_injective h), sum_image (fun x _ y _ h => emb_injective h)]

def K8 : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)}

/-- A187028: one or two collinear squares at a time, queen. -/
def queen12 : Finset (ℤ × ℤ) := K8 ∪ K8.image (fun v => (2 * v.1, 2 * v.2))
/-- A187047: one or two squares at a time, bishop. -/
def bishop12 : Finset (ℤ × ℤ) := {(1, 1), (1, -1), (-1, 1), (-1, -1), (2, 2), (2, -2), (-2, 2), (-2, -2)}
/-- A187508: S, E and NW-moving king. -/
def kingSENW : Finset (ℤ × ℤ) := {(0, -1), (1, 0), (-1, 1)}

set_option maxRecDepth 100000 in
theorem A187028 (n : ℤ) (hn : 3 < n) : (count queen12 n : ℤ) = 240 * n ^ 2 - 936 * n + 912 := by
  have h := count_eq queen12 n (by intro ab hab; have := (by decide : ∀ ab ∈ T queen12,
    wx (emb ab) ≤ 4 ∧ wy (emb ab) ≤ 4) ab hab; omega)
  rw [h, (by decide : (T queen12).card = 240),
    (by decide : ∑ ab ∈ T queen12, (wx (emb ab) + wy (emb ab)) = 936),
    (by decide : ∑ ab ∈ T queen12, wx (emb ab) * wy (emb ab) = 912)]
  push_cast; ring

set_option maxRecDepth 100000 in
theorem A187047 (n : ℤ) (hn : 3 < n) : (count bishop12 n : ℤ) = 56 * n ^ 2 - 280 * n + 360 := by
  have h := count_eq bishop12 n (by intro ab hab; have := (by decide : ∀ ab ∈ T bishop12,
    wx (emb ab) ≤ 4 ∧ wy (emb ab) ≤ 4) ab hab; omega)
  rw [h, (by decide : (T bishop12).card = 56),
    (by decide : ∑ ab ∈ T bishop12, (wx (emb ab) + wy (emb ab)) = 280),
    (by decide : ∑ ab ∈ T bishop12, wx (emb ab) * wy (emb ab) = 360)]
  push_cast; ring

set_option maxRecDepth 100000 in
theorem A187508 (n : ℤ) (hn : 1 < n) : (count kingSENW n : ℤ) = 9 * n ^ 2 - 20 * n + 10 := by
  have h := count_eq kingSENW n (by intro ab hab; have := (by decide : ∀ ab ∈ T kingSENW,
    wx (emb ab) ≤ 2 ∧ wy (emb ab) ≤ 2) ab hab; omega)
  rw [h, (by decide : (T kingSENW).card = 9),
    (by decide : ∑ ab ∈ T kingSENW, (wx (emb ab) + wy (emb ab)) = 20),
    (by decide : ∑ ab ∈ T kingSENW, wx (emb ab) * wy (emb ab) = 10)]
  push_cast; ring

set_option maxRecDepth 100000 in
theorem A186862 (n : ℤ) (hn : 1 < n) : (count K8 n : ℤ) = 56 * n ^ 2 - 144 * n + 88 := by
  have h := count_eq K8 n (by intro ab hab; have := (by decide : ∀ ab ∈ T K8,
    wx (emb ab) ≤ 2 ∧ wy (emb ab) ≤ 2) ab hab; omega)
  rw [h, (by decide : (T K8).card = 56),
    (by decide : ∑ ab ∈ T K8, (wx (emb ab) + wy (emb ab)) = 144),
    (by decide : ∑ ab ∈ T K8, wx (emb ab) * wy (emb ab) = 88)]
  push_cast; ring

end Tours3

#print axioms Tours3.A187028
#print axioms Tours3.A187047
#print axioms Tours3.A187508
#print axioms Tours3.A186862
