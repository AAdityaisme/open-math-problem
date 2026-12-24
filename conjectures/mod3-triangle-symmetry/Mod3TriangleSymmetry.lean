-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
OEIS A361833 (Rémy Sigrist, 2023): "Empirically, for any w > 0, there are A117855(w) positive terms
with w ternary digits."  A361833 = fixed points of A361832, the left border of the mod-3 triangle
with rule t = (-u-v) mod 3.  Words are most significant digit first.
A361818 and A371636 are not treated: Barbé–von Haeseler (2001), Theorem 3.4, already implies them.
-/
import Mathlib

namespace Mod3TriangleSymmetry

/-- The row above a row: `t` above `u` and `v` is `(-u-v) mod 3`. -/
def rowAbove (l : List ℕ) : List ℕ :=
  List.zipWith (fun u v : ℕ => ((-(u : ℤ) - (v : ℤ)) % 3).toNat) l l.tail

/-- Ternary expansion without leading zeros, most significant digit first. -/
def ternary (k : ℕ) : List ℕ := (Nat.digits 3 k).reverse

/-- Left border of the triangle with base `l`, read from the bottom left corner upwards. -/
def leftBorder (l : List ℕ) : List ℕ :=
  (List.range l.length).map fun i => (rowAbove^[i] l).headD 0

/-- OEIS A361832. -/
def A361832 (k : ℕ) : ℕ := Nat.ofDigits 3 (leftBorder (ternary k)).reverse

/-- OEIS A361833: fixed points of A361832. -/
def A361833 : Set ℕ := {k | A361832 k = k}

/-- OEIS A117855: number of nonzero palindromes of length `w` in base 3. -/
noncomputable def A117855 (w : ℕ) : ℕ :=
  {k : ℕ | 0 < k ∧ (Nat.digits 3 k).length = w ∧ (Nat.digits 3 k).Palindrome}.ncard

/-! ### The triangle over a commutative ring -/

section Ring

variable {R : Type*} [CommRing R]

def step (g : ℕ → R) (j : ℕ) : R := -(g j + g (j + 1))

def border (g : ℕ → R) (i : ℕ) : R := (step^[i] g) 0

lemma step_iter_succ (g : ℕ → R) (i j : ℕ) :
    (step^[i + 1] g) j = -((step^[i] g) j + (step^[i] g) (j + 1)) := by
  rw [Function.iterate_succ_apply']; rfl

lemma step_iter_border (g : ℕ → R) (j i : ℕ) :
    (step^[j] (border g)) i = (step^[i] g) j := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [step_iter_succ, ih, ih, step_iter_succ]
    ring

lemma border_border (g : ℕ → R) : border (border g) = g := by
  funext j; exact step_iter_border g j 0

lemma step_iter_sub (i : ℕ) : ∀ (g h : ℕ → R) (j : ℕ), (∀ m < j + i, g m = h m) →
    (step^[i] g) j - (step^[i] h) j = (-1) ^ i * (g (j + i) - h (j + i)) := by
  induction i with
  | zero => intro g h j _; simp
  | succ i ih =>
    intro g h j H
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (step g) (step h) j]
    · have e : g (j + i) = h (j + i) := H _ (by omega)
      simp only [step, e, pow_succ, ← add_assoc]
      ring
    · intro m hm
      simp only [step, H m (by omega), H (m + 1) (by omega)]

lemma border_sub (g h : ℕ → R) (n : ℕ) (H : ∀ m < n, g m = h m) :
    border g n - border h n = (-1) ^ n * (g n - h n) := by
  have := step_iter_sub n g h 0 (by simpa using H)
  simpa [border] using this

lemma border_congr (g h : ℕ → R) (n : ℕ) (H : ∀ m ≤ n, g m = h m) :
    border g n = border h n := by
  have := border_sub g h n fun m hm => H m hm.le
  rw [H n le_rfl, sub_self, mul_zero] at this
  exact sub_eq_zero.mp this

lemma border_even_ring (g : ℕ → R) (n : ℕ) (hn : Even n) (H : ∀ m < n, border g m = g m) :
    g n - border g n = border g n - g n := by
  have h := border_sub (border g) g n H
  rwa [border_border, hn.neg_one_pow, one_mul] at h

lemma border_odd_ring (g h : ℕ → R) (n : ℕ) (hn : Odd n) (H : ∀ m < n, h m = g m) :
    border h n = border g n + g n - h n := by
  have e := border_sub h g n H
  rw [hn.neg_one_pow] at e
  linear_combination e

end Ring

lemma eq_of_sub_eq_sub : ∀ x y : ZMod 3, y - x = x - y → x = y := by decide

lemma odd_solve : ∀ y z t : ZMod 3, y + t - z = z ↔ z = 2 * (y + t) := by decide

/-- At an even position the fixed-point condition follows from the earlier ones. -/
lemma border_even (g : ℕ → ZMod 3) (n : ℕ) (hn : Even n) (H : ∀ m < n, border g m = g m) :
    border g n = g n := by
  exact eq_of_sub_eq_sub _ _ (border_even_ring g n hn H)

/-- At an odd position exactly one digit satisfies the fixed-point condition. -/
lemma border_odd (g h : ℕ → ZMod 3) (n : ℕ) (hn : Odd n) (H : ∀ m < n, h m = g m) :
    border h n = h n ↔ h n = 2 * (border g n + g n) := by
  rw [border_odd_ring g h n hn H]
  exact odd_solve _ _ _

/-! ### From digit lists to functions -/

def fn (l : List ℕ) (j : ℕ) : ZMod 3 := (l.getD j 0 : ℕ)

lemma cast_rule (u v : ℕ) : ((((-(u : ℤ) - (v : ℤ)) % 3).toNat : ℕ) : ZMod 3) = -(u + v) := by
  have h : (0 : ℤ) ≤ (-(u : ℤ) - (v : ℤ)) % 3 := Int.emod_nonneg _ (by norm_num)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
  refine (ZMod.intCast_mod (-(u : ℤ) - (v : ℤ)) 3).trans ?_
  rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_natCast, sub_eq_add_neg]
  exact (neg_add _ _).symm

lemma length_rowAbove (l : List ℕ) : (rowAbove l).length = l.length - 1 := by
  simp [rowAbove]

lemma fn_rowAbove (l : List ℕ) (j : ℕ) (hj : j + 1 < l.length) :
    fn (rowAbove l) j = step (fn l) j := by
  have h1 : j < (rowAbove l).length := by rw [length_rowAbove]; omega
  have h2 : j < l.length := by omega
  simp only [fn, step, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2,
    List.getD_eq_getElem _ _ hj]
  simp only [rowAbove, List.getElem_zipWith, List.getElem_tail]
  exact cast_rule _ _

lemma fn_iter (l : List ℕ) (i : ℕ) : ∀ j, j + i < l.length →
    fn (rowAbove^[i] l) j = (step^[i] (fn l)) j ∧ (rowAbove^[i] l).length = l.length - i := by
  induction i with
  | zero => intro j _; simp
  | succ i ih =>
    intro j hj
    have a := ih j (by omega)
    have b := ih (j + 1) (by omega)
    rw [Function.iterate_succ_apply', step_iter_succ, ← a.1, ← b.1]
    refine ⟨fn_rowAbove _ _ (by rw [a.2]; omega), ?_⟩
    rw [length_rowAbove, a.2]; omega

lemma headD_eq (l : List ℕ) : l.headD 0 = l.getD 0 0 := by cases l <;> rfl

lemma rule_lt (u v : ℕ) : ((-(u : ℤ) - (v : ℤ)) % 3).toNat < 3 := by omega

lemma rowAbove_lt (l : List ℕ) : ∀ x ∈ rowAbove l, x < 3 := by
  intro x hx
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
  simp only [rowAbove, List.getElem_zipWith]
  exact rule_lt _ _

lemma iter_lt (l : List ℕ) (hl : ∀ x ∈ l, x < 3) (i : ℕ) : ∀ x ∈ rowAbove^[i] l, x < 3 := by
  cases i with
  | zero => simpa using hl
  | succ i => rw [Function.iterate_succ_apply']; exact rowAbove_lt _

lemma headD_lt (l : List ℕ) (hl : ∀ x ∈ l, x < 3) : l.headD 0 < 3 := by
  cases l with
  | nil => simp
  | cons a l => exact hl a (by simp)

lemma cast_inj {a b : ℕ} (ha : a < 3) (hb : b < 3) (h : (a : ZMod 3) = b) : a = b := by
  have := (ZMod.natCast_eq_natCast_iff' a b 3).mp h
  omega

/-- A digit word is fixed when it equals the left border, position by position. -/
def Fixed (l : List ℕ) : Prop := ∀ i < l.length, border (fn l) i = fn l i

lemma leftBorder_eq_iff (l : List ℕ) (hl : ∀ x ∈ l, x < 3) : leftBorder l = l ↔ Fixed l := by
  have key : ∀ i < l.length, (((rowAbove^[i] l).headD 0 : ℕ) : ZMod 3) = border (fn l) i := by
    intro i hi
    rw [headD_eq]
    exact (fn_iter l i 0 (by omega)).1
  constructor
  · intro h i hi
    rw [← key i hi]
    have : l.getD i 0 = (rowAbove^[i] l).headD 0 := by
      conv_lhs => rw [← h]
      rw [List.getD_eq_getElem _ _ (by simpa [leftBorder] using hi)]
      simp [leftBorder]
    rw [fn, this]
  · intro h
    refine List.ext_getElem (by simp [leftBorder]) fun i h1 h2 => ?_
    have e := h i h2
    rw [← key i h2, fn, List.getD_eq_getElem _ _ h2] at e
    simpa [leftBorder] using
      cast_inj (headD_lt _ (iter_lt l hl i)) (hl _ (List.getElem_mem h2)) e

lemma ternary_lt (k : ℕ) : ∀ x ∈ ternary k, x < 3 := by
  intro x hx
  exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hx)

lemma leftBorder_lt (l : List ℕ) (hl : ∀ x ∈ l, x < 3) : ∀ x ∈ leftBorder l, x < 3 := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact headD_lt _ (iter_lt l hl i)

lemma mem_A361833 (k : ℕ) : k ∈ A361833 ↔ Fixed (ternary k) := by
  rw [← leftBorder_eq_iff _ (ternary_lt k)]
  have hk : Nat.ofDigits 3 (ternary k).reverse = k := by simp [ternary, Nat.ofDigits_digits]
  constructor
  · intro h
    have h' : Nat.ofDigits 3 (leftBorder (ternary k)).reverse
        = Nat.ofDigits 3 (ternary k).reverse := by rw [hk]; exact h
    have := Nat.ofDigits_inj_of_len_eq (b := 3) (by norm_num) (by simp [leftBorder])
      (fun x hx => leftBorder_lt _ (ternary_lt k) x (List.mem_reverse.mp hx))
      (fun x hx => ternary_lt k x (List.mem_reverse.mp hx)) h'
    exact List.reverse_injective this
  · intro h
    change Nat.ofDigits 3 (leftBorder (ternary k)).reverse = k
    rw [h, hk]

/-! ### Appending a digit -/

lemma ternary_append (m d : ℕ) (hm : 0 < m) (hd : d < 3) :
    ternary (3 * m + d) = ternary m ++ [d] := by
  have : Nat.digits 3 (d + 3 * m) = d :: Nat.digits 3 m :=
    Nat.digits_add 3 (by norm_num) d m hd (Or.inr hm.ne')
  rw [ternary, add_comm, this]; simp [ternary]

lemma fn_append_lt (l : List ℕ) (d j : ℕ) (hj : j < l.length) : fn (l ++ [d]) j = fn l j := by
  rw [fn, fn, List.getD_append _ _ _ _ hj]

lemma fn_append_eq (l : List ℕ) (d : ℕ) : fn (l ++ [d]) l.length = d := by
  simp [fn]

lemma fixed_append (l : List ℕ) (d : ℕ) :
    Fixed (l ++ [d]) ↔ Fixed l ∧ border (fn (l ++ [d])) l.length = d := by
  have e : ∀ i < l.length, border (fn (l ++ [d])) i = border (fn l) i := fun i hi =>
    border_congr _ _ _ fun m hm => fn_append_lt l d m (by omega)
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [← e i hi, ← fn_append_lt l d i hi]; exact h i (by simp; omega)
    · rw [← fn_append_eq l d]; exact h l.length (by simp)
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_or_ge i l.length with hi' | hi'
    · rw [e i hi', fn_append_lt l d i hi']; exact h1 i hi'
    · obtain rfl : i = l.length := by simp at hi; omega
      rw [h2, fn_append_eq]

lemma fixed_append_even (l : List ℕ) (d : ℕ) (hl : Even l.length) :
    Fixed (l ++ [d]) ↔ Fixed l := by
  refine ⟨fun h => ((fixed_append l d).mp h).1, fun h => (fixed_append l d).mpr ⟨h, ?_⟩⟩
  rw [← fn_append_eq l d]
  refine border_even _ _ hl fun m hm => ?_
  rw [fn_append_lt l d m hm, ← h m hm]
  exact border_congr _ _ _ fun j hj => fn_append_lt l d j (by omega)

lemma fixed_append_odd (l : List ℕ) (hl : Odd l.length) (h : Fixed l) :
    ∃ c < 3, ∀ d < 3, Fixed (l ++ [d]) ↔ d = c := by
  set z : ZMod 3 := 2 * (border (fn l) l.length + fn l l.length)
  refine ⟨z.val, ZMod.val_lt z, fun d hd => ?_⟩
  rw [fixed_append, and_iff_right h]
  have := border_odd (fn l) (fn (l ++ [d])) l.length hl fun m hm => fn_append_lt l d m hm
  rw [fn_append_eq] at this
  rw [this]
  constructor
  · intro e
    exact cast_inj hd (ZMod.val_lt z) (by rw [ZMod.natCast_zmod_val]; exact e)
  · rintro rfl
    exact ZMod.natCast_zmod_val z

/-! ### Counting -/

open Classical in
/-- Positive terms of A361833 with `n + 1` ternary digits. -/
noncomputable def S (n : ℕ) : Finset ℕ :=
  (Finset.Ico (3 ^ n) (3 ^ (n + 1))).filter fun k => Fixed (ternary k)

lemma length_ternary {n k : ℕ} (h : 3 ^ n ≤ k ∧ k < 3 ^ (n + 1)) : (ternary k).length = n + 1 := by
  rw [ternary, List.length_reverse]
  exact le_antisymm ((Nat.digits_length_le_iff (by norm_num) k).mpr h.2)
    ((Nat.lt_digits_length_iff (by norm_num) k).mpr h.1)

lemma mem_S {n k : ℕ} : k ∈ S n ↔ (3 ^ n ≤ k ∧ k < 3 ^ (n + 1)) ∧ Fixed (ternary k) := by
  simp [S]

lemma mem_S_succ (n m d : ℕ) (hd : d < 3) :
    3 * m + d ∈ S (n + 1) ↔ m ∈ S n ∧ Fixed (ternary m ++ [d]) := by
  have p : 0 < 3 ^ n := by positivity
  have r : (3 ^ (n + 1) ≤ 3 * m + d ∧ 3 * m + d < 3 ^ (n + 1 + 1)) ↔
      (3 ^ n ≤ m ∧ m < 3 ^ (n + 1)) := by
    rw [pow_succ 3 (n + 1), pow_succ 3 n]; omega
  rw [mem_S, mem_S, r]
  constructor
  · rintro ⟨h, f⟩
    rw [ternary_append m d (by omega) hd] at f
    exact ⟨⟨h, ((fixed_append _ _).mp f).1⟩, f⟩
  · rintro ⟨⟨h, -⟩, f⟩
    rw [ternary_append m d (by omega) hd]
    exact ⟨h, f⟩

lemma card_S_succ (n c : ℕ)
    (H : ∀ m ∈ S n, ((Finset.range 3).filter fun d => 3 * m + d ∈ S (n + 1)).card = c) :
    (S (n + 1)).card = (S n).card * c := by
  have maps : ∀ k ∈ S (n + 1), k / 3 ∈ S n := by
    intro k hk
    rw [← Nat.div_add_mod k 3] at hk
    exact ((mem_S_succ n _ _ (Nat.mod_lt _ (by norm_num))).mp hk).1
  rw [Finset.card_eq_sum_card_fiberwise maps, ← smul_eq_mul]
  refine Finset.sum_const_nat fun m hm => ?_
  rw [← H m hm]
  symm
  refine Finset.card_bij (fun d _ => 3 * m + d) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
    exact ⟨hd.2, by omega⟩
  · intro a _ b _ h; simpa using h
  · intro k hk
    simp only [Finset.mem_filter] at hk
    have e : 3 * m + k % 3 = k := by have := hk.2; omega
    exact ⟨k % 3, by simp [e, hk.1, Nat.mod_lt], e⟩

lemma length_of_mem {n m : ℕ} (hm : m ∈ S n) : (ternary m).length = n + 1 :=
  length_ternary (mem_S.mp hm).1

lemma card_S_even (n : ℕ) (hn : Even (n + 1)) : (S (n + 1)).card = (S n).card * 3 := by
  refine card_S_succ n 3 fun m hm => ?_
  rw [Finset.filter_true_of_mem, Finset.card_range]
  intro d hd
  rw [mem_S_succ n m d (Finset.mem_range.mp hd)]
  exact ⟨hm, (fixed_append_even _ _ (by rwa [length_of_mem hm])).mpr (mem_S.mp hm).2⟩

lemma card_S_odd (n : ℕ) (hn : Odd (n + 1)) : (S (n + 1)).card = (S n).card * 1 := by
  refine card_S_succ n 1 fun m hm => ?_
  obtain ⟨c, hc, h⟩ := fixed_append_odd (ternary m) (by rwa [length_of_mem hm]) (mem_S.mp hm).2
  rw [Finset.card_eq_one]
  refine ⟨c, Finset.ext fun d => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, e⟩
    exact (h d hd).mp ((mem_S_succ n m d hd).mp e).2
  · rintro rfl
    exact ⟨hc, (mem_S_succ n m d hc).mpr ⟨hm, (h d hc).mpr rfl⟩⟩

lemma card_S_zero : (S 0).card = 2 := by
  have : S 0 = {1, 2} := by
    ext k
    rw [mem_S]
    simp only [pow_zero, zero_add, pow_one, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h, -⟩; omega
    · rintro (rfl | rfl) <;> refine ⟨by omega, ?_⟩ <;> intro i hi <;>
        simp [ternary] at hi <;> subst hi <;> rfl
  rw [this]; rfl

theorem card_S (n : ℕ) : (S n).card = 2 * 3 ^ (n / 2) := by
  induction n with
  | zero => simpa using card_S_zero
  | succ n ih =>
    rcases Nat.even_or_odd (n + 1) with h | h
    · rw [card_S_even n h, ih, mul_assoc, ← pow_succ]
      obtain ⟨t, ht⟩ := h
      congr 2; omega
    · rw [card_S_odd n h, ih, mul_one]
      obtain ⟨t, ht⟩ := h
      congr 2; omega

lemma digits_length_iff (k n : ℕ) :
    (Nat.digits 3 k).length = n + 1 ↔ 3 ^ n ≤ k ∧ k < 3 ^ (n + 1) := by
  constructor
  · intro h
    exact ⟨(Nat.lt_digits_length_iff (by norm_num) k).mp (by omega),
      (Nat.digits_length_le_iff (by norm_num) k).mp h.le⟩
  · intro h
    simpa [ternary] using length_ternary h

/-- The count of A361833 in closed form. -/
theorem card_terms (w : ℕ) (hw : 0 < w) :
    {k : ℕ | 0 < k ∧ k ∈ A361833 ∧ (Nat.digits 3 k).length = w}.ncard = 2 * 3 ^ ((w - 1) / 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← card_S n, ← Set.ncard_coe_finset]
  congr 1
  ext k
  have p : 0 < 3 ^ n := by positivity
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_S, mem_A361833, digits_length_iff]
  constructor
  · rintro ⟨-, a, b⟩; exact ⟨b, a⟩
  · rintro ⟨b, a⟩; exact ⟨by omega, a, b⟩

/-! ### Counting ternary palindromes -/

/-- Palindromic words of length `n` over `{0,1,2}`. -/
def pal : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | 1 => (Finset.range 3).image fun a => [a]
  | n + 2 => (Finset.range 3 ×ˢ pal n).image fun p => p.1 :: (p.2 ++ [p.1])

lemma mem_pal : ∀ (n : ℕ) (l : List ℕ),
    l ∈ pal n ↔ l.length = n ∧ (∀ x ∈ l, x < 3) ∧ l.Palindrome
  | 0, l => by
    simp only [pal, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, by simp, List.Palindrome.nil⟩
    · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.mp h
  | 1, l => by
    simp only [pal, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨rfl, by simpa using ha, List.Palindrome.singleton a⟩
    · rintro ⟨h, h3, -⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
      exact ⟨a, h3 a (by simp), rfl⟩
  | n + 2, l => by
    simp only [pal, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨a, m, ⟨ha, hm⟩, rfl⟩
      obtain ⟨h1, h2, h3⟩ := (mem_pal n m).mp hm
      refine ⟨by simp [h1], ?_, h3.cons_concat a⟩
      intro x hx
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact ha
      · exact h2 x hx
      · exact ha
    · rintro ⟨h, h3, hp⟩
      cases hp with
      | nil => simp at h
      | singleton a => simp at h
      | cons_concat a hm =>
        rename_i m
        exact ⟨a, m, ⟨h3 a (by simp), (mem_pal n m).mpr ⟨by simpa using h,
          fun x hx => h3 x (by simp [hx]), hm⟩⟩, rfl⟩

lemma wrap_inj : Function.Injective fun p : ℕ × List ℕ => p.1 :: (p.2 ++ [p.1]) := by
  rintro ⟨a, l⟩ ⟨b, m⟩ h
  simp only [List.cons.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simpa using h

lemma card_pal : ∀ n, (pal n).card = 3 ^ ((n + 1) / 2)
  | 0 => rfl
  | 1 => by
    rw [pal, Finset.card_image_of_injective _ fun a b h => by simpa using h]; rfl
  | n + 2 => by
    rw [pal, Finset.card_image_of_injective _ wrap_inj, Finset.card_product, card_pal n,
      Finset.card_range, ← pow_succ']
    congr 1; omega

/-- Palindromic words with nonzero last (equivalently first) digit. -/
def palNZ : ℕ → Finset (List ℕ)
  | 0 => (Finset.Ico 1 3).image fun a => [a]
  | n + 1 => (Finset.Ico 1 3 ×ˢ pal n).image fun p => p.1 :: (p.2 ++ [p.1])

lemma card_palNZ : ∀ n, (palNZ n).card = 2 * 3 ^ ((n + 1 - 1) / 2)
  | 0 => by
    rw [palNZ, Finset.card_image_of_injective _ fun a b h => by simpa using h]; rfl
  | n + 1 => by
    rw [palNZ, Finset.card_image_of_injective _ wrap_inj, Finset.card_product, card_pal n]; rfl

lemma mem_palNZ (n : ℕ) (l : List ℕ) : l ∈ palNZ n ↔
    l.length = n + 1 ∧ (∀ x ∈ l, x < 3) ∧ l.Palindrome ∧ ∀ h : l ≠ [], l.getLast h ≠ 0 := by
  cases n with
  | zero =>
    simp only [palNZ, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨rfl, by simpa using ha.2, List.Palindrome.singleton a, fun _ => by simp; omega⟩
    · rintro ⟨h, h3, -, h0⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
      have := h0 (by simp)
      simp only [List.getLast_singleton] at this
      exact ⟨a, ⟨by omega, h3 a (by simp)⟩, rfl⟩
  | succ n =>
    have := mem_pal (n + 2) l
    simp only [pal, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists] at this
    simp only [palNZ, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Prod.exists]
    constructor
    · rintro ⟨a, m, ⟨ha, hm⟩, rfl⟩
      obtain ⟨h1, h2, h3⟩ := this.mp ⟨a, m, ⟨ha.2, hm⟩, rfl⟩
      refine ⟨h1, h2, h3, fun _ => ?_⟩
      rw [List.getLast_cons (by simp), List.getLast_append_singleton]
      omega
    · rintro ⟨h1, h2, h3, h0⟩
      obtain ⟨a, m, ⟨ha, hm⟩, rfl⟩ := this.mpr ⟨h1, h2, h3⟩
      have := h0 (by simp)
      rw [List.getLast_cons (by simp), List.getLast_append_singleton] at this
      exact ⟨a, m, ⟨⟨by omega, ha⟩, hm⟩, rfl⟩

/-- A117855 in closed form, the formula given in its OEIS entry. -/
theorem A117855_eq (w : ℕ) (hw : 0 < w) : A117855 w = 2 * 3 ^ ((w - 1) / 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  rw [← card_palNZ n, ← Set.ncard_coe_finset, A117855]
  refine Set.ncard_congr (fun k _ => Nat.digits 3 k) ?_ ?_ ?_
  · rintro k ⟨h0, h1, h2⟩
    exact (mem_palNZ n _).mpr ⟨h1, fun x hx => Nat.digits_lt_base (by norm_num) hx, h2,
      fun h => Nat.getLast_digit_ne_zero 3 h0.ne'⟩
  · intro a b _ _ h; exact Nat.digits.injective 3 h
  · intro l hl
    obtain ⟨h1, h2, h3, h4⟩ := (mem_palNZ n l).mp hl
    have e : Nat.digits 3 (Nat.ofDigits 3 l) = l := Nat.digits_ofDigits 3 (by norm_num) l h2 h4
    refine ⟨Nat.ofDigits 3 l, ⟨?_, by rw [e]; exact h1, by rw [e]; exact h3⟩, e⟩
    rcases Nat.eq_zero_or_pos (Nat.ofDigits 3 l) with h | h
    · rw [h] at e; simp at e; subst e; simp at h1
    · exact h

/-- Sigrist's observation in A361833: for every `w > 0` there are `A117855 w` positive terms with
`w` ternary digits. -/
theorem A361833_count (w : ℕ) (hw : 0 < w) :
    {k : ℕ | 0 < k ∧ k ∈ A361833 ∧ (Nat.digits 3 k).length = w}.ncard = A117855 w := by
  rw [card_terms w hw, A117855_eq w hw]

/-- The first 21 terms agree with the OEIS data. -/
example : (List.range 121).filter (fun k => A361832 k = k) =
    [0, 1, 2, 4, 8, 12, 13, 14, 24, 25, 26, 37, 40, 43, 74, 77, 80, 111, 112, 113, 120] := by decide +kernel

end Mod3TriangleSymmetry

#print axioms Mod3TriangleSymmetry.A361833_count
#print axioms Mod3TriangleSymmetry.card_terms
