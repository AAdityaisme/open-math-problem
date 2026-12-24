-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
OEIS A368427 (Sigrist, 2023): the fixed points of the Christmas-tree-pattern
permutation are exactly the nonzero terms of A088163.

Words are lists of binary digits, most significant first.
-/
import Mathlib

namespace ChristmasTree

/-- The integer with binary digits `w`, most significant first. -/
def val (w : List ℕ) : ℕ := Nat.ofDigits 2 w.reverse

/-- Binary digits of `n`, most significant first. -/
def bin (n : ℕ) : List ℕ := (Nat.digits 2 n).reverse

/-- Knuth's map on one chain (A367508): `c₁` alone gives `c₁0, c₁1`; a longer chain
gives `c₂0, …, c_s0` and then `c₁0, c₁1, …, c_s1`. -/
def children : List (List ℕ) → List (List (List ℕ))
  | [] => []
  | [c] => [[c ++ [0], c ++ [1]]]
  | c₁ :: c₂ :: cs =>
      [(c₂ :: cs).map (· ++ [0]), (c₁ ++ [0]) :: (c₁ :: c₂ :: cs).map (· ++ [1])]

/-- `pattern k` is the Christmas tree pattern of order `k + 1`; order 1 is the chain `0 1`. -/
def pattern : ℕ → List (List (List ℕ))
  | 0 => [[[0], [1]]]
  | k + 1 => (pattern k).flatMap children

/-- A367562: the patterns of orders 1, 2, 3, … read by rows, in decimal (offset 1).
The first `m` orders have at least `m` entries, so they contain the `m`-th one. -/
def A367562 (m : ℕ) : ℕ :=
  (((List.range m).flatMap fun k => (pattern k).flatten).map val).getD (m - 1) 0

/-- A053644: the largest power of 2 not exceeding `n`. -/
def A053644 (n : ℕ) : ℕ := 2 ^ Nat.log 2 n

/-- A368427 (offset 1). -/
def A368427 (n : ℕ) : ℕ := if n = 1 then 1 else A053644 n + A367562 (n - 1)

/-- A088161: `n` rotated one binary place right, less `n` rotated one binary place left. -/
def A088161 (n : ℕ) : ℤ := (val (bin n).rotateRight : ℤ) - val (bin n).rotateLeft

/-- A088163: the zeros of A088161. -/
def A088163 : Set ℕ := {n | A088161 n = 0}

example : (List.range 66).map (fun i => A368427 (i + 1)) =
    [1,2,3,6,4,5,7,12,13,10,14,8,9,11,15,26,24,25,27,28,20,21,29,18,22,30,
     16,17,19,23,31,52,53,50,54,48,49,51,55,56,57,42,58,40,41,43,59,44,60,
     36,37,45,61,34,38,46,62,32,33,35,39,47,63,106,104,105] := by decide +kernel

example : (List.range 700).filter (fun n => A088161 n = 0) =
    [0,1,2,3,7,10,15,31,42,63,127,170,255,511,682] := by decide +kernel

/-! ### Words -/

@[simp] lemma val_nil : val [] = 0 := rfl

@[simp] lemma val_snoc (w : List ℕ) (c : ℕ) : val (w ++ [c]) = 2 * val w + c := by
  simp [val, Nat.ofDigits_cons]; ring

lemma val_cons (c : ℕ) (w : List ℕ) : val (c :: w) = 2 ^ w.length * c + val w := by
  simp [val, Nat.ofDigits_append]; ring

lemma val_lt {w : List ℕ} (h : ∀ d ∈ w, d < 2) : val w < 2 ^ w.length := by
  have := Nat.ofDigits_lt_base_pow_length (b := 2) (l := w.reverse) (by norm_num)
    (by simpa using h)
  simpa [val] using this

lemma bin_val {w : List ℕ} (h : ∀ d ∈ w, d < 2) : bin (2 ^ w.length + val w) = 1 :: w := by
  have e : 2 ^ w.length + val w = Nat.ofDigits 2 (1 :: w).reverse := by
    have := val_cons 1 w
    simp only [val] at this ⊢
    omega
  rw [bin, e, Nat.digits_ofDigits 2 (by norm_num)]
  · simp
  · intro d hd
    simp only [List.mem_reverse, List.mem_cons] at hd
    rcases hd with rfl | hd
    · norm_num
    · exact h d hd
  · simp

/-! ### State of a word: `(index in its row, entries after it, position - value)` -/

def step (s : ℕ × ℕ × ℤ) (c : ℕ) : ℕ × ℕ × ℤ :=
  if c = 0 then
    if s.1 = 0 then (0, s.2.1 + 1, 2 * s.2.2 + s.2.1)
    else (s.1 - 1, s.2.1, 2 * s.2.2 - (s.1 + 1))
  else (s.1 + 1, s.2.1, 2 * s.2.2 + s.2.1)

def st (w : List ℕ) : ℕ × ℕ × ℤ := w.foldl step (0, 0, 0)

@[simp] lemma st_snoc (w : List ℕ) (c : ℕ) : st (w ++ [c]) = step (st w) c := by
  simp [st]

/-- `0(10)^m`. -/
def alt : ℕ → List ℕ
  | 0 => [0]
  | m + 1 => alt m ++ [1] ++ [0]

def Special (w : List ℕ) : Prop := (∃ k, w = List.replicate k 1) ∨ ∃ m, w = alt m

lemma st_ones (k : ℕ) : st (List.replicate k 1) = (k, 0, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ', st_snoc, ih]; simp [step]

lemma st_alt (m : ℕ) : st (alt m) = (0, 1, 0) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [alt, st_snoc, st_snoc, ih]; simp [step]

lemma st_inv (w : List ℕ) (h : ∀ d ∈ w, d < 2) :
    (∃ k, w = List.replicate k 1) ∨ (∃ m, w = alt m) ∨ (∃ m, w = alt m ++ [1]) ∨
    (1 ≤ (st w).2.1 ∧ ((st w).1 : ℤ) + 1 ≤ (st w).2.2) ∨
    (st w).2.2 ≤ -((st w).2.1 + 1 : ℤ) := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl ⟨0, rfl⟩
  | append_singleton w c ih =>
    have hc : c = 0 ∨ c = 1 := by have := h c (by simp); omega
    rcases ih (fun d hd => h d (by simp [hd])) with ⟨k, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | h1 | h1
    · rcases hc with rfl | rfl
      · rcases k with _ | k
        · exact Or.inr (Or.inl ⟨0, rfl⟩)
        · right; right; right; right
          rw [st_snoc, st_ones]; simp [step]
      · exact Or.inl ⟨k + 1, by rw [List.replicate_succ']⟩
    · rcases hc with rfl | rfl
      · right; right; right; left
        rw [st_snoc, st_alt]; simp [step]
      · exact Or.inr (Or.inr (Or.inl ⟨m, rfl⟩))
    · rcases hc with rfl | rfl
      · exact Or.inr (Or.inl ⟨m + 1, rfl⟩)
      · right; right; right; left
        rw [st_snoc, st_snoc, st_alt]; simp [step]
    · right; right; right; left
      rw [st_snoc]
      generalize st w = s at h1
      obtain ⟨i, j, D⟩ := s
      simp only at h1
      rcases hc with rfl | rfl
      · by_cases hi : i = 0
        · subst hi; simp [step]; omega
        · simp [step, hi]; omega
      · simp [step]; omega
    · right; right; right; right
      rw [st_snoc]
      generalize st w = s at h1
      obtain ⟨i, j, D⟩ := s
      simp only at h1
      rcases hc with rfl | rfl
      · by_cases hi : i = 0
        · subst hi; simp [step]; omega
        · simp [step, hi]; omega
      · simp [step]; omega

/-- Position equals value exactly for `1^k` and `0(10)^m`. -/
lemma st_zero_iff (w : List ℕ) (h : ∀ d ∈ w, d < 2) : (st w).2.2 = 0 ↔ Special w := by
  constructor
  · intro h0
    rcases st_inv w h with h1 | h1 | ⟨m, rfl⟩ | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · rw [st_snoc, st_alt] at h0; simp [step] at h0
    · omega
    · omega
  · rintro (⟨k, rfl⟩ | ⟨m, rfl⟩)
    · rw [st_ones]
    · rw [st_alt]

/-! ### The state is the true position -/

def RowOK (T : ℕ) (r : List (List ℕ)) : Prop :=
  ∀ i (h : i < r.length), st r[i] = (i, r.length - 1 - i, ((T + i : ℕ) : ℤ) - val r[i])

def Good : ℕ → List (List (List ℕ)) → Prop
  | _, [] => True
  | T, r :: rs => r ≠ [] ∧ RowOK T r ∧ Good (T + r.length) rs

lemma rowOK_low {T : ℕ} {c : List ℕ} {l : List (List ℕ)} (h : RowOK T (c :: l)) :
    RowOK (2 * T) (l.map (· ++ [0])) := by
  intro i hi
  simp only [List.length_map] at hi
  have := h (i + 1) (by simpa using hi)
  simp only [List.getElem_cons_succ, List.length_cons] at this
  simp only [List.getElem_map, st_snoc, this, step, val_snoc, List.length_map]
  simp only [ite_true, Nat.succ_ne_zero, ite_false, Prod.mk.injEq]
  refine ⟨by omega, by omega, ?_⟩
  push_cast; ring

lemma rowOK_high {T : ℕ} {c : List ℕ} {l : List (List ℕ)} (h : RowOK T (c :: l)) :
    RowOK (2 * T + l.length) ((c ++ [0]) :: (c :: l).map (· ++ [1])) := by
  intro i hi
  rcases i with _ | i
  · have := h 0 (by simp)
    simp only [List.getElem_cons_zero, List.length_cons] at this
    simp only [List.getElem_cons_zero, st_snoc, this, step, val_snoc]
    simp
    ring
  · have hi' : i < (c :: l).length := by simpa using hi
    have := h i hi'
    simp only [List.getElem_cons_succ, List.getElem_map, st_snoc, this, step, val_snoc]
    have hl : i ≤ l.length := by simp at hi'; omega
    simp only [one_ne_zero, ite_false, Prod.mk.injEq, List.length_cons, List.length_map]
    refine ⟨trivial, by omega, ?_⟩
    rw [show l.length + 1 - 1 - i = l.length - i by omega, Nat.cast_sub hl]
    push_cast; ring

lemma good_step (rows : List (List (List ℕ))) :
    ∀ T, Good T rows → Good (2 * T) (rows.flatMap children) := by
  induction rows with
  | nil => intro T _; trivial
  | cons r rs ih =>
    rintro T ⟨hr, h, hrs⟩
    have hrest := ih _ hrs
    match r, hr, h, hrest with
    | [c], _, h, hrest =>
      have hb := rowOK_high h
      refine ⟨by simp, by simpa using hb, ?_⟩
      rw [List.length_singleton, Nat.mul_add] at hrest
      exact hrest
    | c₁ :: c₂ :: cs, _, h, hrest =>
      refine ⟨by simp, rowOK_low h, by simp, by simpa using rowOK_high h, ?_⟩
      have e : 2 * T + ((c₂ :: cs).map (· ++ [0])).length +
          ((c₁ ++ [0]) :: (c₁ :: c₂ :: cs).map (· ++ [1])).length =
          2 * (T + (c₁ :: c₂ :: cs).length) := by simp; ring
      rw [← e] at hrest
      exact hrest

lemma good_pattern (k : ℕ) : Good 0 (pattern k) := by
  induction k with
  | zero =>
    refine ⟨by simp, ?_, trivial⟩
    intro i hi
    have : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases this with rfl | rfl <;> simp [st, step, val]
  | succ k ih => exact good_step _ 0 ih

lemma good_flatten (rows : List (List (List ℕ))) :
    ∀ T, Good T rows → ∀ t (h : t < rows.flatten.length),
      (st rows.flatten[t]).2.2 = ((T + t : ℕ) : ℤ) - val rows.flatten[t] := by
  induction rows with
  | nil => intro T _ t h; simp at h
  | cons r rs ih =>
    rintro T ⟨_, h, hrs⟩ t ht
    simp only [List.flatten_cons] at ht ⊢
    by_cases hc : t < r.length
    · rw [List.getElem_append_left hc, h t hc]
    · push Not at hc
      rw [List.getElem_append_right hc, ih _ hrs]
      congr 2; omega

/-! ### Order `k + 1` lists every word of length `k + 1` once -/

lemma good_ne_nil {rows : List (List (List ℕ))} : ∀ {T}, Good T rows → ∀ r ∈ rows, r ≠ [] := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    rintro T ⟨h1, _, h3⟩ r' hr'
    rcases List.mem_cons.1 hr' with rfl | h
    · exact h1
    · exact ih h3 _ h

lemma mem_children {r : List (List ℕ)} (w : List ℕ) :
    w ∈ (children r).flatten ↔ ∃ u ∈ r, w = u ++ [0] ∨ w = u ++ [1] := by
  match r with
  | [] => simp [children]
  | [c] => simp [children]
  | c₁ :: c₂ :: cs => simp [children]; aesop

lemma mem_pattern (k : ℕ) : ∀ w : List ℕ,
    w ∈ (pattern k).flatten ↔ w.length = k + 1 ∧ ∀ d ∈ w, d < 2 := by
  induction k with
  | zero =>
    intro w
    constructor
    · intro h
      simp [pattern] at h
      rcases h with rfl | rfl <;> simp
    · rintro ⟨h1, h2⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h1
      have := h2 a (by simp)
      have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl <;> simp [pattern]
  | succ k ih =>
    intro w
    have key : w ∈ (pattern (k + 1)).flatten ↔
        ∃ u ∈ (pattern k).flatten, w = u ++ [0] ∨ w = u ++ [1] := by
      have : w ∈ (pattern (k + 1)).flatten ↔ ∃ r ∈ pattern k, w ∈ (children r).flatten := by
        simp only [pattern, List.mem_flatten, List.mem_flatMap]
        constructor
        · rintro ⟨l, ⟨r, hr, hl⟩, hw⟩; exact ⟨r, hr, l, hl, hw⟩
        · rintro ⟨r, hr, l, hl, hw⟩; exact ⟨l, ⟨r, hr, hl⟩, hw⟩
      rw [this]
      simp only [List.mem_flatten]
      constructor
      · rintro ⟨r, hr, h⟩
        obtain ⟨u, hu, h⟩ := (mem_children w).1 (List.mem_flatten.2 h)
        exact ⟨u, ⟨r, hr, hu⟩, h⟩
      · rintro ⟨u, ⟨r, hr, hu⟩, h⟩
        exact ⟨r, hr, List.mem_flatten.1 ((mem_children w).2 ⟨u, hu, h⟩)⟩
    rw [key]
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨h1, h2⟩ := (ih u).1 hu
      rcases h with rfl | rfl <;>
      · refine ⟨by simp [h1], ?_⟩
        intro d hd
        rcases List.mem_append.1 hd with h | h
        · exact h2 d h
        · simp at h; omega
    · rintro ⟨h1, h2⟩
      rcases List.eq_nil_or_concat w with rfl | ⟨u, c, rfl⟩
      · simp at h1
      · have hc := h2 c (by simp)
        refine ⟨u, (ih u).2 ⟨by simpa using h1, fun d hd => h2 d (by simp [hd])⟩, ?_⟩
        have : c = 0 ∨ c = 1 := by omega
        rcases this with rfl | rfl <;> simp

lemma length_children (r : List (List ℕ)) : (children r).flatten.length = 2 * r.length := by
  match r with
  | [] => simp [children]
  | [c] => simp [children]
  | c₁ :: c₂ :: cs => simp [children]; ring

lemma length_step (rows : List (List (List ℕ))) :
    (rows.flatMap children).flatten.length = 2 * rows.flatten.length := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons, List.flatten_append, List.length_append, ih, length_children]
    simp only [List.flatten_cons, List.length_append]; ring

lemma length_pattern (k : ℕ) : (pattern k).flatten.length = 2 ^ (k + 1) := by
  induction k with
  | zero => simp [pattern]
  | succ k ih => rw [pattern, length_step, ih]; ring

/-! ### Reading all orders in a row -/

def upTo (m : ℕ) : List (List ℕ) := (List.range m).flatMap fun k => (pattern k).flatten

lemma upTo_succ (m : ℕ) : upTo (m + 1) = upTo m ++ (pattern m).flatten := by
  simp [upTo, List.range_succ]

lemma length_upTo (m : ℕ) : (upTo m).length + 2 = 2 ^ (m + 1) := by
  induction m with
  | zero => simp [upTo]
  | succ m ih => rw [upTo_succ, List.length_append, length_pattern, pow_succ 2 (m + 1)]; omega

lemma upTo_prefix {a b : ℕ} (h : a ≤ b) : upTo a <+: upTo b := by
  induction b, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ b _ ih => exact ih.trans (by rw [upTo_succ]; exact List.prefix_append _ _)

lemma A368427_eq (k t : ℕ) (ht : t < (pattern k).flatten.length) :
    A368427 (2 ^ (k + 1) + t) = 2 ^ (k + 1) + val (pattern k).flatten[t] := by
  have ht' : t < 2 ^ (k + 1) := by rwa [length_pattern] at ht
  have hk : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have hlog : Nat.log 2 (2 ^ (k + 1) + t) = k + 1 :=
    (Nat.log_eq_iff (Or.inl (by omega))).2 ⟨by omega, by rw [pow_succ 2 (k + 1)]; omega⟩
  rw [A368427, ite_eq_right (by omega), A053644, hlog]
  congr 1
  have hu := length_upTo k
  have hi : (upTo k).length + t < (upTo (k + 1)).length := by
    rw [upTo_succ, List.length_append]; omega
  have hp := upTo_prefix (a := k + 1) (b := 2 ^ (k + 1) + t - 1) (by omega)
  have hget : (upTo (2 ^ (k + 1) + t - 1))[(upTo k).length + t]? =
      some (pattern k).flatten[t] := by
    obtain ⟨s, hs⟩ := hp
    rw [← hs, List.getElem?_append_left hi, upTo_succ,
      List.getElem?_append_right (by omega)]
    simp
  change ((upTo (2 ^ (k + 1) + t - 1)).map val).getD _ 0 = _
  rw [show 2 ^ (k + 1) + t - 1 - 1 = (upTo k).length + t by omega, List.getD_eq_getElem?_getD,
    List.getElem?_map, hget]
  rfl

/-! ### A088163 in words -/

lemma val_inj {u v : List ℕ} (hl : u.length = v.length) (hu : ∀ d ∈ u, d < 2)
    (hv : ∀ d ∈ v, d < 2) (h : val u = val v) : u = v := by
  have := Nat.ofDigits_inj_of_len_eq (b := 2) (by norm_num) (L1 := u.reverse) (L2 := v.reverse)
    (by simpa using hl) (by simpa using hu) (by simpa using hv) h
  exact List.reverse_injective this

lemma alt_cons (m : ℕ) : alt (m + 1) = 0 :: 1 :: alt m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : alt (m + 1 + 1) = alt (m + 1) ++ [1] ++ [0] := rfl
    have h2 : alt (m + 1) = alt m ++ [1] ++ [0] := rfl
    rw [h1, ih]; simp only [List.cons_append]; rw [← h2, ih]

lemma alt_shift (m : ℕ) : alt m ++ [1, 0] = 0 :: 1 :: alt m := by
  rw [← alt_cons]; simp [alt]

lemma period (n : ℕ) : ∀ (w : List ℕ) (c : ℕ), w.length ≤ n → c < 2 →
    c :: 1 :: w = w ++ [1, c] → Special w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w c hn hc h
    match w with
    | [] => exact Or.inl ⟨0, rfl⟩
    | [x] =>
      have hx : c = x := by simpa using (List.cons.inj h).1
      subst hx
      have : c = 0 ∨ c = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
    | x :: y :: t =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, h⟩ := h
      have hs := ih t.length (by simp at hn; omega) t c le_rfl hc h
      have hc' : c = 0 ∨ c = 1 := by omega
      rcases hs with ⟨k, rfl⟩ | ⟨m, rfl⟩
      · rcases hc' with rfl | rfl
        · rcases k with _ | k
          · simp at h
          · simp [List.replicate_succ] at h
        · exact Or.inl ⟨k + 2, by simp [List.replicate_succ]⟩
      · rcases hc' with rfl | rfl
        · exact Or.inr ⟨m + 1, (alt_cons m).symm⟩
        · rcases m with _ | m
          · simp [alt] at h
          · simp [alt_cons] at h

lemma mem_A088163_iff {w : List ℕ} (h : ∀ d ∈ w, d < 2) :
    2 ^ w.length + val w ∈ A088163 ↔ Special w := by
  rw [A088163, Set.mem_ofPred_eq, A088161, bin_val h, sub_eq_zero, Nat.cast_inj]
  rcases List.eq_nil_or_concat w with rfl | ⟨u, c, hw⟩
  · simp [List.rotateLeft, List.rotateRight]
    exact Or.inl ⟨0, rfl⟩
  · rw [List.concat_eq_append] at hw
    subst hw
    have hc : c < 2 := h c (by simp)
    have hu : ∀ d ∈ u, d < 2 := fun d hd => h d (by simp [hd])
    have hL : (1 :: (u ++ [c])).rotateLeft = (u ++ [c]) ++ [1] := by
      simp [List.rotateLeft]
    have hR : (1 :: (u ++ [c])).rotateRight = c :: 1 :: u := by
      have : (1 :: (u ++ [c])) = (1 :: u) ++ [c] := by simp
      simp only [this, List.rotateRight, List.length_append, List.length_cons, List.length_nil]
      rw [ite_eq_right (by omega), show u.length + 1 + (0 + 1) - 1 % (u.length + 1 + (0 + 1))
        = (1 :: u).length by rw [Nat.mod_eq_of_lt (by omega)]; simp]
      rw [List.drop_left, List.take_left]; rfl
    rw [hL, hR]
    have e : val (c :: 1 :: u) = val (u ++ [c] ++ [1]) ↔ c :: 1 :: u = u ++ [c] ++ [1] := by
      refine ⟨val_inj (by simp) ?_ ?_, fun h => by rw [h]⟩
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | rfl | hd
        · exact hc
        · norm_num
        · exact hu d hd
      · intro d hd
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with (hd | rfl) | rfl
        · exact hu d hd
        · exact hc
        · norm_num
    rw [e]
    constructor
    · intro h1
      refine period _ (u ++ [c]) c le_rfl hc ?_
      rw [show c :: 1 :: (u ++ [c]) = (c :: 1 :: u) ++ [c] by simp, h1]; simp
    · intro hs
      have h2 : c :: 1 :: (u ++ [c]) = (u ++ [c]) ++ [1, c] := by
        rcases hs with ⟨k, hk⟩ | ⟨m, hm⟩
        · have hc1 : c = 1 := List.eq_of_mem_replicate (n := k) (by rw [← hk]; simp)
          subst hc1
          rw [hk, show ([1, 1] : List ℕ) = List.replicate 2 1 from rfl,
            List.replicate_append_replicate]
          simp [List.replicate_succ]
        · have hc0 : c = 0 := by
            have hl := congrArg List.getLast? hm
            rcases m with _ | m <;> simpa [alt] using hl
          subst hc0
          rw [hm, alt_shift]
      have h3 : (c :: 1 :: u) ++ [c] = (u ++ [c] ++ [1]) ++ [c] := by simpa using h2
      exact List.append_cancel_right h3

lemma exists_word (k : ℕ) : ∀ t < 2 ^ k, ∃ w : List ℕ, w.length = k ∧ (∀ d ∈ w, d < 2) ∧ val w = t := by
  induction k with
  | zero => intro t ht; exact ⟨[], rfl, by simp, by simp at ht; simp [ht]⟩
  | succ k ih =>
    intro t ht
    obtain ⟨w, h1, h2, h3⟩ := ih (t / 2) (by rw [pow_succ] at ht; omega)
    refine ⟨w ++ [t % 2], by simp [h1], ?_, by rw [val_snoc, h3]; omega⟩
    intro d hd
    rcases List.mem_append.1 hd with h | h
    · exact h2 d h
    · simp at h; omega

/-! ### Main theorem -/

/-- Sigrist's conjecture in A368427: "A088163 \ {0} corresponds to the fixed points." -/
theorem fixedPoints_eq : {n : ℕ | 1 ≤ n ∧ A368427 n = n} = A088163 \ {0} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases Nat.eq_or_lt_of_le hn with rfl | hn1
  · have : (1 : ℕ) ∈ A088163 := by
      have := (mem_A088163_iff (w := []) (by simp)).2 (Or.inl ⟨0, rfl⟩)
      simpa using this
    simp [this, A368427]
  obtain ⟨k, hk⟩ : ∃ k, Nat.log 2 n = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.log_pos (by norm_num) hn1).ne'
  have h1 : 2 ^ (k + 1) ≤ n := hk ▸ Nat.pow_log_le_self 2 (by omega)
  have h2 : n < 2 ^ (k + 1 + 1) := hk ▸ Nat.lt_pow_succ_log_self (by norm_num) n
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h1
  have ht : t < (pattern k).flatten.length := by
    rw [length_pattern]; rw [pow_succ 2 (k + 1)] at h2; omega
  have hD := good_flatten _ 0 (good_pattern k) t ht
  rw [A368427_eq k t ht]
  obtain ⟨hwl, hwd⟩ := (mem_pattern k _).1 (List.getElem_mem ht)
  have hz := st_zero_iff _ hwd
  have hm := mem_A088163_iff hwd
  rw [hwl] at hm
  constructor
  · rintro ⟨_, h⟩
    have hv : val (pattern k).flatten[t] = t := by omega
    rw [hv] at hm hD
    exact ⟨hm.2 (hz.1 (by rw [hD]; simp)), by omega⟩
  · rintro ⟨h, _⟩
    refine ⟨by omega, ?_⟩
    obtain ⟨w, hl, hd, hv⟩ := exists_word (k + 1) t (by rwa [length_pattern] at ht)
    obtain ⟨t', ht', hw⟩ := List.getElem_of_mem ((mem_pattern k w).2 ⟨hl, hd⟩)
    have hs : Special w := (mem_A088163_iff hd).1 (by rwa [hl, hv])
    have h0 := good_flatten _ 0 (good_pattern k) t' ht'
    rw [hw, (st_zero_iff w hd).2 hs, hv] at h0
    obtain rfl : t' = t := by omega
    rw [hw, hv]

end ChristmasTree

#print axioms ChristmasTree.fixedPoints_eq
