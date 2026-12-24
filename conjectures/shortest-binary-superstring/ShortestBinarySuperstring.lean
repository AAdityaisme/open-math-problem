-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# OEIS A056744: the least number whose binary expansion contains those of `1, …, n`

Three of the four conjectures stated in the entry in 2021:

* `smith_pred`       : `a(2^k - 1) = 2 a(2^k - 2) + 2^(k-1)`            (Davis Smith)
* `smith_succ`       : `a(2^k + 1) = 2^(k + ⌊log₂ a(2^k)⌋) + a(2^k)`    (Davis Smith)
* `schoenfield_ones` : `a(n)` has exactly `⌈n/2⌉` ones iff `2^m - 7 ≤ n ≤ 2^m + 6` for some
  `m ≥ 3`                                                              (Jon E. Schoenfield)

The fourth (for `n > 1`, `a(n)` begins with the expansion of `2^⌊log₂(n-1)⌋ + 1`) is proved here
only for `n = 2^k + 1` (`smith_prefix_succ`).
-/

namespace ShortestBinarySuperstring

/-- `N` contains the binary expansions of `1, …, n` as substrings. (`Nat.digits` lists digits from
the least significant one; both sides are reversed, so contiguous containment is unchanged.) -/
def Covers (n N : ℕ) : Prop := ∀ m, 1 ≤ m → m ≤ n → Nat.digits 2 m <:+: Nat.digits 2 N

/-- A056744: the smallest number whose binary expansion contains those of `1, …, n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {N | Covers n N}

/-- Number of 1-bits. -/
def ones (N : ℕ) : ℕ := (Nat.digits 2 N).count 1

/-- Delete the leading 1 (and the zeros after it). -/
def bord (m : ℕ) : ℕ := m - 2 ^ (Nat.size m - 1)

/-- The expansion of `v` is a prefix of that of `x`. -/
def Pre (v x : ℕ) : Prop := ∃ i, x / 2 ^ i = v

lemma form (N : ℕ) (h : N ≠ 0) : ∃ s r, r < 2 ^ s ∧ N = 2 ^ s + r := by
  refine ⟨Nat.log 2 N, N - 2 ^ Nat.log 2 N, ?_, ?_⟩
  · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) N
    rw [pow_succ] at this; omega
  · have := Nat.pow_log_le_self 2 h; omega

lemma size_form {s r : ℕ} (h : r < 2 ^ s) : Nat.size (2 ^ s + r) = s + 1 := by
  apply le_antisymm
  · rw [Nat.size_le, pow_succ]; omega
  · exact Nat.lt_size.2 (by omega)

lemma bord_form {s r : ℕ} (h : r < 2 ^ s) : bord (2 ^ s + r) = r := by
  simp [bord, size_form h]

lemma bord_lt {N : ℕ} (h : N ≠ 0) : bord N < N := by
  obtain ⟨s, r, hr, rfl⟩ := form N h
  rw [bord_form hr]; have := Nat.two_pow_pos s; omega

lemma digits_form (s : ℕ) : ∀ r, r < 2 ^ s →
    ∃ j, Nat.digits 2 (2 ^ s + r) = Nat.digits 2 r ++ List.replicate j 0 ++ [1] := by
  induction s with
  | zero => intro r hr; exact ⟨0, by simp at hr; subst hr; simp⟩
  | succ s ih =>
    intro r hr
    obtain ⟨j, hj⟩ := ih (r / 2) (by rw [pow_succ] at hr; omega)
    have h1 : Nat.digits 2 (2 ^ (s + 1) + r) = (r % 2) :: Nat.digits 2 (2 ^ s + r / 2) := by
      rw [Nat.digits_def' (by norm_num) (by positivity)]
      congr 1
      · rw [pow_succ]; omega
      · congr 1; rw [pow_succ]; omega
    rw [h1, hj]
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0; exact ⟨j + 1, by simp [List.replicate_succ]⟩
    · exact ⟨j, by rw [Nat.digits_def' (b := 2) (by norm_num) h0]; simp⟩

lemma ones_form {s r : ℕ} (h : r < 2 ^ s) : ones (2 ^ s + r) = ones r + 1 := by
  obtain ⟨j, hj⟩ := digits_form s r h
  unfold ones; rw [hj]; simp [List.count_append, List.count_replicate]

lemma suffix_iff_pre {m N : ℕ} (hm : m ≠ 0) : Nat.digits 2 m <:+ Nat.digits 2 N ↔ Pre m N := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A.length, ?_⟩
    have h := congrArg (Nat.ofDigits 2) hA
    rw [Nat.ofDigits_append, Nat.ofDigits_digits, Nat.ofDigits_digits] at h
    have hlt : Nat.ofDigits 2 A < 2 ^ A.length := by
      apply Nat.ofDigits_lt_base_pow_length (by norm_num)
      intro x hx
      exact Nat.digits_lt_base (b := 2) (m := N) (by norm_num) (by rw [← hA]; simp [hx])
    rw [← h, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
  · rintro ⟨i, hi⟩
    subst hi
    induction i with
    | zero => simp
    | succ i ih =>
      have h2 : N / 2 ^ (i + 1) = N / 2 ^ i / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [h2] at hm ⊢
      refine List.IsSuffix.trans ?_ (ih (by intro h; simp [h] at hm))
      rw [Nat.digits_def' (b := 2) (n := N / 2 ^ i) (by norm_num) (by
        rcases Nat.eq_zero_or_pos (N / 2 ^ i) with h | h
        · rw [h] at hm; simp at hm
        · exact h)]
      exact List.suffix_cons _ _

lemma digits_last {m : ℕ} (hm : m ≠ 0) : ∃ A, Nat.digits 2 m = A ++ [1] := by
  obtain ⟨s, r, hr, rfl⟩ := form m hm
  obtain ⟨j, hj⟩ := digits_form s r hr
  exact ⟨_, hj⟩

lemma infix_zeros {m : ℕ} (hm : m ≠ 0) (l : List ℕ) (j : ℕ) :
    Nat.digits 2 m <:+: l ++ List.replicate j 0 ↔ Nat.digits 2 m <:+: l := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ', ← List.append_assoc, List.infix_concat_iff, ih]
    constructor
    · rintro (h | h)
      · obtain ⟨A, hA⟩ := digits_last hm
        rw [hA] at h
        obtain ⟨t, ht⟩ := h
        rw [← List.append_assoc] at ht
        have := (List.append_inj' ht rfl).2
        simp at this
      · exact h
    · exact Or.inr

/-- Substring containment, read off the tails `N, bord N, bord (bord N), …`. -/
lemma infix_iff {m N : ℕ} (hm : m ≠ 0) (hN : N ≠ 0) :
    Nat.digits 2 m <:+: Nat.digits 2 N ↔ Pre m N ∨ Nat.digits 2 m <:+: Nat.digits 2 (bord N) := by
  rw [← suffix_iff_pre hm]
  obtain ⟨s, r, hr, rfl⟩ := form N hN
  obtain ⟨j, hj⟩ := digits_form s r hr
  rw [bord_form hr, hj, List.infix_concat_iff, infix_zeros hm]

lemma not_infix_zero {m : ℕ} (hm : m ≠ 0) : ¬ Nat.digits 2 m <:+: Nat.digits 2 0 := by
  obtain ⟨A, hA⟩ := digits_last hm
  simp [hA]

lemma pre_refl (x : ℕ) : Pre x x := ⟨0, by simp⟩

lemma pre_trans {u v x : ℕ} (h : Pre u v) (h' : Pre v x) : Pre u x := by
  obtain ⟨i, rfl⟩ := h; obtain ⟨j, rfl⟩ := h'
  exact ⟨j + i, by rw [pow_add, Nat.div_div_eq_div_mul]⟩

lemma pre_total {u v x : ℕ} (h : Pre u x) (h' : Pre v x) : Pre u v ∨ Pre v u := by
  obtain ⟨i, rfl⟩ := h; obtain ⟨j, rfl⟩ := h'
  rcases le_total i j with hij | hij
  · right; exact ⟨j - i, by rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega⟩
  · left; exact ⟨i - j, by rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega⟩

/-- Prefix in normal form: a nonzero prefix of `2^s + r` is `2^(s-i) + r / 2^i`. -/
lemma pre_form {s r v : ℕ} (hr : r < 2 ^ s) (hv : v ≠ 0) (h : Pre v (2 ^ s + r)) :
    ∃ i ≤ s, v = 2 ^ (s - i) + r / 2 ^ i ∧ r / 2 ^ i < 2 ^ (s - i) := by
  obtain ⟨i, hi⟩ := h
  have his : i ≤ s := by
    by_contra hc
    apply hv; rw [← hi]; apply Nat.div_eq_of_lt
    have : 2 ^ (s + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this; omega
  have e : 2 ^ s = 2 ^ i * 2 ^ (s - i) := by rw [← pow_add]; congr 1; omega
  refine ⟨i, his, ?_, ?_⟩
  · rw [← hi, e, Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.add_comm]
  · apply Nat.div_lt_of_lt_mul; rw [← e]; exact hr

lemma pre_bord {v x : ℕ} (hx : x ≠ 0) (hv : v ≠ 0) (h : Pre v x) : Pre (bord v) (bord x) := by
  obtain ⟨s, r, hr, rfl⟩ := form x hx
  obtain ⟨i, -, rfl, hlt⟩ := pre_form hr hv h
  rw [bord_form hr, bord_form hlt]; exact ⟨i, rfl⟩

lemma pre_le {v x : ℕ} (h : Pre v x) : v ≤ x := by
  obtain ⟨i, rfl⟩ := h; exact Nat.div_le_self _ _

lemma pre_size {v x : ℕ} (h : Pre v x) : Nat.size v ≤ Nat.size x := Nat.size_le_size (pre_le h)

lemma pre_eq_of_size {v x : ℕ} (hv : v ≠ 0) (h : Pre v x) (hs : Nat.size x ≤ Nat.size v) : v = x := by
  have hx : x ≠ 0 := by have := pre_le h; omega
  obtain ⟨s, r, hr, rfl⟩ := form x hx
  obtain ⟨i, hi, rfl, hlt⟩ := pre_form hr hv h
  rw [size_form hr, size_form hlt] at hs
  have : i = 0 := by omega
  subst this; simp

/-- Gap of a word: its leading 1 and the zeros that follow. -/
def gap (c : ℕ) : ℕ := Nat.size c - Nat.size (bord c)

lemma size_bord_lt {c : ℕ} (hc : c ≠ 0) : Nat.size (bord c) < Nat.size c := by
  obtain ⟨s, r, hr, rfl⟩ := form c hc
  rw [bord_form hr, size_form hr]; have := Nat.size_le.2 hr; omega

lemma gap_le {c x : ℕ} (hc : c ≠ 0) (h : Pre c x) : gap c ≤ gap x := by
  have hx : x ≠ 0 := by have := pre_le h; omega
  obtain ⟨s, r, hr, rfl⟩ := form x hx
  obtain ⟨i, hi, rfl, hlt⟩ := pre_form hr hc h
  unfold gap
  rw [bord_form hr, bord_form hlt, size_form hr, size_form hlt]
  rcases Nat.eq_zero_or_pos (r / 2 ^ i) with h0 | h0
  · rw [h0]; simp only [Nat.size_zero]
    have : r < 2 ^ i := by
      rcases Nat.div_eq_zero_iff.1 h0 with h | h
      · exact absurd h (by positivity)
      · exact h
    have := Nat.size_le.2 this
    omega
  · obtain ⟨p, q, hq, hpq⟩ := form (r / 2 ^ i) h0.ne'
    have h1 : 2 ^ (p + i) ≤ r := by
      rw [pow_add]; have := Nat.div_mul_le_self r (2 ^ i)
      calc 2 ^ p * 2 ^ i ≤ (r / 2 ^ i) * 2 ^ i := Nat.mul_le_mul_right _ (by omega)
        _ ≤ r := this
    have h2 : r < 2 ^ (p + i + 1) := by
      have : r / 2 ^ i < 2 ^ (p + 1) := by rw [pow_succ]; omega
      have := (Nat.div_lt_iff_lt_mul (by positivity)).1 this
      calc r < _ := this
        _ = _ := by rw [← pow_add]; congr 1; omega
    have h3 : Nat.size r = p + i + 1 := le_antisymm (Nat.size_le.2 h2) (Nat.lt_size.2 h1)
    rw [hpq, size_form hq, h3]; omega

/-- `N` contains the word `m`: some tail of `N` starts with `m`. -/
def Has (N m : ℕ) : Prop := Nat.digits 2 m <:+: Nat.digits 2 N

/-- The tails of `N` that start at a 1-bit. -/
def tails (N : ℕ) : Finset ℕ :=
  if h : N = 0 then ∅ else insert N (tails (bord N))
termination_by N
decreasing_by exact bord_lt h

lemma tails_zero : tails 0 = ∅ := by rw [tails]; simp

lemma tails_pos {N : ℕ} (h : N ≠ 0) : tails N = insert N (tails (bord N)) := by
  rw [tails]; simp [h]

lemma tails_le {N : ℕ} : ∀ R ∈ tails N, R ≠ 0 ∧ R ≤ N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro R hR
    by_cases h : N = 0
    · subst h; simp [tails_zero] at hR
    · rw [tails_pos h, Finset.mem_insert] at hR
      rcases hR with rfl | hR
      · exact ⟨h, le_rfl⟩
      · have := ih _ (bord_lt h) R hR; have := bord_lt h; omega

lemma not_mem_tails_bord {N : ℕ} (h : N ≠ 0) : N ∉ tails (bord N) := by
  intro hc; have := tails_le _ hc; have := bord_lt h; omega

lemma card_tails (N : ℕ) : (tails N).card = ones N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h : N = 0
    · subst h; simp [tails_zero, ones]
    · rw [tails_pos h, Finset.card_insert_of_notMem (not_mem_tails_bord h), ih _ (bord_lt h)]
      obtain ⟨s, r, hr, rfl⟩ := form N h
      rw [bord_form hr, ones_form hr]

lemma sum_gap_tails (N : ℕ) : ∑ R ∈ tails N, gap R = Nat.size N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h : N = 0
    · subst h; simp [tails_zero]
    · rw [tails_pos h, Finset.sum_insert (not_mem_tails_bord h), ih _ (bord_lt h)]
      have := size_bord_lt h; unfold gap; omega

lemma has_iff {N m : ℕ} (hm : m ≠ 0) : Has N m ↔ ∃ R ∈ tails N, Pre m R := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h : N = 0
    · subst h; simp [tails_zero, Has]
      intro hc; exact not_infix_zero hm (by simp [hc])
    · unfold Has at ih ⊢
      rw [infix_iff hm h, ih _ (bord_lt h), tails_pos h]; simp

lemma bord_mem_tails {N R : ℕ} (hR : R ∈ tails N) (hb : bord R ≠ 0) : bord R ∈ tails N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h : N = 0
    · subst h; simp [tails_zero] at hR
    · rw [tails_pos h, Finset.mem_insert] at hR
      rw [tails_pos h, Finset.mem_insert]; right
      rcases hR with rfl | hR
      · rw [tails_pos hb]; exact Finset.mem_insert_self _ _
      · exact ih _ (bord_lt h) hR

lemma bord_inj_tails {N : ℕ} : ∀ R ∈ tails N, ∀ R' ∈ tails N, bord R ≠ 0 → bord R = bord R' → R = R' := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro R hR R' hR' hb he
    by_cases h : N = 0
    · subst h; simp [tails_zero] at hR
    · rw [tails_pos h, Finset.mem_insert] at hR hR'
      rcases hR with rfl | hR <;> rcases hR' with rfl | hR'
      · rfl
      · exfalso; have := tails_le _ hR'; have := bord_lt this.1; omega
      · exfalso; have := tails_le _ hR; have := bord_lt this.1; omega
      · exact ih _ (bord_lt h) R hR R' hR' hb he

/-- No two members of `S` are prefixes of a common word. -/
def Free (S : Finset ℕ) : Prop := (∀ c ∈ S, c ≠ 0) ∧ ∀ c ∈ S, ∀ d ∈ S, Pre c d → c = d

/-- Each word of `S` gets its own tail. -/
lemma assign {S : Finset ℕ} (hS : Free S) {N : ℕ} (hN : ∀ c ∈ S, Has N c) :
    ∃ t : ℕ → ℕ, (∀ c ∈ S, t c ∈ tails N ∧ Pre c (t c)) ∧ Set.InjOn t S := by
  have : ∀ c, ∃ R, c ∈ S → R ∈ tails N ∧ Pre c R := by
    intro c
    by_cases hc : c ∈ S
    · obtain ⟨R, hR⟩ := (has_iff (hS.1 c hc)).1 (hN c hc); exact ⟨R, fun _ => hR⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose t ht using this
  refine ⟨t, ht, ?_⟩
  intro c hc d hd he
  have hc' : c ∈ S := hc
  have hd' : d ∈ S := hd
  have h1 := (ht c hc').2; have h2 := (ht d hd').2
  rw [← he] at h2
  rcases pre_total h1 h2 with h | h
  · exact hS.2 c hc' d hd' h
  · exact (hS.2 d hd' c hc' h).symm

lemma card_le_ones {S : Finset ℕ} (hS : Free S) {N : ℕ} (hN : ∀ c ∈ S, Has N c) :
    S.card ≤ ones N := by
  obtain ⟨t, ht, hi⟩ := assign hS hN
  rw [← card_tails]
  exact Finset.card_le_card_of_injOn t (fun c hc => (ht c hc).1) hi

/-- Length bound: the gaps of the words, plus one for every spare 1-bit. -/
lemma size_bound {S : Finset ℕ} (hS : Free S) {N : ℕ} (hN : ∀ c ∈ S, Has N c) :
    ∑ c ∈ S, gap c + ones N ≤ Nat.size N + S.card := by
  obtain ⟨t, ht, hi⟩ := assign hS hN
  have hsub : S.image t ⊆ tails N := by
    intro x hx; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx; exact (ht c hc).1
  have h1 : ∑ c ∈ S, gap c ≤ ∑ R ∈ S.image t, gap R := by
    rw [Finset.sum_image hi]
    exact Finset.sum_le_sum fun c hc => gap_le (hS.1 c hc) (ht c hc).2
  have h2 := Finset.sum_sdiff (f := gap) hsub
  have h3 : (tails N \ S.image t).card ≤ ∑ R ∈ tails N \ S.image t, gap R := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum; intro R hR
    have := size_bord_lt (tails_le R (Finset.mem_sdiff.1 hR).1).1
    unfold gap; omega
  have h4 := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_image_of_injOn hi, card_tails] at h4
  rw [sum_gap_tails] at h2
  omega

/-- Pigeonhole at a word `v`: every occurrence of `10^j v` gives one of `v`. -/
lemma pigeon {S : Finset ℕ} (hS : Free S) {N v : ℕ} (hN : ∀ c ∈ S, Has N c) (hv : v ≠ 0)
    (X Y : Finset ℕ) (hX : X ⊆ S) (hXv : ∀ c ∈ X, Pre v (bord c))
    (hY : Y ⊆ S) (hYv : ∀ c ∈ Y, ¬ Pre v c ∧ ¬ Pre c v) : X.card + Y.card ≤ ones N := by
  obtain ⟨t, ht, hi⟩ := assign hS hN
  have hb : ∀ c ∈ X, Pre v (bord (t c)) := fun c hc =>
    pre_trans (hXv c hc) (pre_bord (tails_le _ (ht c (hX hc)).1).1 (hS.1 c (hX hc)) (ht c (hX hc)).2)
  have hb0 : ∀ c ∈ X, bord (t c) ≠ 0 := fun c hc => by have := pre_le (hb c hc); omega
  have h1 : (X.image fun c => bord (t c)).card = X.card := by
    apply Finset.card_image_of_injOn
    intro c hc d hd he
    exact hi (hX hc) (hX hd)
      (bord_inj_tails _ (ht c (hX hc)).1 _ (ht d (hX hd)).1 (hb0 c hc) he)
  have h2 : (Y.image t).card = Y.card := Finset.card_image_of_injOn (hi.mono hY)
  rw [← h1, ← h2, ← card_tails, ← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      exact bord_mem_tails (ht c (hX hc)).1 (hb0 c hc)
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx; exact (ht c (hY hc)).1
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨d, hd, he⟩ := Finset.mem_image.1 hx'
    have h3 := (ht d (hY hd)).2
    rw [he] at h3
    rcases pre_total (hb c hc) h3 with h | h
    · exact (hYv d hd).1 h
    · exact (hYv d hd).2 h

/-- The words that force everything: `n/2 < c ≤ n`. -/
def code (n : ℕ) : Finset ℕ := Finset.Ioc (n / 2) n

lemma pre_half {c : ℕ} (i : ℕ) : Pre (c / 2 ^ i) c := ⟨i, rfl⟩

lemma free_code (n : ℕ) : Free (code n) := by
  constructor
  · intro c hc; simp [code] at hc; omega
  · intro c hc d hd ⟨i, hi⟩
    simp [code] at hc hd
    rcases i with _ | i
    · simpa using hi.symm
    · exfalso
      have : d / 2 ^ (i + 1) ≤ d / 2 := by
        apply Nat.div_le_div_left _ (by norm_num)
        rw [pow_succ]; have := Nat.two_pow_pos i; omega
      omega

lemma code_ext {n m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ n) : ∃ c ∈ code n, Pre m c := by
  induction hk : n - m using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    by_cases h : n / 2 < m
    · exact ⟨m, by simp [code]; omega, pre_refl m⟩
    · obtain ⟨c, hc, hp⟩ := @ih (n - 2 * m) (by omega) (2 * m) (by omega) (by omega) rfl
      exact ⟨c, hc, pre_trans ⟨1, by omega⟩ hp⟩

lemma covers_iff (n N : ℕ) : Covers n N ↔ ∀ c ∈ code n, Has N c := by
  constructor
  · intro h c hc; simp [code] at hc; exact h c (by omega) (by omega)
  · intro h m h1 hm
    obtain ⟨c, hc, hp⟩ := code_ext h1 hm
    obtain ⟨R, hR, hp'⟩ := (has_iff (by simp [code] at hc; omega)).1 (h c hc)
    exact (has_iff (by omega)).2 ⟨R, hR, pre_trans hp hp'⟩

lemma card_code (n : ℕ) : (code n).card = (n + 1) / 2 := by simp [code]; omega

/-- Some number covers `1..n`: put the binary expansions side by side. -/
lemma exists_covers (n : ℕ) : ∃ N, Covers n N := by
  induction n with
  | zero => exact ⟨0, fun m h1 h2 => by omega⟩
  | succ n ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨Nat.ofDigits 2 (Nat.digits 2 N ++ Nat.digits 2 (n + 1)), ?_⟩
    have h : Nat.digits 2 (Nat.ofDigits 2 (Nat.digits 2 N ++ Nat.digits 2 (n + 1)))
        = Nat.digits 2 N ++ Nat.digits 2 (n + 1) := by
      apply Nat.digits_ofDigits 2 (by norm_num)
      · intro l hl
        rcases List.mem_append.1 hl with h | h <;> exact Nat.digits_lt_base (by norm_num) h
      · intro h
        rw [List.getLast_append_of_right_ne_nil _ _ (by simp)]
        exact Nat.getLast_digit_ne_zero 2 (by omega)
    intro m h1 h2
    rw [h]
    rcases Nat.lt_or_ge m (n + 1) with h3 | h3
    · exact (hN m h1 (by omega)).trans (List.prefix_append _ _).isInfix
    · have : m = n + 1 := by omega
      subst this; exact (List.suffix_append _ _).isInfix

lemma covers_a (n : ℕ) : Covers n (a n) := Nat.sInf_mem (exists_covers n)
lemma a_le {n N : ℕ} (h : Covers n N) : a n ≤ N := Nat.sInf_le h

/-- `N` meets the length bound exactly. -/
def Tight (n N : ℕ) : Prop := Covers n N ∧ Nat.size N = ∑ c ∈ code n, gap c

/-- If the bound is met by some word, the least word has exactly `⌈n/2⌉` ones. -/
lemma ones_a_of_tight {n N : ℕ} (h : Tight n N) :
    ones (a n) = (n + 1) / 2 ∧ Nat.size (a n) = ∑ c ∈ code n, gap c := by
  have h1 := (covers_iff n _).1 (covers_a n)
  have h2 := size_bound (free_code n) h1
  have h3 := card_le_ones (free_code n) h1
  have h4 := Nat.size_le_size (a_le h.1)
  rw [card_code] at h2 h3
  rw [h.2] at h4
  omega

/-- Numbers whose expansion starts with `11`, below `2^(j+1)`. -/
def lead11 : ℕ → Finset ℕ
  | 0 => ∅
  | j + 1 => lead11 j ∪ Finset.Ico (3 * 2 ^ j) (4 * 2 ^ j)

lemma lead11_spec (j : ℕ) : ∀ m ∈ lead11 j, Pre 3 m ∧ m < 2 * 2 ^ j := by
  induction j with
  | zero => simp [lead11]
  | succ j ih =>
    intro m hm
    rw [lead11, Finset.mem_union, Finset.mem_Ico] at hm
    have h2 : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by ring
    rcases hm with hm | hm
    · have := ih m hm; exact ⟨this.1, by omega⟩
    · exact ⟨⟨j, Nat.div_eq_of_lt_le (by omega) (by omega)⟩, by omega⟩

lemma lead11_card (j : ℕ) : (lead11 j).card + 1 = 2 ^ j := by
  induction j with
  | zero => simp [lead11]
  | succ j ih =>
    rw [lead11, Finset.card_union_of_disjoint, Nat.card_Ico]
    · have h2 : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by ring
      omega
    · rw [Finset.disjoint_left]; intro m hm hm'
      have := (lead11_spec j m hm).2; rw [Finset.mem_Ico] at hm'
      have := Nat.two_pow_pos j; omega

lemma bord_add {s r x : ℕ} (h : r < 2 ^ s) (hx : x = 2 ^ s + r) : bord x = r := by
  subst hx; exact bord_form h

lemma pre_of_div {v x : ℕ} (i : ℕ) (h : x / 2 ^ i = v) : Pre v x := ⟨i, h⟩

lemma many_ones_high {k r N : ℕ} (h1 : 2 * 2 ^ k ≤ r) (h2 : r + 8 ≤ 4 * 2 ^ k)
    (hN : ∀ c ∈ code (4 * 2 ^ k + r), Has N c) : (4 * 2 ^ k + r + 1) / 2 < ones N := by
  set P := 2 ^ k with hP
  have e1 : (2 : ℕ) ^ (k + 1) = 2 * P := by rw [pow_succ]; omega
  have e2 : (2 : ℕ) ^ (k + 2) = 4 * P := by rw [pow_add]; omega
  set S := code (4 * P + r) with hS
  have mS : ∀ c, c ∈ S ↔ (4 * P + r) / 2 < c ∧ c ≤ 4 * P + r := by
    intro c; simp [hS, code]
  classical
  have hp := pigeon (S := S) (N := N) (v := P - 1) (free_code _) hN (by omega)
    {4 * P - 1, 4 * P - 2, 6 * P - 2, 6 * P - 1, 5 * P - 1} (S.filter fun c => ¬ Pre (P - 1) c)
    (by
      intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rw [mS]; omega)
    (by
      intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with h | h | h | h | h
      · rw [bord_add (s := k + 1) (r := 2 * P - 1) (by omega) (by omega)]
        exact ⟨1, by omega⟩
      · rw [bord_add (s := k + 1) (r := 2 * P - 2) (by omega) (by omega)]
        exact ⟨1, by omega⟩
      · rw [bord_add (s := k + 2) (r := 2 * P - 2) (by omega) (by omega)]
        exact ⟨1, by omega⟩
      · rw [bord_add (s := k + 2) (r := 2 * P - 1) (by omega) (by omega)]
        exact ⟨1, by omega⟩
      · rw [bord_add (s := k + 2) (r := P - 1) (by omega) (by omega)]
        exact pre_refl _)
    (Finset.filter_subset _ _)
    (by
      intro c hc
      rw [Finset.mem_filter, mS] at hc
      exact ⟨hc.2, fun h => by have := pre_le h; omega⟩)
  have hX : ({4 * P - 1, 4 * P - 2, 6 * P - 2, 6 * P - 1, 5 * P - 1} : Finset ℕ).card = 5 := by
    repeat rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    simp
  have hT : (S.filter fun c => Pre (P - 1) c).card ≤ 4 := by
    have hsub : (S.filter fun c => Pre (P - 1) c) ⊆
        {if r + 8 = 4 * P then 8 * P - 8 else 4 * P - 4, 4 * P - 3, 4 * P - 2, 4 * P - 1} := by
      intro c hc
      rw [Finset.mem_filter, mS] at hc
      obtain ⟨⟨hc1, hc2⟩, i, hi⟩ := hc
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases i with _ | _ | _ | i
      · simp at hi; omega
      · simp at hi; omega
      · split_ifs <;> omega
      · have h3 : c / 2 ^ (i + 3) ≤ c / 8 := by
          apply Nat.div_le_div_left _ (by norm_num)
          rw [pow_add]; have := Nat.two_pow_pos i; omega
        have : c / 2 ^ (i + 1 + 1 + 1) = c / 2 ^ (i + 3) := rfl
        split_ifs <;> omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_four
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun c => Pre (P - 1) c)
  have hcard : S.card = (4 * P + r + 1) / 2 := card_code _
  omega

lemma many_ones_low {k r N : ℕ} (h1 : 7 ≤ r) (h2 : r < 2 * 2 ^ k)
    (hN : ∀ c ∈ code (4 * 2 ^ k + r), Has N c) : (4 * 2 ^ k + r + 1) / 2 < ones N := by
  set Q := 2 ^ k with hQ
  have e1 : (2 : ℕ) ^ (k + 1) = 2 * Q := by rw [pow_succ]; omega
  have e2 : (2 : ℕ) ^ (k + 2) = 4 * Q := by rw [pow_add]; omega
  set S := code (4 * Q + r) with hS
  have mS : ∀ c, c ∈ S ↔ (4 * Q + r) / 2 < c ∧ c ≤ 4 * Q + r := by
    intro c; simp [hS, code]
  classical
  let f : ℕ → ℕ := fun m => if 4 * Q + r < 2 * (2 * Q + m) then 2 * Q + m else 4 * Q + 2 * m
  have hm : ∀ m ∈ lead11 k, Pre 3 m ∧ m < 2 * Q := lead11_spec k
  have hfi : Set.InjOn f (lead11 k) := by
    intro x hx y hy hxy
    have := (hm x hx).2; have := (hm y hy).2
    simp only [f] at hxy; split_ifs at hxy <;> omega
  have hp := pigeon (S := S) (N := N) (v := 3) (free_code _) hN (by omega)
    (insert (4 * Q + 3) (insert (4 * Q + 7) ((lead11 k).image f)))
    (S.filter fun c => ¬ Pre 3 c)
    (by
      intro c hc; simp only [Finset.mem_insert, Finset.mem_image] at hc
      rw [mS]
      rcases hc with h | h | ⟨m, hm', rfl⟩
      · omega
      · omega
      · have := (hm m hm').2; simp only [f]; split_ifs <;> omega)
    (by
      intro c hc; simp only [Finset.mem_insert, Finset.mem_image] at hc
      rcases hc with h | h | ⟨m, hm', rfl⟩
      · rw [bord_add (s := k + 2) (r := 3) (by omega) (by omega)]; exact pre_refl _
      · rw [bord_add (s := k + 2) (r := 7) (by omega) (by omega)]; exact ⟨1, by norm_num⟩
      · have h3 := hm m hm'
        simp only [f]; split_ifs
        · rw [bord_add (s := k + 1) (r := m) (by omega) (by omega)]; exact h3.1
        · rw [bord_add (s := k + 2) (r := 2 * m) (by omega) (by omega)]
          exact pre_trans h3.1 ⟨1, by omega⟩)
    (Finset.filter_subset _ _)
    (by
      intro c hc
      rw [Finset.mem_filter, mS] at hc
      exact ⟨hc.2, fun h => by have := pre_le h; omega⟩)
  have hX : (insert (4 * Q + 3) (insert (4 * Q + 7) ((lead11 k).image f))).card
      = (lead11 k).card + 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_image_of_injOn hfi]
    · intro h; obtain ⟨m, hm', h⟩ := Finset.mem_image.1 h
      have := (hm m hm').2; simp only [f] at h; split_ifs at h <;> omega
    · intro h; rcases Finset.mem_insert.1 h with h | h
      · omega
      · obtain ⟨m, hm', h⟩ := Finset.mem_image.1 h
        have := (hm m hm').2; simp only [f] at h; split_ifs at h <;> omega
  have hT : (S.filter fun c => Pre 3 c).card ≤ Q := by
    have hsub : (S.filter fun c => Pre 3 c) ⊆ Finset.Ico (3 * Q) (4 * Q) := by
      intro c hc
      rw [Finset.mem_filter, mS] at hc
      obtain ⟨⟨hc1, hc2⟩, i, hi⟩ := hc
      have hlo : 3 * 2 ^ i ≤ c := by rw [← hi]; exact Nat.div_mul_le_self c _
      have hhi : c < 4 * 2 ^ i := by
        have := Nat.lt_div_mul_add (a := c) (Nat.two_pow_pos i); rw [hi] at this; omega
      rw [Finset.mem_Ico]
      rcases lt_trichotomy i k with h | h | h
      · have : 2 ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
        rw [pow_succ] at this; omega
      · subst h; omega
      · have : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
        omega
    have := Finset.card_le_card hsub
    rw [Nat.card_Ico] at this; omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun c => Pre 3 c)
  have hcard : S.card = (4 * Q + r + 1) / 2 := card_code _
  have := lead11_card k
  omega

/-- Outside the windows `[2^m - 7, 2^m + 6]`, `m ≥ 3`, every covering word has spare 1-bits. -/
theorem many_ones {n N : ℕ} (hn : 1 ≤ n) (hw : ¬ ∃ m, 3 ≤ m ∧ 2 ^ m ≤ n + 7 ∧ n ≤ 2 ^ m + 6)
    (hN : Covers n N) : (n + 1) / 2 < ones N := by
  obtain ⟨s, r, hr, rfl⟩ := form n (by omega)
  have hs : 3 ≤ s := by
    by_contra h
    apply hw; refine ⟨3, le_rfl, by omega, ?_⟩
    have : 2 ^ (s + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this; omega
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  have e2 : (2 : ℕ) ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; omega
  have e3 : (2 : ℕ) ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; omega
  have h1 : 7 ≤ r := by
    by_contra h; exact hw ⟨k + 2, hs, by omega, by omega⟩
  have h2 : r + 8 ≤ 4 * 2 ^ k := by
    by_contra h; exact hw ⟨k + 3, by omega, by omega, by omega⟩
  rw [covers_iff] at hN
  rw [e2] at hN ⊢
  rcases Nat.lt_or_ge r (2 * 2 ^ k) with h | h
  · exact many_ones_low h1 h hN
  · exact many_ones_high h h2 hN

section Merge
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `y` is on the forward orbit of `x`. -/
def Reach (σ : Equiv.Perm α) (x y : α) : Prop := ∃ n : ℕ, σ^[n] x = y

omit [Fintype α] [DecidableEq α] in
lemma Reach.trans {σ : Equiv.Perm α} {x y w : α} (h : Reach σ x y) (h' : Reach σ y w) :
    Reach σ x w := by
  obtain ⟨m, rfl⟩ := h; obtain ⟨n, rfl⟩ := h'
  exact ⟨n + m, Function.iterate_add_apply _ _ _ _⟩

omit [DecidableEq α] in
lemma Reach.symm {σ : Equiv.Perm α} {x y : α} (h : Reach σ x y) : Reach σ y x := by
  classical
  obtain ⟨n, rfl⟩ := h
  have hp := orderOf_pos σ
  refine ⟨orderOf σ * n - n, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hp)]
  rw [← Equiv.Perm.coe_pow, pow_mul, pow_orderOf_eq_one, one_pow]; rfl

omit [Fintype α] in
lemma iterate_swap {σ : Equiv.Perm α} {c d x : α} : ∀ n : ℕ,
    (∀ j < n, σ^[j] x ≠ c ∧ σ^[j] x ≠ d) → (σ * Equiv.swap c d)^[n] x = σ^[n] x := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih fun j hj => h j (by omega),
      Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (h n (by omega)).1 (h n (by omega)).2]

/-- Swapping the successors of a reachable and an unreachable point joins the two cycles. -/
lemma reach_swap {σ : Equiv.Perm α} {z c d : α} (hc : Reach σ z c) (hd : ¬ Reach σ z d) :
    ∀ x, (Reach σ z x ∨ x = d) → Reach (σ * Equiv.swap c d) z x := by
  classical
  have h1 : Reach (σ * Equiv.swap c d) z c := by
    refine ⟨Nat.find hc, ?_⟩
    rw [iterate_swap]
    · exact Nat.find_spec hc
    · intro j hj; exact ⟨Nat.find_min hc hj, fun h => hd ⟨j, h⟩⟩
  have s1 : Reach (σ * Equiv.swap c d) c (σ d) := ⟨1, by simp⟩
  have s2 : Reach (σ * Equiv.swap c d) d (σ c) := ⟨1, by simp⟩
  have hdd : Reach σ (σ d) d := Reach.symm ⟨1, rfl⟩
  have h2 : Reach (σ * Equiv.swap c d) (σ d) d := by
    refine ⟨Nat.find hdd, ?_⟩
    rw [iterate_swap]
    · exact Nat.find_spec hdd
    · intro j hj
      refine ⟨fun h => hd ?_, Nat.find_min hdd hj⟩
      have : Reach σ d c := Reach.trans ⟨1, rfl⟩ ⟨j, h⟩
      exact hc.trans this.symm
  have h3 := (h1.trans s1).trans h2
  rintro x (hx | rfl)
  · have hcx : Reach σ (σ c) x := (Reach.symm ⟨1, rfl⟩ : Reach σ (σ c) c).trans (hc.symm.trans hx)
    refine (h3.trans s2).trans ⟨Nat.find hcx, ?_⟩
    rw [iterate_swap]
    · exact Nat.find_spec hcx
    · intro j hj
      refine ⟨fun h => ?_, fun h => hd ((hc.trans ⟨1, rfl⟩).trans ⟨j, h⟩)⟩
      have hlt : Nat.find hcx - (j + 1) < Nat.find hcx := by omega
      apply Nat.find_min hcx hlt
      have e := Nat.find_spec hcx
      have : Nat.find hcx = (Nat.find hcx - (j + 1)) + 1 + j := by omega
      rw [this, Function.iterate_add_apply, h, Function.iterate_succ_apply] at e
      exact e
  · exact h3

/-- If a compatible swap is available whenever some point is unreachable, one cycle is enough. -/
theorem merge (R : α → α → Prop) (z : α) (P : Equiv.Perm α → Prop)
    (hP : ∀ σ c d, P σ → R c (σ d) → R d (σ c) → P (σ * Equiv.swap c d))
    (step : ∀ σ, P σ → (∃ d, ¬ Reach σ z d) →
      ∃ c d, Reach σ z c ∧ ¬ Reach σ z d ∧ R c (σ d) ∧ R d (σ c))
    (σ : Equiv.Perm α) (h : P σ) : ∃ τ, P τ ∧ ∀ x, Reach τ z x := by
  classical
  induction hk : (Finset.univ.filter fun x => ¬ Reach σ z x).card using Nat.strong_induction_on
    generalizing σ with
  | _ k ih =>
    by_cases hex : ∃ d, ¬ Reach σ z d
    · obtain ⟨c, d, hc, hd, h1, h2⟩ := step σ h hex
      refine ih _ ?_ _ (hP σ c d h h1 h2) rfl
      rw [← hk]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨d, by simp [hd], by simp [reach_swap hc hd d (Or.inr rfl)]⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact fun hr => hx (reach_swap hc hd x (Or.inl hr))
    · exact ⟨σ, h, by push Not at hex; exact hex⟩
end Merge

lemma pre_zero (x : ℕ) : Pre 0 x := ⟨x, Nat.div_eq_of_lt Nat.lt_two_pow_self⟩

/-- Put a word `c` in front of `M`, overlapping `M` in `bord c`. -/
lemma extend {c M : ℕ} (hc : c ≠ 0) (hM : M ≠ 0) (h : Pre (bord c) M) :
    ∃ N, N ≠ 0 ∧ Pre c N ∧ bord N = M ∧ Nat.size N = Nat.size M + gap c := by
  obtain ⟨s, r, hr, rfl⟩ := form c hc
  rw [bord_form hr] at h
  have hs : Nat.size r ≤ s := Nat.size_le.2 hr
  have hg : gap (2 ^ s + r) = s + 1 - Nat.size r := by unfold gap; rw [bord_form hr, size_form hr]
  have hMt : M < 2 ^ (Nat.size M + (s - Nat.size r)) :=
    Nat.size_le.1 (by omega)
  refine ⟨2 ^ (Nat.size M + (s - Nat.size r)) + M, by omega, ?_, bord_form hMt, ?_⟩
  · by_cases h0 : r = 0
    · subst h0
      refine ⟨Nat.size M, ?_⟩
      rw [pow_add, Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (Nat.lt_size_self M)]
      simp
    · obtain ⟨p, q, hq, rfl⟩ := form M hM
      obtain ⟨i, hi, he, hlt⟩ := pre_form hq h0 h
      refine ⟨i, ?_⟩
      have h1 : Nat.size r = p - i + 1 := by rw [he, size_form hlt]
      rw [size_form hq, h1]
      rw [h1] at hs
      have : p + 1 + (s - (p - i + 1)) = i + s := by omega
      rw [this, pow_add, Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.add_comm]
      congr 1
      have e : 2 ^ p = 2 ^ i * 2 ^ (p - i) := by rw [← pow_add]; congr 1; omega
      rw [e, Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.add_comm, ← he]
  · rw [size_form hMt, hg]; omega

lemma has_of_bord {N m : ℕ} (hN : N ≠ 0) (hm : m ≠ 0) (h : Has (bord N) m) : Has N m :=
  (infix_iff hm hN).2 (Or.inr h)

lemma has_of_pre {N m : ℕ} (hm : m ≠ 0) (h : Pre m N) : Has N m :=
  ((suffix_iff_pre hm).2 h).isInfix

/-- Words chained by overlaps `bord c ≼ σ c`, ending at `z`, glue to one word. -/
lemma glue {S : Finset ℕ} (h0 : ∀ c ∈ S, c ≠ 0) (σ : Equiv.Perm S)
    (hσ : ∀ c, Pre (bord c.1) (σ c).1) (z : S) :
    ∀ n (c : S), σ^[n] c = z → ∃ N, N ≠ 0 ∧ Pre c.1 N ∧
      (∀ j ≤ n, Has N (σ^[j] c).1) ∧ Nat.size N ≤ Nat.size z.1 +
        ∑ j ∈ Finset.range n, gap (σ^[j] c).1 := by
  intro n
  induction n with
  | zero =>
    intro c hc
    have : c = z := hc
    subst this
    exact ⟨c.1, h0 _ c.2, pre_refl _, fun j hj => by
      obtain rfl : j = 0 := by omega
      exact has_of_pre (h0 _ c.2) (pre_refl _), by simp⟩
  | succ n ih =>
    intro c hc
    rw [Function.iterate_succ_apply] at hc
    obtain ⟨M, hM0, hM, hM2, hM3⟩ := ih (σ c) hc
    obtain ⟨N, hN0, hN1, hN2, hN3⟩ := extend (h0 _ c.2) hM0 (pre_trans (hσ c) hM)
    refine ⟨N, hN0, hN1, ?_, ?_⟩
    · intro j hj
      rcases j with _ | j
      · exact has_of_pre (h0 _ c.2) hN1
      · apply has_of_bord hN0 (h0 _ (Subtype.prop _))
        rw [hN2, Function.iterate_succ_apply]; exact hM2 j (by omega)
    · rw [Finset.sum_range_succ', hN3]
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
      omega

/-- Some word is followed by an extension of `v` without already ending in `v`. -/
def Loose (S : Finset ℕ) (f : ℕ → ℕ) (v : ℕ) : Prop := ∃ c ∈ S, Pre v (f c) ∧ ¬ Pre v (bord c)

/-- A successor map on the words, plus a local spreading condition, gives a word meeting the
length bound. -/
theorem build {S : Finset ℕ} (h0 : ∀ c ∈ S, c ≠ 0) {z : ℕ} (hz : z ∈ S) (hz0 : bord z = 0)
    (f : ℕ → ℕ) (hf : ∀ c ∈ S, f c ∈ S) (hi : Set.InjOn f S) (hp : ∀ c ∈ S, Pre (bord c) (f c))
    (H : ∀ d ∈ S, bord d = 0 ∨ Loose S f (bord d) ∨ ∃ e ∈ S, bord e = bord d ∧
      ∀ v, v ≠ 0 → Pre v e → (∃ b ∈ S, bord b = v) → Loose S f v) :
    ∃ N, (∀ c ∈ S, Has N c) ∧ Nat.size N ≤ ∑ c ∈ S, gap c := by
  classical
  let f' : S → S := fun c => ⟨f c.1, hf _ c.2⟩
  have hf' : Function.Injective f' := by
    intro x y h
    exact Subtype.ext (hi x.2 y.2 (congrArg Subtype.val h))
  let σ0 : Equiv.Perm S := Equiv.ofBijective f' (Finite.injective_iff_bijective.1 hf')
  have hσ0 : ∀ c : S, (σ0 c).1 = f c.1 := fun c => rfl
  let R : S → S → Prop := fun c d => Pre (bord c.1) d.1
  let P : Equiv.Perm S → Prop := fun σ => ∀ c, R c (σ c)
  obtain ⟨σ, hσ, hr⟩ := merge R ⟨z, hz⟩ P
    (by
      intro σ c d h h1 h2 x
      rw [Equiv.Perm.mul_apply]
      by_cases hc : x = c
      · subst hc; simpa using h1
      · by_cases hd : x = d
        · subst hd; simpa using h2
        · rw [Equiv.swap_apply_of_ne_of_ne hc hd]; exact h x)
    (by
      intro σ hσ hex
      by_contra hno
      push Not at hno
      have key : ∀ c d, Reach σ ⟨z, hz⟩ c → R c (σ d) → R d (σ c) → Reach σ ⟨z, hz⟩ d := by
        intro c d hc h1 h2
        by_contra hd; exact hno c d hc hd h1 h2
      have strict : ∀ v, Loose S f v →
          ∃ c : S, Pre v (σ c).1 ∧ ¬ Pre v (bord c.1) := by
        rintro v ⟨c, hc, h1, h2⟩
        by_contra hn
        push Not at hn
        have cnt : ∀ τ : Equiv.Perm S, (Finset.univ.filter fun c : S => Pre v (τ c).1).card
            = (Finset.univ.filter fun c : S => Pre v c.1).card := by
          intro τ
          apply Finset.card_bij (fun c _ => τ c)
          · intro a ha; simpa using ha
          · intro a _ b _ h; exact τ.injective h
          · intro b hb; exact ⟨τ.symm b, by simpa using hb, by simp⟩
        have l1 : (Finset.univ.filter fun c : S => Pre v (bord c.1)).card
            < (Finset.univ.filter fun c : S => Pre v (σ0 c).1).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨⟨c, hc⟩, by simpa [hσ0] using h1, by simpa using h2⟩
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact pre_trans hx (hp _ x.2)
        have l2 : (Finset.univ.filter fun c : S => Pre v (σ c).1).card
            ≤ (Finset.univ.filter fun c : S => Pre v (bord c.1)).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hn x hx
        rw [cnt] at l1 l2; omega
      have zr : Reach σ ⟨z, hz⟩ ⟨z, hz⟩ := ⟨0, rfl⟩
      have good : ∀ n, ∀ d : S, Nat.size (bord d.1) = n → (∀ v, v ≠ 0 → Pre v (bord d.1) →
          (∃ b ∈ S, bord b = v) → Loose S f v) →
          Reach σ ⟨z, hz⟩ d := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro d hn hd
          by_cases hb : bord d.1 = 0
          · apply key _ _ zr
            · show Pre (bord z) _
              rw [hz0]; exact pre_zero _
            · show Pre (bord d.1) _
              rw [hb]; exact pre_zero _
          · obtain ⟨c, hc1, hc2⟩ := strict _ (hd _ hb (pre_refl _) ⟨d.1, d.2, rfl⟩)
            have hcd : Pre (bord c.1) (bord d.1) := by
              rcases pre_total (hσ c) hc1 with h | h
              · exact h
              · exact absurd h hc2
            refine key c d (ih (Nat.size (bord c.1)) ?_ c rfl ?_) (pre_trans hcd (hσ d)) hc1
            · rw [← hn]
              by_contra hge
              by_cases hc0 : bord c.1 = 0
              · rw [hc0] at hge; simp only [Nat.size_zero, not_lt, Nat.le_zero] at hge
                exact hb (Nat.size_eq_zero.1 hge)
              · have := pre_eq_of_size hc0 hcd (by omega)
                rw [this] at hc2; exact hc2 (pre_refl _)
            · intro v hv hvc; exact hd v hv (pre_trans hvc hcd)
      have easy : ∀ d : S, bord d.1 = 0 → Reach σ ⟨z, hz⟩ d := by
        intro d hb
        apply good _ d rfl
        intro v hv hvb; rw [hb] at hvb; exact absurd (Nat.le_zero.1 (pre_le hvb)) hv
      have hmin : ∀ n, ∀ d : S, Nat.size (bord d.1) = n → Reach σ ⟨z, hz⟩ d := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro d hn
          rcases H d.1 d.2 with hb | hb | ⟨e, he, heb, hev⟩
          · exact easy d hb
          · by_cases hb0 : bord d.1 = 0
            · exact easy d hb0
            obtain ⟨c, hc1, hc2⟩ := strict _ hb
            have hcd : Pre (bord c.1) (bord d.1) := by
              rcases pre_total (hσ c) hc1 with h | h
              · exact h
              · exact absurd h hc2
            refine key c d (ih (Nat.size (bord c.1)) ?_ c rfl) (pre_trans hcd (hσ d)) hc1
            rw [← hn]
            by_contra hge
            by_cases hc0 : bord c.1 = 0
            · rw [hc0] at hge; simp only [Nat.size_zero, not_lt, Nat.le_zero] at hge
              exact hb0 (Nat.size_eq_zero.1 hge)
            · have := pre_eq_of_size hc0 hcd (by omega)
              rw [this] at hc2; exact hc2 (pre_refl _)
          · have hb : Reach σ ⟨z, hz⟩ (σ.symm ⟨e, he⟩) := by
              apply good _ _ rfl
              intro v hv hvb
              apply hev v hv
              have := hσ (σ.symm ⟨e, he⟩)
              simp only [R, Equiv.apply_symm_apply] at this
              exact pre_trans hvb this
            have hre : Reach σ ⟨z, hz⟩ ⟨e, he⟩ := hb.trans ⟨1, by simp⟩
            apply key ⟨e, he⟩ d hre
            · show Pre (bord e) _
              rw [heb]; exact hσ d
            · have := hσ ⟨e, he⟩
              simp only [R] at this ⊢
              rw [← heb]; exact this
      obtain ⟨d, hd⟩ := hex
      exact hd (hmin _ d rfl))
    σ0 (fun c => hp _ c.2)
  set Z : S := ⟨z, hz⟩
  have hcz : Reach σ (σ Z) Z := Reach.symm ⟨1, rfl⟩
  set n := Nat.find hcz with hn
  have hn1 : σ^[n] (σ Z) = Z := Nat.find_spec hcz
  obtain ⟨N, -, -, hN1, hN2⟩ := glue h0 σ hσ Z n (σ Z) hn1
  refine ⟨N, ?_, ?_⟩
  · intro c hc
    have hx : Reach σ (σ Z) ⟨c, hc⟩ := hcz.trans (hr ⟨c, hc⟩)
    have hle : Nat.find hx ≤ n := by
      by_contra hgt
      apply Nat.find_min hx (m := Nat.find hx - (n + 1)) (by omega)
      have e := Nat.find_spec hx
      have : Nat.find hx = (Nat.find hx - (n + 1)) + 1 + n := by omega
      rw [this, Function.iterate_add_apply, hn1, Function.iterate_succ_apply] at e
      exact e
    have := hN1 _ hle
    rw [Nat.find_spec hx] at this; exact this
  · have hinj : Set.InjOn (fun j => (σ^[j] (σ Z)).1) (Finset.range (n + 1)) := by
      have : ∀ i j, i < j → j ≤ n → σ^[i] (σ Z) ≠ σ^[j] (σ Z) := by
        intro i j hij hj he
        apply Nat.find_min hcz (m := n - j + i) (by omega)
        rw [Function.iterate_add_apply, he, ← Function.iterate_add_apply, Nat.sub_add_cancel hj]
        exact hn1
      intro i hi j hj he
      have he' : σ^[i] (σ Z) = σ^[j] (σ Z) := Subtype.ext he
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      rcases lt_trichotomy i j with h | h | h
      · exact absurd he' (this i j h (by omega))
      · exact h
      · exact absurd he'.symm (this j i h (by omega))
    have hs : ∑ j ∈ Finset.range (n + 1), gap (σ^[j] (σ Z)).1 ≤ ∑ c ∈ S, gap c := by
      rw [← Finset.sum_image (f := gap) hinj]
      apply Finset.sum_le_sum_of_subset
      intro x hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx; exact Subtype.prop _
    rw [Finset.sum_range_succ, hn1] at hs
    have : gap Z.1 = Nat.size z := by
      show gap z = _
      unfold gap; rw [hz0]; simp
    have : Nat.size Z.1 = Nat.size z := rfl
    omega

/-- The `K`-bit word `y 1 0…0`: rotate the leading `10…0` of `10…0y` to the end. -/
def rot (K y : ℕ) : ℕ := (2 * y + 1) * 2 ^ (K - 1 - Nat.size y)

lemma rot_eq {K y s e : ℕ} (h1 : 2 ^ s ≤ y) (h2 : y < 2 ^ (s + 1)) (he : s + 2 + e = K) :
    rot K y = (2 * y + 1) * 2 ^ e := by
  have : Nat.size y = s + 1 := le_antisymm (Nat.size_le.2 h2) (Nat.lt_size.2 h1)
  unfold rot; rw [this]; congr 2; omega

lemma rot_zero (K : ℕ) : rot K 0 = 2 ^ (K - 1) := by simp [rot]

lemma rot_range {K y : ℕ} (hy : y < 2 ^ K) : 2 ^ K ≤ rot (K + 1) y ∧ rot (K + 1) y < 2 * 2 ^ K := by
  rcases Nat.eq_zero_or_pos y with rfl | h0
  · rw [rot_zero]; simp
  · obtain ⟨s, r, hr, rfl⟩ := form y h0.ne'
    have hs : s < K := by
      by_contra h
      have : 2 ^ K ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨e, rfl⟩ : ∃ e, K = s + 1 + e := ⟨K - (s + 1), by omega⟩
    rw [rot_eq (s := s) (e := e) (by omega) (by rw [pow_succ]; omega) (by omega)]
    have h1 : 2 ^ (s + 1 + e) = 2 * 2 ^ s * 2 ^ e := by ring
    rw [h1, ← mul_assoc]
    have := Nat.two_pow_pos e
    exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_lt_mul_of_pos_right (by omega) this⟩

lemma odd_pow {u v a b : ℕ} (h : (2 * u + 1) * 2 ^ a = (2 * v + 1) * 2 ^ b) : u = v := by
  have key : ∀ u v a b : ℕ, a ≤ b → (2 * u + 1) * 2 ^ a = (2 * v + 1) * 2 ^ b → u = v := by
    intro u v a b hab h
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    have h2 : 2 * u + 1 = (2 * v + 1) * 2 ^ c := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos a)
      rw [h]; ring
    rcases c with _ | c
    · simp at h2; omega
    · have : 2 * u + 1 = 2 * ((2 * v + 1) * 2 ^ c) := by rw [h2]; ring
      omega
  rcases le_total a b with hab | hab
  · exact key _ _ _ _ hab h
  · exact (key _ _ _ _ hab h.symm).symm

lemma rot_inj {K x y : ℕ} (h : rot K x = rot K y) : x = y := odd_pow h

lemma rot_pre {K y : ℕ} (hy : y < 2 ^ K) : Pre y (rot (K + 1) y) := by
  have hs : Nat.size y ≤ K := Nat.size_le.2 hy
  refine ⟨K - Nat.size y + 1, ?_⟩
  unfold rot
  rw [pow_succ, Nat.add_sub_cancel, mul_comm (2 ^ _) 2, ← Nat.div_div_eq_div_mul]
  have : (2 * y + 1) * 2 ^ (K - Nat.size y) / 2 = y * 2 ^ (K - Nat.size y)
      + 2 ^ (K - Nat.size y) / 2 := by
    rw [show (2 * y + 1) * 2 ^ (K - Nat.size y)
      = 2 ^ (K - Nat.size y) + 2 * (y * 2 ^ (K - Nat.size y)) by ring,
      Nat.add_mul_div_left _ _ (by norm_num)]; omega
  rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt, zero_add]
  exact Nat.div_lt_self (by positivity) (by norm_num)

/-- Every short word `v` is a prefix of `rot u` for some smaller `u`. -/
lemma rot_odd {K v : ℕ} (hv : v ≠ 0) (hvK : v < 2 ^ K) :
    ∃ u b, u < v ∧ v = (2 * u + 1) * 2 ^ b ∧ Pre v (rot (K + 1) u) := by
  obtain ⟨b, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hv
  obtain ⟨u, rfl⟩ := hm
  have hb := Nat.two_pow_pos b
  refine ⟨u, b, ?_, by ring, ?_⟩
  · calc u < 1 * (2 * u + 1) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ hb
  · have hs : Nat.size u + b < K + 0 := by
      by_contra h
      have h1 : 2 ^ K ≤ 2 ^ (Nat.size u + b) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (Nat.size u) ≤ 2 * u + 1 := by
        rcases Nat.eq_zero_or_pos u with rfl | h0
        · simp
        · obtain ⟨s, r, hr, rfl⟩ := form u h0.ne'
          rw [size_form hr, pow_succ]; omega
      have : 2 ^ (Nat.size u + b) ≤ 2 ^ b * (2 * u + 1) := by
        rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ h2
      omega
    refine ⟨K - Nat.size u - b, ?_⟩
    unfold rot
    have : K + 1 - 1 - Nat.size u = b + (K - Nat.size u - b) := by omega
    rw [this, pow_add, ← mul_assoc, Nat.mul_div_cancel _ (by positivity), mul_comm]

lemma tight_of {n N : ℕ} (h : ∀ c ∈ code n, Has N c) (hs : Nat.size N ≤ ∑ c ∈ code n, gap c) :
    Tight n N := by
  refine ⟨(covers_iff _ _).2 h, le_antisymm hs ?_⟩
  have h1 := size_bound (free_code n) h
  have h2 := card_le_ones (free_code n) h
  omega

lemma mem_code {n c : ℕ} : c ∈ code n ↔ n / 2 < c ∧ c ≤ n := by simp [code]

lemma not_pre_of_lt {v x : ℕ} (h : x < v) : ¬ Pre v x := fun hp => by have := pre_le hp; omega

/-- `n = 2^(K+1) - 1` and `n = 2^(K+1) - 2`: rotation itself is the successor map. -/
lemma tight_near (K e : ℕ) (hK : 1 ≤ K) (he : e = 1 ∨ e = 2) : ∃ N, Tight (2 * 2 ^ K - e) N := by
  have hQ : 2 ≤ 2 ^ K := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hK
  set Q := 2 ^ K with hQd
  have hm : ∀ c ∈ code (2 * Q - e), c ≠ 0 ∧ (Q ≤ c ∨ c + 1 = Q) := by
    intro c hc; rw [mem_code] at hc; omega
  have mS : ∀ c, c ∈ code (2 * Q - e) ↔ Q ≤ c ∧ c + e ≤ 2 * Q := by
    intro c; rw [mem_code]; omega
  have hb : ∀ c ∈ code (2 * Q - e), bord c = c - Q ∧ c - Q < Q := by
    intro c hc; rw [mS] at hc
    exact ⟨bord_add (s := K) (by omega) (by omega), by omega⟩
  have top : rot (K + 1) (Q - 1) = 2 * Q - 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [rot_eq (s := k) (e := 0) (by omega) (by omega) (by omega)]; omega
  obtain ⟨N, h1, h2⟩ := build (S := code (2 * Q - e)) (z := Q)
    (fun c hc => (hm c hc).1) (by rw [mS]; omega)
    (bord_add (s := K) (r := 0) (by omega) (by omega)) (fun c => rot (K + 1) (bord c))
    (by
      intro c hc
      have h := hb c hc
      have h3 := rot_range (K := K) (y := bord c) (by omega)
      rw [mS] at hc ⊢
      refine ⟨h3.1, ?_⟩
      rcases he with rfl | rfl
      · omega
      · by_contra hlt
        have : rot (K + 1) (bord c) = rot (K + 1) (Q - 1) := by rw [top]; omega
        have := rot_inj this; omega)
    (by
      intro c hc d hd h
      have h1 := hb c hc; have h2 := hb d hd
      have h3 := (mS c).1 hc; have h4 := (mS d).1 hd
      have := rot_inj h; omega)
    (fun c hc => rot_pre (by have := hb c hc; omega))
    (by
      intro d hd
      by_cases h0 : bord d = 0
      · exact Or.inl h0
      right; left
      have h := hb d hd
      obtain ⟨u, b, hu, hv, hp⟩ := rot_odd (K := K) h0 (by omega)
      have hc : bord (Q + u) = u := bord_add (s := K) (by omega) rfl
      have hd' := (mS d).1 hd
      refine ⟨Q + u, by rw [mS]; omega, ?_, ?_⟩
      · show Pre _ (rot (K + 1) (bord (Q + u))); rw [hc]; exact hp
      · rw [hc]; exact not_pre_of_lt hu)
  exact ⟨N, tight_of h1 h2⟩

lemma gap_double {c : ℕ} (h : bord c ≠ 0) : gap (2 * c) = gap c := by
  have hc : c ≠ 0 := by rintro rfl; simp [bord] at h
  obtain ⟨s, r, hr, rfl⟩ := form c hc
  rw [bord_form hr] at h
  have e : 2 * (2 ^ s + r) = 2 ^ (s + 1) + 2 * r := by ring
  have hr' : 2 * r < 2 ^ (s + 1) := by rw [pow_succ]; omega
  have hd : Nat.size (2 * r) = Nat.size r + 1 := by
    obtain ⟨p, q, hq, rfl⟩ := form r h
    have e : 2 * (2 ^ p + q) = 2 ^ (p + 1) + 2 * q := by ring
    rw [e, size_form (by rw [pow_succ]; omega), size_form hq]
  unfold gap
  rw [e, bord_form hr', bord_form hr, size_form hr, size_form hr', hd]; omega

/-- `n = 2^(K+1)`: rotation, with the power of two closing the cycle. -/
lemma tight_pow (K : ℕ) (hK : 1 ≤ K) : ∃ N, Tight (2 * 2 ^ K) N := by
  have hQ : 2 ≤ 2 ^ K := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hK
  set Q := 2 ^ K with hQd
  have hQ2 : 2 ^ (K + 1) = 2 * Q := by rw [pow_succ]; omega
  have mS : ∀ c, c ∈ code (2 * Q) ↔ Q < c ∧ c ≤ 2 * Q := by
    intro c; rw [mem_code]; omega
  have hz : bord (2 * Q) = 0 := bord_add (s := K + 1) (r := 0) (by omega) (by omega)
  have hb : ∀ c, Q < c → c < 2 * Q → bord c = c - Q := fun c h1 h2 =>
    bord_add (s := K) (by omega) (by omega)
  let f : ℕ → ℕ := fun c => if c = 2 * Q then 2 * Q else rot (K + 1) (bord c)
  have fz : f (2 * Q) = 2 * Q := by simp [f]
  have fr : ∀ c, Q < c → c < 2 * Q → f c = rot (K + 1) (c - Q) := by
    intro c h1 h2; simp only [f]; rw [ite_eq_right (by omega), hb c h1 h2]
  have rr : ∀ y, 0 < y → y < Q → Q < rot (K + 1) y ∧ rot (K + 1) y < 2 * Q := by
    intro y h0 hy
    have h := rot_range (K := K) hy
    refine ⟨lt_of_le_of_ne h.1 ?_, h.2⟩
    intro he
    have h1 : rot (K + 1) 0 = Q := by rw [rot_zero]; rfl
    have := rot_inj (h1.trans he); omega
  obtain ⟨N, h1, h2⟩ := build (S := code (2 * Q)) (z := 2 * Q)
    (fun c hc => by rw [mS] at hc; omega) (by rw [mS]; omega) hz f
    (by
      intro c hc
      rw [mS] at hc
      by_cases h : c = 2 * Q
      · subst h; rw [fz, mS]; omega
      · rw [fr c (by omega) (by omega), mS]
        have := rr (c - Q) (by omega) (by omega); omega)
    (by
      intro c hc d hd h
      have hc := (mS c).1 hc; have hd := (mS d).1 hd
      by_cases h1 : c = 2 * Q <;> by_cases h2 : d = 2 * Q
      · omega
      · subst h1; rw [fz, fr d (by omega) (by omega)] at h
        have := rr (d - Q) (by omega) (by omega); omega
      · subst h2; rw [fz, fr c (by omega) (by omega)] at h
        have := rr (c - Q) (by omega) (by omega); omega
      · rw [fr c (by omega) (by omega), fr d (by omega) (by omega)] at h
        have := rot_inj h; omega)
    (by
      intro c hc
      have hc := (mS c).1 hc
      by_cases h : c = 2 * Q
      · subst h; rw [hz]; exact pre_zero _
      · rw [fr c (by omega) (by omega), hb c (by omega) (by omega)]
        exact rot_pre (by omega))
    (by
      intro d hd
      by_cases h0 : bord d = 0
      · exact Or.inl h0
      right; left
      have hd := (mS d).1 hd
      have hd2 : d ≠ 2 * Q := by rintro rfl; exact h0 hz
      have hbd := hb d (by omega) (by omega)
      obtain ⟨u, b, hu, hv, hp⟩ := rot_odd (K := K) h0 (by omega)
      rcases Nat.eq_zero_or_pos u with rfl | hu0
      · refine ⟨2 * Q, by rw [mS]; omega, ?_, by rw [hz]; exact not_pre_of_lt hu⟩
        rw [fz]
        refine pre_trans hp ⟨1, ?_⟩
        rw [rot_zero]; show 2 * Q / 2 ^ 1 = Q; omega
      · refine ⟨Q + u, by rw [mS]; omega, ?_, ?_⟩
        · rw [fr _ (by omega) (by omega), Nat.add_sub_cancel_left]; exact hp
        · rw [hb (Q + u) (by omega) (by omega), Nat.add_sub_cancel_left]; exact not_pre_of_lt hu)
  exact ⟨N, tight_of h1 h2⟩

/-- Rotation with finitely many exceptions `T`, and the stuck words `Z`. -/
lemma fam {j n z : ℕ} (f : ℕ → ℕ) (T Z : Finset ℕ) (hz : z ∈ code n) (hz0 : bord z = 0)
    (hr : ∀ c ∈ code n, c ∉ T → 2 ^ (j + 4) ≤ c ∧ c < 2 * 2 ^ (j + 4))
    (hf : ∀ c, c ∉ T → f c = rot (j + 4 + 1) (bord c))
    (hin : ∀ c ∈ T, f c ∈ code n) (hinj : Set.InjOn f T) (hpre : ∀ c ∈ T, Pre (bord c) (f c))
    (hsep : ∀ y, y < 2 ^ (j + 4) → 2 ^ (j + 4) + y ∈ code n → 2 ^ (j + 4) + y ∉ T →
      2 ^ (j + 4) ≤ rot (j + 4 + 1) y → rot (j + 4 + 1) y < 2 * 2 ^ (j + 4) →
      rot (j + 4 + 1) y ∈ code n ∧ ∀ c ∈ T, f c ≠ rot (j + 4 + 1) y)
    (hsmall : ∀ d ∈ code n, bord d < 2 ^ (j + 4))
    (hcls : ∀ d ∈ code n, ∀ u b, bord d = (2 * u + 1) * 2 ^ b → 2 * u + 1 ≤ bord d →
      (2 ^ (j + 4) + u ∈ code n ∧ 2 ^ (j + 4) + u ∉ T) ∨ Loose (code n) f (bord d) ∨ bord d ∈ Z)
    (hZ : ∀ v ∈ Z, ∃ e ∈ code n, bord e = v ∧ ∀ w ∈ Z, w < 2 ^ (j + 4) → ¬ Pre w e) :
    ∃ N, Tight n N := by
  have hb : ∀ y, y < 2 ^ (j + 4) → bord (2 ^ (j + 4) + y) = y := fun y hy => bord_form hy
  have hd : ∀ c ∈ code n, c ∉ T → ∃ y, y < 2 ^ (j + 4) ∧ c = 2 ^ (j + 4) + y ∧
      f c = rot (j + 4 + 1) y ∧ rot (j + 4 + 1) y ∈ code n ∧ ∀ t ∈ T, f t ≠ rot (j + 4 + 1) y := by
    intro c hc hcT
    obtain ⟨h1, h2⟩ := hr c hc hcT
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h1
    have hy : y < 2 ^ (j + 4) := by omega
    have h3 := rot_range hy
    exact ⟨y, hy, rfl, by rw [hf _ hcT, hb y hy], hsep y hy hc hcT h3.1 h3.2⟩
  have cls : ∀ d ∈ code n, bord d ≠ 0 → Loose (code n) f (bord d) ∨ bord d ∈ Z := by
    intro d hd' h0
    obtain ⟨u, b, hu, hv, hp⟩ := rot_odd h0 (hsmall d hd')
    have hle : 2 * u + 1 ≤ bord d := by rw [hv]; exact Nat.le_mul_of_pos_right _ (by positivity)
    rcases hcls d hd' u b hv hle with ⟨h1, h2⟩ | h | h
    · left
      have hu' : u < 2 ^ (j + 4) := hu.trans (hsmall d hd')
      exact ⟨_, h1, by rw [hf _ h2, hb u hu']; exact hp, by rw [hb u hu']; exact not_pre_of_lt hu⟩
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨N, h1, h2⟩ := build (S := code n) (z := z) (free_code n).1 hz hz0 f
    (by
      intro c hc
      by_cases hcT : c ∈ T
      · exact hin c hcT
      · obtain ⟨y, -, -, h, h', -⟩ := hd c hc hcT; rw [h]; exact h')
    (by
      intro c hc d hd' h
      by_cases hcT : c ∈ T <;> by_cases hdT : d ∈ T
      · exact hinj hcT hdT h
      · obtain ⟨y, -, -, h1, -, h2⟩ := hd d hd' hdT
        exact absurd (h.trans h1) (h2 c hcT)
      · obtain ⟨y, -, -, h1, -, h2⟩ := hd c hc hcT
        exact absurd (h.symm.trans h1) (h2 d hdT)
      · obtain ⟨y, -, e1, h1, -⟩ := hd c hc hcT
        obtain ⟨y', -, e2, h2, -⟩ := hd d hd' hdT
        rw [h1, h2] at h; rw [e1, e2, rot_inj h])
    (by
      intro c hc
      by_cases hcT : c ∈ T
      · exact hpre c hcT
      · rw [hf c hcT]; exact rot_pre (hsmall c hc))
    (by
      intro d hd'
      by_cases h0 : bord d = 0
      · exact Or.inl h0
      rcases cls d hd' h0 with h | h
      · exact Or.inr (Or.inl h)
      · right; right
        obtain ⟨e, he, heb, hw⟩ := hZ _ h
        refine ⟨e, he, heb, ?_⟩
        rintro v hv hve ⟨b, hbS, rfl⟩
        rcases cls b hbS hv with h | h
        · exact h
        · exact absurd hve (hw _ h (hsmall b hbS)))
  exact ⟨N, tight_of h1 h2⟩

lemma pre_scale {m t b K : ℕ} (hm : 2 ^ t ≤ m) (h : m * 2 ^ b < 2 ^ K) :
    b + t < K ∧ Pre (m * 2 ^ b) (m * 2 ^ (K - t)) := by
  have hb : b + t < K := by
    by_contra hc
    have h1 : 2 ^ K ≤ 2 ^ (b + t) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (b + t) ≤ m * 2 ^ b := by
      rw [pow_add, mul_comm]; exact Nat.mul_le_mul_right _ hm
    omega
  refine ⟨hb, K - t - b, ?_⟩
  have e : K - t = b + (K - t - b) := by omega
  conv_lhs => rw [e, pow_add, ← mul_assoc]
  rw [show b + (K - t - b) - b = K - t - b by omega]
  exact Nat.mul_div_cancel _ (by positivity)

lemma pre_pow_succ {b j : ℕ} (h : 2 ^ b < 2 ^ (j + 4)) : Pre (2 ^ b) (32 * 2 ^ j + 1) := by
  have hb : b < j + 4 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h
  refine ⟨j + 5 - b, ?_⟩
  have e : 32 * 2 ^ j = 2 ^ (j + 5 - b) * 2 ^ b := by
    rw [← pow_add, show j + 5 - b + b = j + 5 by omega, pow_add]; ring
  rw [e, Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt, zero_add]
  calc 1 < 2 ^ 1 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `3, 5, 6` are not prefixes of `10…0v`. -/
lemma not_pre_sparse {j v w : ℕ} (hv : v < 8) (hw : w = 3 ∨ w = 5 ∨ w = 6) :
    ¬ Pre w (32 * 2 ^ j + v) := by
  intro h
  have hj := Nat.two_pow_pos j
  have e : 32 * 2 ^ j = 2 ^ (j + 5) := by rw [pow_add]; ring
  rw [e] at h
  obtain ⟨i, hi, he, -⟩ := pre_form (by rw [← e]; omega) (by omega) h
  rcases Nat.lt_or_ge (j + 5 - i) 3 with h3 | h3
  · have : v / 2 ^ i = 0 := by
      apply Nat.div_eq_of_lt
      calc v < 2 ^ 3 := hv
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [this] at he
    generalize j + 5 - i = m at *
    interval_cases m <;> omega
  · have : 2 ^ 3 ≤ 2 ^ (j + 5 - i) := Nat.pow_le_pow_right (by norm_num) h3
    have h4 := Nat.le_add_right (2 ^ (j + 5 - i)) (v / 2 ^ i)
    rw [← he] at h4
    have h5 := this.trans h4
    norm_num at h5; omega

section Values
variable (j : ℕ)
lemma p4 : 2 ^ (j + 4) = 16 * 2 ^ j := by rw [pow_add]; ring
lemma rv0 : rot (j + 4 + 1) 0 = 16 * 2 ^ j := by rw [rot_zero, ← p4]; rfl
lemma rv1 : rot (j + 4 + 1) 1 = 24 * 2 ^ j := by
  rw [rot_eq (s := 0) (e := j + 3) (by norm_num) (by norm_num) (by omega), pow_add]; ring
lemma rv2 : rot (j + 4 + 1) 2 = 20 * 2 ^ j := by
  rw [rot_eq (s := 1) (e := j + 2) (by norm_num) (by norm_num) (by omega), pow_add]; ring
lemma rv3 : rot (j + 4 + 1) 3 = 28 * 2 ^ j := by
  rw [rot_eq (s := 1) (e := j + 2) (by norm_num) (by norm_num) (by omega), pow_add]; ring
lemma rq {s e c y w : ℕ} (hs : 2 ^ s = c) (hse : s + 2 + e = j + 4 + 1) (h1 : c ≤ y)
    (h2 : y < 2 * c) (hw : (2 * y + 1) * 2 ^ e = w) : rot (j + 4 + 1) y = w := by
  rw [rot_eq (s := s) (e := e) (by omega) (by rw [pow_succ]; omega) hse, hw]
lemma q1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_add]; ring
lemma q2 : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
lemma q3 : 2 ^ (j + 3) = 8 * 2 ^ j := by rw [pow_add]; ring
lemma q5 : 2 ^ (j + 5) = 32 * 2 ^ j := by rw [pow_add]; ring
end Values

set_option maxHeartbeats 1000000 in
lemma fp2 (j : ℕ) : ∃ N, Tight (32 * 2 ^ j + 2) N := by
  have hP := Nat.two_pow_pos j
  have r0 := rv0 j
  have r1 := rv1 j
  have r2 := rv2 j
  have r3 := rv3 j
  have r4 : rot (j + 4 + 1) (4 * 2 ^ j) = 16 * 2 ^ j + 2 := rq j (e := 1) (q2 j) (by omega) (by omega) (by omega) (by omega)
  have r5 : rot (j + 4 + 1) (8 * 2 ^ j) = 16 * 2 ^ j + 1 := rq j (e := 0) (q3 j) (by omega) (by omega) (by omega) (by omega)
  have r6 : rot (j + 4 + 1) (8 * 2 ^ j + 1) = 16 * 2 ^ j + 3 := rq j (e := 0) (q3 j) (by omega) (by omega) (by omega) (by omega)
  have e1 := q1 j; have e2 := q2 j; have e3 := q3 j; have e4 := p4 j; have e5 := q5 j
  set P := 2 ^ j with hPd
  have mS : ∀ c, c ∈ code (32 * P + 2) ↔ (32 * P + 2) / 2 < c ∧ c ≤ 32 * P + 2 := fun c => mem_code
  let f : ℕ → ℕ := fun c => if c = 32 * P then 32 * P + 1 else if c = 32 * P + 1 then 24 * P else if c = 32 * P + 2 then 32 * P else if c = 24 * P then 32 * P + 2 else rot (j + 4 + 1) (bord c)
  have f0 : f (32 * P) = 32 * P + 1 := by simp only [f]; split_ifs <;> omega
  have b0 : bord (32 * P) = 0 := bord_add (s := j + 5) (by omega) (by omega)
  have f1 : f (32 * P + 1) = 24 * P := by simp only [f]; split_ifs <;> omega
  have b1 : bord (32 * P + 1) = 1 := bord_add (s := j + 5) (by omega) (by omega)
  have f2 : f (32 * P + 2) = 32 * P := by simp only [f]; split_ifs <;> omega
  have b2 : bord (32 * P + 2) = 2 := bord_add (s := j + 5) (by omega) (by omega)
  have f3 : f (24 * P) = 32 * P + 2 := by simp only [f]; split_ifs <;> omega
  have b3 : bord (24 * P) = 8 * P := bord_add (s := j + 4) (by omega) (by omega)
  have bK : ∀ c, 16 * P ≤ c → c < 32 * P → bord c = c - 16 * P := fun c h1 h2 =>
    bord_add (s := j + 4) (by omega) (by omega)
  have bL : ∀ c, 32 * P ≤ c → c < 64 * P → bord c = c - 32 * P := fun c h1 h2 =>
    bord_add (s := j + 5) (by omega) (by omega)
  have mT : ∀ c, c ∈ ({32 * P, 32 * P + 1, 32 * P + 2, 24 * P} : Finset ℕ) ↔ c = 32 * P ∨ c = 32 * P + 1 ∨ c = 32 * P + 2 ∨ c = 24 * P := by
    intro c; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine fam (j := j) (z := 32 * P) f {32 * P, 32 * P + 1, 32 * P + 2, 24 * P} ∅ (by rw [mS]; omega)
    (bord_add (s := j + 5) (by omega) (by omega)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro c hc hcT; rw [mT] at hcT; rw [mS] at hc; omega
  · intro c hcT; rw [mT] at hcT; simp only [f]; split_ifs <;> first | rfl | omega
  · intro c hc; rw [mT] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · rw [f0, mS]; omega
    · rw [f1, mS]; omega
    · rw [f2, mS]; omega
    · rw [f3, mS]; omega
  · intro c hc d hd h
    rw [Finset.mem_coe, mT] at hc hd
    have hc' : (c = 32 * P ∧ f c = 32 * P + 1) ∨ (c = 32 * P + 1 ∧ f c = 24 * P) ∨ (c = 32 * P + 2 ∧ f c = 32 * P) ∨ (c = 24 * P ∧ f c = 32 * P + 2) := by
      rcases hc with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, f0⟩
      · exact Or.inr (Or.inl ⟨rfl, f1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, f2⟩))
      · exact Or.inr (Or.inr (Or.inr (⟨rfl, f3⟩)))
    have hd' : (d = 32 * P ∧ f d = 32 * P + 1) ∨ (d = 32 * P + 1 ∧ f d = 24 * P) ∨ (d = 32 * P + 2 ∧ f d = 32 * P) ∨ (d = 24 * P ∧ f d = 32 * P + 2) := by
      rcases hd with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, f0⟩
      · exact Or.inr (Or.inl ⟨rfl, f1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, f2⟩))
      · exact Or.inr (Or.inr (Or.inr (⟨rfl, f3⟩)))
    clear * - hc' hd' h hP
    rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hd' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · intro c hc; rw [mT] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · rw [f0, b0]; exact pre_zero _
    · rw [f1, b1]; exact ⟨j + 4, by rw [e4]; exact Nat.div_eq_of_lt_le (by omega) (by omega)⟩
    · rw [f2, b2]; exact ⟨j + 4, by rw [e4]; exact Nat.div_eq_of_lt_le (by omega) (by omega)⟩
    · rw [f3, b3]; exact ⟨2, by omega⟩
  · intro y hy hyS hyT h1 h2
    rw [mS] at hyS; rw [mT] at hyT
    have n0 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (0) := fun h => by have := rot_inj h; omega
    have n1 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (1) := fun h => by have := rot_inj h; omega
    have n5 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (8 * P) := fun h => by have := rot_inj h; omega
    generalize rot (j + 4 + 1) y = w at *
    refine ⟨by rw [mS]; omega, ?_⟩
    intro c hc; rw [mT] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · rw [f0]; omega
    · rw [f1]; omega
    · rw [f2]; omega
    · rw [f3]; omega
  · intro d hd; rw [mS] at hd
    rcases Nat.lt_or_ge d (32 * P) with h | h
    · rw [bK d (by omega) h]; omega
    · rw [bL d h (by omega)]; omega
  · intro d hd u b hub hle
    rw [mS] at hd
    have hv : bord d < 16 * P := by
      rcases Nat.lt_or_ge d (32 * P) with h | h
      · rw [bK d (by omega) h]; omega
      · rw [bL d h (by omega)]; omega
    have hB := Nat.two_pow_pos b
    have key : (1 < u) ∨ u = 0 ∨ u = 1 := by omega
    generalize bord d = v at *
    rcases key with h | rfl | rfl 
    · left; rw [mS, mT]; omega
    · right; left
      have hv' : v = 2 ^ b := by omega
      subst hv'
      exact ⟨32 * P, by rw [mS]; omega, by rw [f0]; exact pre_pow_succ (by omega), by rw [b0]; exact not_pre_of_lt (by omega)⟩
    · have hv' : v = 3 * 2 ^ b := by omega
      subst hv'
      right
      exact Or.inl ⟨32 * P + 1, by rw [mS]; omega, by rw [f1]; exact (by have h := (pre_scale (m := 3) (t := 1) (b := b) (K := j + 4) (by norm_num) (by omega)).2; rwa [show 3 * 2 ^ (j + 4 - 1) = 24 * P by show 3 * 2 ^ (j + 3) = _; omega] at h), by rw [b1]; exact not_pre_of_lt (by omega)⟩
  · intro v hv; simp at hv

set_option maxHeartbeats 1000000 in
lemma fp4 (j : ℕ) : ∃ N, Tight (32 * 2 ^ j + 4) N := by
  have hP := Nat.two_pow_pos j
  have r0 := rv0 j
  have r1 := rv1 j
  have r2 := rv2 j
  have r3 := rv3 j
  have r4 : rot (j + 4 + 1) (4 * 2 ^ j) = 16 * 2 ^ j + 2 := rq j (e := 1) (q2 j) (by omega) (by omega) (by omega) (by omega)
  have r5 : rot (j + 4 + 1) (8 * 2 ^ j) = 16 * 2 ^ j + 1 := rq j (e := 0) (q3 j) (by omega) (by omega) (by omega) (by omega)
  have r6 : rot (j + 4 + 1) (8 * 2 ^ j + 1) = 16 * 2 ^ j + 3 := rq j (e := 0) (q3 j) (by omega) (by omega) (by omega) (by omega)
  have e1 := q1 j; have e2 := q2 j; have e3 := q3 j; have e4 := p4 j; have e5 := q5 j
  set P := 2 ^ j with hPd
  have mS : ∀ c, c ∈ code (32 * P + 4) ↔ (32 * P + 4) / 2 < c ∧ c ≤ 32 * P + 4 := fun c => mem_code
  let f : ℕ → ℕ := fun c => if c = 32 * P then 32 * P + 1 else if c = 32 * P + 1 then 32 * P + 3 else if c = 32 * P + 2 then 20 * P else if c = 32 * P + 3 then 24 * P else if c = 32 * P + 4 then 32 * P else if c = 24 * P then 32 * P + 2 else if c = 20 * P then 32 * P + 4 else rot (j + 4 + 1) (bord c)
  have f0 : f (32 * P) = 32 * P + 1 := by simp only [f]; split_ifs <;> omega
  have b0 : bord (32 * P) = 0 := bord_add (s := j + 5) (by omega) (by omega)
  have f1 : f (32 * P + 1) = 32 * P + 3 := by simp only [f]; split_ifs <;> omega
  have b1 : bord (32 * P + 1) = 1 := bord_add (s := j + 5) (by omega) (by omega)
  have f2 : f (32 * P + 2) = 20 * P := by simp only [f]; split_ifs <;> omega
  have b2 : bord (32 * P + 2) = 2 := bord_add (s := j + 5) (by omega) (by omega)
  have f3 : f (32 * P + 3) = 24 * P := by simp only [f]; split_ifs <;> omega
  have b3 : bord (32 * P + 3) = 3 := bord_add (s := j + 5) (by omega) (by omega)
  have f4 : f (32 * P + 4) = 32 * P := by simp only [f]; split_ifs <;> omega
  have b4 : bord (32 * P + 4) = 4 := bord_add (s := j + 5) (by omega) (by omega)
  have f5 : f (24 * P) = 32 * P + 2 := by simp only [f]; split_ifs <;> omega
  have b5 : bord (24 * P) = 8 * P := bord_add (s := j + 4) (by omega) (by omega)
  have f6 : f (20 * P) = 32 * P + 4 := by simp only [f]; split_ifs <;> omega
  have b6 : bord (20 * P) = 4 * P := bord_add (s := j + 4) (by omega) (by omega)
  have bK : ∀ c, 16 * P ≤ c → c < 32 * P → bord c = c - 16 * P := fun c h1 h2 =>
    bord_add (s := j + 4) (by omega) (by omega)
  have bL : ∀ c, 32 * P ≤ c → c < 64 * P → bord c = c - 32 * P := fun c h1 h2 =>
    bord_add (s := j + 5) (by omega) (by omega)
  have mT : ∀ c, c ∈ ({32 * P, 32 * P + 1, 32 * P + 2, 32 * P + 3, 32 * P + 4, 24 * P, 20 * P} : Finset ℕ) ↔ c = 32 * P ∨ c = 32 * P + 1 ∨ c = 32 * P + 2 ∨ c = 32 * P + 3 ∨ c = 32 * P + 4 ∨ c = 24 * P ∨ c = 20 * P := by
    intro c; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine fam (j := j) (z := 32 * P) f {32 * P, 32 * P + 1, 32 * P + 2, 32 * P + 3, 32 * P + 4, 24 * P, 20 * P} {3} (by rw [mS]; omega)
    (bord_add (s := j + 5) (by omega) (by omega)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro c hc hcT; rw [mT] at hcT; rw [mS] at hc; omega
  · intro c hcT; rw [mT] at hcT; simp only [f]; split_ifs <;> first | rfl | omega
  · intro c hc; rw [mT] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [f0, mS]; omega
    · rw [f1, mS]; omega
    · rw [f2, mS]; omega
    · rw [f3, mS]; omega
    · rw [f4, mS]; omega
    · rw [f5, mS]; omega
    · rw [f6, mS]; omega
  · intro c hc d hd h
    rw [Finset.mem_coe, mT] at hc hd
    have hc' : (c = 32 * P ∧ f c = 32 * P + 1) ∨ (c = 32 * P + 1 ∧ f c = 32 * P + 3) ∨ (c = 32 * P + 2 ∧ f c = 20 * P) ∨ (c = 32 * P + 3 ∧ f c = 24 * P) ∨ (c = 32 * P + 4 ∧ f c = 32 * P) ∨ (c = 24 * P ∧ f c = 32 * P + 2) ∨ (c = 20 * P ∧ f c = 32 * P + 4) := by
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, f0⟩
      · exact Or.inr (Or.inl ⟨rfl, f1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, f2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f4⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f5⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, f6⟩))))))
    have hd' : (d = 32 * P ∧ f d = 32 * P + 1) ∨ (d = 32 * P + 1 ∧ f d = 32 * P + 3) ∨ (d = 32 * P + 2 ∧ f d = 20 * P) ∨ (d = 32 * P + 3 ∧ f d = 24 * P) ∨ (d = 32 * P + 4 ∧ f d = 32 * P) ∨ (d = 24 * P ∧ f d = 32 * P + 2) ∨ (d = 20 * P ∧ f d = 32 * P + 4) := by
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, f0⟩
      · exact Or.inr (Or.inl ⟨rfl, f1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, f2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f4⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f5⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, f6⟩))))))
    clear * - hc' hd' h hP
    rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hd' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · intro c hc; rw [mT] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [f0, b0]; exact pre_zero _
    · rw [f1, b1]; exact ⟨j + 5, by rw [e5]; exact Nat.div_eq_of_lt_le (by omega) (by omega)⟩
    · rw [f2, b2]; exact ⟨j + 3, by rw [e3]; exact Nat.div_eq_of_lt_le (by omega) (by omega)⟩
    · rw [f3, b3]; exact ⟨j + 3, by rw [e3]; exact Nat.div_eq_of_lt_le (by omega) (by omega)⟩
    · rw [f4, b4]; exact ⟨j + 3, by rw [e3]; exact Nat.div_eq_of_lt_le (by omega) (by omega)⟩
    · rw [f5, b5]; exact ⟨2, by omega⟩
    · rw [f6, b6]; exact ⟨3, by omega⟩
  · intro y hy hyS hyT h1 h2
    rw [mS] at hyS; rw [mT] at hyT
    have n0 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (0) := fun h => by have := rot_inj h; omega
    have n1 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (1) := fun h => by have := rot_inj h; omega
    have n2 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (2) := fun h => by have := rot_inj h; omega
    have n4 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (4 * P) := fun h => by have := rot_inj h; omega
    have n5 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (8 * P) := fun h => by have := rot_inj h; omega
    generalize rot (j + 4 + 1) y = w at *
    refine ⟨by rw [mS]; omega, ?_⟩
    intro c hc; rw [mT] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [f0]; omega
    · rw [f1]; omega
    · rw [f2]; omega
    · rw [f3]; omega
    · rw [f4]; omega
    · rw [f5]; omega
    · rw [f6]; omega
  · intro d hd; rw [mS] at hd
    rcases Nat.lt_or_ge d (32 * P) with h | h
    · rw [bK d (by omega) h]; omega
    · rw [bL d h (by omega)]; omega
  · intro d hd u b hub hle
    rw [mS] at hd
    have hv : bord d < 16 * P := by
      rcases Nat.lt_or_ge d (32 * P) with h | h
      · rw [bK d (by omega) h]; omega
      · rw [bL d h (by omega)]; omega
    have hB := Nat.two_pow_pos b
    have key : (2 < u ∧ u ≠ 4 * P) ∨ u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 4 * P := by omega
    generalize bord d = v at *
    rcases key with h | rfl | rfl | rfl | h
    · left; rw [mS, mT]; omega
    · right; left
      have hv' : v = 2 ^ b := by omega
      subst hv'
      exact ⟨32 * P, by rw [mS]; omega, by rw [f0]; exact pre_pow_succ (by omega), by rw [b0]; exact not_pre_of_lt (by omega)⟩
    · have hv' : v = 3 * 2 ^ b := by omega
      subst hv'
      right
      rcases b with _ | b
      · right; simp
      · have hB' := Nat.two_pow_pos b
        have hs : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
        exact Or.inl ⟨32 * P + 3, by rw [mS]; omega, by rw [f3]; exact (by have h := (pre_scale (m := 3) (t := 1) (b := b + 1) (K := j + 4) (by norm_num) (by omega)).2; rwa [show 3 * 2 ^ (j + 4 - 1) = 24 * P by show 3 * 2 ^ (j + 3) = _; omega] at h), by rw [b3]; exact not_pre_of_lt (by omega)⟩
    · have hv' : v = 5 * 2 ^ b := by omega
      subst hv'
      right
      exact Or.inl ⟨32 * P + 2, by rw [mS]; omega, by rw [f2]; exact (by have h := (pre_scale (m := 5) (t := 2) (b := b) (K := j + 4) (by norm_num) (by omega)).2; rwa [show 5 * 2 ^ (j + 4 - 2) = 20 * P by show 5 * 2 ^ (j + 2) = _; omega] at h), by rw [b2]; exact not_pre_of_lt (by omega)⟩
    · right; left
      subst h
      have hb0 : b = 0 := by
        by_contra hb
        have h2 : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : (2 * (4 * P) + 1) * 2 ^ 1 ≤ (2 * (4 * P) + 1) * 2 ^ b := Nat.mul_le_mul_left _ h2
        omega
      subst hb0
      have hv' : v = 8 * P + 1 := by omega
      subst hv'
      exact ⟨20 * P, by rw [mS]; omega, by rw [f6]; exact ⟨2, by omega⟩, by rw [b6]; exact not_pre_of_lt (by omega)⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    refine ⟨32 * P + v, by rw [mS]; omega, by rw [bL _ (by omega) (by omega)]; omega, ?_⟩
    intro w hw _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    exact not_pre_sparse (by omega) (by omega)

set_option maxHeartbeats 1000000 in
lemma fp6 (j : ℕ) : ∃ N, Tight (32 * 2 ^ j + 6) N := by
  have hP := Nat.two_pow_pos j
  have r0 := rv0 j
  have r1 := rv1 j
  have r2 := rv2 j
  have r3 := rv3 j
  have r4 : rot (j + 4 + 1) (4 * 2 ^ j) = 16 * 2 ^ j + 2 := rq j (e := 1) (q2 j) (by omega) (by omega) (by omega) (by omega)
  have r5 : rot (j + 4 + 1) (8 * 2 ^ j) = 16 * 2 ^ j + 1 := rq j (e := 0) (q3 j) (by omega) (by omega) (by omega) (by omega)
  have r6 : rot (j + 4 + 1) (8 * 2 ^ j + 1) = 16 * 2 ^ j + 3 := rq j (e := 0) (q3 j) (by omega) (by omega) (by omega) (by omega)
  have e1 := q1 j; have e2 := q2 j; have e3 := q3 j; have e4 := p4 j; have e5 := q5 j
  set P := 2 ^ j with hPd
  have mS : ∀ c, c ∈ code (32 * P + 6) ↔ (32 * P + 6) / 2 < c ∧ c ≤ 32 * P + 6 := fun c => mem_code
  let f : ℕ → ℕ := fun c => if c = 32 * P then 32 * P + 1 else if c = 32 * P + 1 then 32 * P + 3 else if c = 32 * P + 2 then 32 * P + 5 else if c = 32 * P + 3 then 28 * P else if c = 32 * P + 4 then 32 * P else if c = 32 * P + 5 then 20 * P else if c = 32 * P + 6 then 24 * P else if c = 24 * P then 32 * P + 2 else if c = 20 * P then 32 * P + 4 else if c = 24 * P + 1 then 32 * P + 6 else rot (j + 4 + 1) (bord c)
  have f0 : f (32 * P) = 32 * P + 1 := by simp only [f]; split_ifs <;> omega
  have b0 : bord (32 * P) = 0 := bord_add (s := j + 5) (by omega) (by omega)
  have f1 : f (32 * P + 1) = 32 * P + 3 := by simp only [f]; split_ifs <;> omega
  have b1 : bord (32 * P + 1) = 1 := bord_add (s := j + 5) (by omega) (by omega)
  have f2 : f (32 * P + 2) = 32 * P + 5 := by simp only [f]; split_ifs <;> omega
  have b2 : bord (32 * P + 2) = 2 := bord_add (s := j + 5) (by omega) (by omega)
  have f3 : f (32 * P + 3) = 28 * P := by simp only [f]; split_ifs <;> omega
  have b3 : bord (32 * P + 3) = 3 := bord_add (s := j + 5) (by omega) (by omega)
  have f4 : f (32 * P + 4) = 32 * P := by simp only [f]; split_ifs <;> omega
  have b4 : bord (32 * P + 4) = 4 := bord_add (s := j + 5) (by omega) (by omega)
  have f5 : f (32 * P + 5) = 20 * P := by simp only [f]; split_ifs <;> omega
  have b5 : bord (32 * P + 5) = 5 := bord_add (s := j + 5) (by omega) (by omega)
  have f6 : f (32 * P + 6) = 24 * P := by simp only [f]; split_ifs <;> omega
  have b6 : bord (32 * P + 6) = 6 := bord_add (s := j + 5) (by omega) (by omega)
  have f7 : f (24 * P) = 32 * P + 2 := by simp only [f]; split_ifs <;> omega
  have b7 : bord (24 * P) = 8 * P := bord_add (s := j + 4) (by omega) (by omega)
  have f8 : f (20 * P) = 32 * P + 4 := by simp only [f]; split_ifs <;> omega
  have b8 : bord (20 * P) = 4 * P := bord_add (s := j + 4) (by omega) (by omega)
  have f9 : f (24 * P + 1) = 32 * P + 6 := by simp only [f]; split_ifs <;> omega
  have b9 : bord (24 * P + 1) = 8 * P + 1 := bord_add (s := j + 4) (by omega) (by omega)
  have bK : ∀ c, 16 * P ≤ c → c < 32 * P → bord c = c - 16 * P := fun c h1 h2 =>
    bord_add (s := j + 4) (by omega) (by omega)
  have bL : ∀ c, 32 * P ≤ c → c < 64 * P → bord c = c - 32 * P := fun c h1 h2 =>
    bord_add (s := j + 5) (by omega) (by omega)
  have mT : ∀ c, c ∈ ({32 * P, 32 * P + 1, 32 * P + 2, 32 * P + 3, 32 * P + 4, 32 * P + 5, 32 * P + 6, 24 * P, 20 * P, 24 * P + 1} : Finset ℕ) ↔ c = 32 * P ∨ c = 32 * P + 1 ∨ c = 32 * P + 2 ∨ c = 32 * P + 3 ∨ c = 32 * P + 4 ∨ c = 32 * P + 5 ∨ c = 32 * P + 6 ∨ c = 24 * P ∨ c = 20 * P ∨ c = 24 * P + 1 := by
    intro c; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine fam (j := j) (z := 32 * P) f {32 * P, 32 * P + 1, 32 * P + 2, 32 * P + 3, 32 * P + 4, 32 * P + 5, 32 * P + 6, 24 * P, 20 * P, 24 * P + 1} {3, 5, 6} (by rw [mS]; omega)
    (bord_add (s := j + 5) (by omega) (by omega)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro c hc hcT; rw [mT] at hcT; rw [mS] at hc; omega
  · intro c hcT; rw [mT] at hcT; simp only [f]; split_ifs <;> first | rfl | omega
  · intro c hc; rw [mT] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [f0, mS]; omega
    · rw [f1, mS]; omega
    · rw [f2, mS]; omega
    · rw [f3, mS]; omega
    · rw [f4, mS]; omega
    · rw [f5, mS]; omega
    · rw [f6, mS]; omega
    · rw [f7, mS]; omega
    · rw [f8, mS]; omega
    · rw [f9, mS]; omega
  · intro c hc d hd h
    rw [Finset.mem_coe, mT] at hc hd
    have hc' : (c = 32 * P ∧ f c = 32 * P + 1) ∨ (c = 32 * P + 1 ∧ f c = 32 * P + 3) ∨ (c = 32 * P + 2 ∧ f c = 32 * P + 5) ∨ (c = 32 * P + 3 ∧ f c = 28 * P) ∨ (c = 32 * P + 4 ∧ f c = 32 * P) ∨ (c = 32 * P + 5 ∧ f c = 20 * P) ∨ (c = 32 * P + 6 ∧ f c = 24 * P) ∨ (c = 24 * P ∧ f c = 32 * P + 2) ∨ (c = 20 * P ∧ f c = 32 * P + 4) ∨ (c = 24 * P + 1 ∧ f c = 32 * P + 6) := by
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, f0⟩
      · exact Or.inr (Or.inl ⟨rfl, f1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, f2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f4⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f5⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f6⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f7⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f8⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, f9⟩)))))))))
    have hd' : (d = 32 * P ∧ f d = 32 * P + 1) ∨ (d = 32 * P + 1 ∧ f d = 32 * P + 3) ∨ (d = 32 * P + 2 ∧ f d = 32 * P + 5) ∨ (d = 32 * P + 3 ∧ f d = 28 * P) ∨ (d = 32 * P + 4 ∧ f d = 32 * P) ∨ (d = 32 * P + 5 ∧ f d = 20 * P) ∨ (d = 32 * P + 6 ∧ f d = 24 * P) ∨ (d = 24 * P ∧ f d = 32 * P + 2) ∨ (d = 20 * P ∧ f d = 32 * P + 4) ∨ (d = 24 * P + 1 ∧ f d = 32 * P + 6) := by
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, f0⟩
      · exact Or.inr (Or.inl ⟨rfl, f1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, f2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f4⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f5⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f6⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f7⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f8⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, f9⟩)))))))))
    clear * - hc' hd' h hP
    rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hd' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · intro c hc; rw [mT] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [f0, b0]; exact pre_zero _
    · rw [f1, b1]; exact ⟨j + 5, by rw [e5]; exact Nat.div_eq_of_lt_le (by omega) (by omega)⟩
    · rw [f2, b2]; exact ⟨j + 4, by rw [e4]; exact Nat.div_eq_of_lt_le (by omega) (by omega)⟩
    · rw [f3, b3]; exact ⟨j + 3, by rw [e3]; exact Nat.div_eq_of_lt_le (by omega) (by omega)⟩
    · rw [f4, b4]; exact ⟨j + 3, by rw [e3]; exact Nat.div_eq_of_lt_le (by omega) (by omega)⟩
    · rw [f5, b5]; exact ⟨j + 2, by rw [e2]; exact Nat.div_eq_of_lt_le (by omega) (by omega)⟩
    · rw [f6, b6]; exact ⟨j + 2, by rw [e2]; exact Nat.div_eq_of_lt_le (by omega) (by omega)⟩
    · rw [f7, b7]; exact ⟨2, by omega⟩
    · rw [f8, b8]; exact ⟨3, by omega⟩
    · rw [f9, b9]; exact ⟨2, by omega⟩
  · intro y hy hyS hyT h1 h2
    rw [mS] at hyS; rw [mT] at hyT
    have n0 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (0) := fun h => by have := rot_inj h; omega
    have n1 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (1) := fun h => by have := rot_inj h; omega
    have n2 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (2) := fun h => by have := rot_inj h; omega
    have n3 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (3) := fun h => by have := rot_inj h; omega
    have n4 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (4 * P) := fun h => by have := rot_inj h; omega
    have n5 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (8 * P) := fun h => by have := rot_inj h; omega
    have n6 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (8 * P + 1) := fun h => by have := rot_inj h; omega
    generalize rot (j + 4 + 1) y = w at *
    refine ⟨by rw [mS]; omega, ?_⟩
    intro c hc; rw [mT] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [f0]; omega
    · rw [f1]; omega
    · rw [f2]; omega
    · rw [f3]; omega
    · rw [f4]; omega
    · rw [f5]; omega
    · rw [f6]; omega
    · rw [f7]; omega
    · rw [f8]; omega
    · rw [f9]; omega
  · intro d hd; rw [mS] at hd
    rcases Nat.lt_or_ge d (32 * P) with h | h
    · rw [bK d (by omega) h]; omega
    · rw [bL d h (by omega)]; omega
  · intro d hd u b hub hle
    rw [mS] at hd
    have hv : bord d < 16 * P := by
      rcases Nat.lt_or_ge d (32 * P) with h | h
      · rw [bK d (by omega) h]; omega
      · rw [bL d h (by omega)]; omega
    have hB := Nat.two_pow_pos b
    have key : (3 < u ∧ u ≠ 4 * P) ∨ u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 * P := by omega
    generalize bord d = v at *
    rcases key with h | rfl | rfl | rfl | rfl | h
    · left; rw [mS, mT]; omega
    · right; left
      have hv' : v = 2 ^ b := by omega
      subst hv'
      exact ⟨32 * P, by rw [mS]; omega, by rw [f0]; exact pre_pow_succ (by omega), by rw [b0]; exact not_pre_of_lt (by omega)⟩
    · have hv' : v = 3 * 2 ^ b := by omega
      subst hv'
      right
      rcases b with _ | _ | b
      · right; simp
      · right; simp
      · have hB' := Nat.two_pow_pos b
        have hs : 2 ^ (b + 1 + 1) = 4 * 2 ^ b := by rw [pow_succ, pow_succ]; ring
        exact Or.inl ⟨32 * P + 6, by rw [mS]; omega, by rw [f6]; exact (by have h := (pre_scale (m := 3) (t := 1) (b := b + 1 + 1) (K := j + 4) (by norm_num) (by omega)).2; rwa [show 3 * 2 ^ (j + 4 - 1) = 24 * P by show 3 * 2 ^ (j + 3) = _; omega] at h), by rw [b6]; exact not_pre_of_lt (by omega)⟩
    · have hv' : v = 5 * 2 ^ b := by omega
      subst hv'
      right
      rcases b with _ | b
      · right; simp
      · have hB' := Nat.two_pow_pos b
        have hs : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
        exact Or.inl ⟨32 * P + 5, by rw [mS]; omega, by rw [f5]; exact (by have h := (pre_scale (m := 5) (t := 2) (b := b + 1) (K := j + 4) (by norm_num) (by omega)).2; rwa [show 5 * 2 ^ (j + 4 - 2) = 20 * P by show 5 * 2 ^ (j + 2) = _; omega] at h), by rw [b5]; exact not_pre_of_lt (by omega)⟩
    · have hv' : v = 7 * 2 ^ b := by omega
      subst hv'
      right
      exact Or.inl ⟨32 * P + 3, by rw [mS]; omega, by rw [f3]; exact (by have h := (pre_scale (m := 7) (t := 2) (b := b) (K := j + 4) (by norm_num) (by omega)).2; rwa [show 7 * 2 ^ (j + 4 - 2) = 28 * P by show 7 * 2 ^ (j + 2) = _; omega] at h), by rw [b3]; exact not_pre_of_lt (by omega)⟩
    · right; left
      subst h
      have hb0 : b = 0 := by
        by_contra hb
        have h2 : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : (2 * (4 * P) + 1) * 2 ^ 1 ≤ (2 * (4 * P) + 1) * 2 ^ b := Nat.mul_le_mul_left _ h2
        omega
      subst hb0
      have hv' : v = 8 * P + 1 := by omega
      subst hv'
      exact ⟨20 * P, by rw [mS]; omega, by rw [f8]; exact ⟨2, by omega⟩, by rw [b8]; exact not_pre_of_lt (by omega)⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    refine ⟨32 * P + v, by rw [mS]; omega, by rw [bL _ (by omega) (by omega)]; omega, ?_⟩
    intro w hw _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    exact not_pre_sparse (by omega) (by omega)

set_option maxHeartbeats 1000000 in
lemma fm4 (j : ℕ) : ∃ N, Tight (32 * 2 ^ j - 4) N := by
  have hP := Nat.two_pow_pos j
  have r0 := rv0 j
  have r1 : rot (j + 4 + 1) (16 * 2 ^ j - 1) = 32 * 2 ^ j - 1 := rq j (e := 0) (q3 j) (by omega) (by omega) (by omega) (by omega)
  have r2 : rot (j + 4 + 1) (8 * 2 ^ j - 1) = 32 * 2 ^ j - 2 := rq j (e := 1) (q2 j) (by omega) (by omega) (by omega) (by omega)
  have r3 : rot (j + 4 + 1) (16 * 2 ^ j - 2) = 32 * 2 ^ j - 3 := rq j (e := 0) (q3 j) (by omega) (by omega) (by omega) (by omega)
  have r4 : rot (j + 4 + 1) (4 * 2 ^ j - 1) = 32 * 2 ^ j - 4 := rq j (e := 2) (q1 j) (by omega) (by omega) (by omega) (by omega)
  have r5 : rot (j + 4 + 1) (16 * 2 ^ j - 3) = 32 * 2 ^ j - 5 := rq j (e := 0) (q3 j) (by omega) (by omega) (by omega) (by omega)
  have e1 := q1 j; have e2 := q2 j; have e3 := q3 j; have e4 := p4 j; have e5 := q5 j
  set P := 2 ^ j with hPd
  have mS : ∀ c, c ∈ code (32 * P - 4) ↔ (32 * P - 4) / 2 < c ∧ c ≤ 32 * P - 4 := fun c => mem_code
  let f : ℕ → ℕ := fun c => if c = 16 * P - 1 then 32 * P - 4 else if c = 24 * P - 1 then 16 * P - 1 else if c = 20 * P - 1 then 32 * P - 5 else rot (j + 4 + 1) (bord c)
  have f0 : f (16 * P - 1) = 32 * P - 4 := by simp only [f]; split_ifs <;> omega
  have b0 : bord (16 * P - 1) = 8 * P - 1 := bord_add (s := j + 3) (by omega) (by omega)
  have f1 : f (24 * P - 1) = 16 * P - 1 := by simp only [f]; split_ifs <;> omega
  have b1 : bord (24 * P - 1) = 8 * P - 1 := bord_add (s := j + 4) (by omega) (by omega)
  have f2 : f (20 * P - 1) = 32 * P - 5 := by simp only [f]; split_ifs <;> omega
  have b2 : bord (20 * P - 1) = 4 * P - 1 := bord_add (s := j + 4) (by omega) (by omega)
  have bK : ∀ c, 16 * P ≤ c → c < 32 * P → bord c = c - 16 * P := fun c h1 h2 =>
    bord_add (s := j + 4) (by omega) (by omega)
  have bL : ∀ c, 32 * P ≤ c → c < 64 * P → bord c = c - 32 * P := fun c h1 h2 =>
    bord_add (s := j + 5) (by omega) (by omega)
  have mT : ∀ c, c ∈ ({16 * P - 1, 24 * P - 1, 20 * P - 1} : Finset ℕ) ↔ c = 16 * P - 1 ∨ c = 24 * P - 1 ∨ c = 20 * P - 1 := by
    intro c; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine fam (j := j) (z := 16 * P) f {16 * P - 1, 24 * P - 1, 20 * P - 1} {8 * P - 1} (by rw [mS]; omega)
    (bord_add (s := j + 4) (by omega) (by omega)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro c hc hcT; rw [mT] at hcT; rw [mS] at hc; omega
  · intro c hcT; rw [mT] at hcT; simp only [f]; split_ifs <;> first | rfl | omega
  · intro c hc; rw [mT] at hc
    rcases hc with rfl | rfl | rfl
    · rw [f0, mS]; omega
    · rw [f1, mS]; omega
    · rw [f2, mS]; omega
  · intro c hc d hd h
    rw [Finset.mem_coe, mT] at hc hd
    have hc' : (c = 16 * P - 1 ∧ f c = 32 * P - 4) ∨ (c = 24 * P - 1 ∧ f c = 16 * P - 1) ∨ (c = 20 * P - 1 ∧ f c = 32 * P - 5) := by
      rcases hc with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, f0⟩
      · exact Or.inr (Or.inl ⟨rfl, f1⟩)
      · exact Or.inr (Or.inr (⟨rfl, f2⟩))
    have hd' : (d = 16 * P - 1 ∧ f d = 32 * P - 4) ∨ (d = 24 * P - 1 ∧ f d = 16 * P - 1) ∨ (d = 20 * P - 1 ∧ f d = 32 * P - 5) := by
      rcases hd with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, f0⟩
      · exact Or.inr (Or.inl ⟨rfl, f1⟩)
      · exact Or.inr (Or.inr (⟨rfl, f2⟩))
    clear * - hc' hd' h hP
    rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hd' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · intro c hc; rw [mT] at hc
    rcases hc with rfl | rfl | rfl
    · rw [f0, b0]; exact ⟨2, by omega⟩
    · rw [f1, b1]; exact ⟨1, by omega⟩
    · rw [f2, b2]; exact ⟨3, by omega⟩
  · intro y hy hyS hyT h1 h2
    rw [mS] at hyS; rw [mT] at hyT
    have n1 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (16 * P - 1) := fun h => by have := rot_inj h; omega
    have n2 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (8 * P - 1) := fun h => by have := rot_inj h; omega
    have n3 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (16 * P - 2) := fun h => by have := rot_inj h; omega
    have n4 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (4 * P - 1) := fun h => by have := rot_inj h; omega
    have n5 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (16 * P - 3) := fun h => by have := rot_inj h; omega
    generalize rot (j + 4 + 1) y = w at *
    refine ⟨by rw [mS]; omega, ?_⟩
    intro c hc; rw [mT] at hc
    rcases hc with rfl | rfl | rfl
    · rw [f0]; omega
    · rw [f1]; omega
    · rw [f2]; omega
  · intro d hd; have := bord_lt (N := d) (by rw [mS] at hd; omega); rw [mS] at hd
    rcases Nat.lt_or_ge d (16 * P) with h | h
    · omega
    · rw [bK d h (by omega)]; omega
  · intro d hd u b hub hle
    rw [mS] at hd
    have hv : bord d ≤ 16 * P - 4 := by
      rcases Nat.lt_or_ge d (16 * P) with h | h
      · have : d = 16 * P - 1 := by omega
        subst this; omega
      · rw [bK d h (by omega)]; omega
    have hB := Nat.two_pow_pos b
    have key : ¬ (u = 8 * P - 1 ∨ u = 4 * P - 1) ∨ u = 8 * P - 1 ∨ u = 4 * P - 1 := by omega
    generalize bord d = v at *
    rcases key with h | h | h
    · left; rw [mS, mT]; omega
    · omega
    · right; right
      rcases b with _ | b
      · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      · exfalso
        have : (2 * u + 1) * 2 ≤ (2 * u + 1) * 2 ^ (b + 1) := by
          apply Nat.mul_le_mul_left; rw [pow_succ]; have := Nat.two_pow_pos b; omega
        omega
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl
    · refine ⟨24 * P - 1, by rw [mS]; omega, b1, ?_⟩
      intro w hw _ ⟨i, hi⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases i with _ | _ | _ | i
      · simp at hi; omega
      · simp at hi; omega
      · simp at hi; omega
      · have : (24 * P - 1) / 2 ^ (i + 1 + 1 + 1) ≤ (24 * P - 1) / 8 := by
          apply Nat.div_le_div_left _ (by norm_num)
          rw [pow_succ, pow_succ, pow_succ]; have := Nat.two_pow_pos i; omega
        omega

set_option maxHeartbeats 1000000 in
lemma fm6 (j : ℕ) : ∃ N, Tight (32 * 2 ^ j - 6) N := by
  have hP := Nat.two_pow_pos j
  have r0 := rv0 j
  have r1 : rot (j + 4 + 1) (16 * 2 ^ j - 1) = 32 * 2 ^ j - 1 := rq j (e := 0) (q3 j) (by omega) (by omega) (by omega) (by omega)
  have r2 : rot (j + 4 + 1) (8 * 2 ^ j - 1) = 32 * 2 ^ j - 2 := rq j (e := 1) (q2 j) (by omega) (by omega) (by omega) (by omega)
  have r3 : rot (j + 4 + 1) (16 * 2 ^ j - 2) = 32 * 2 ^ j - 3 := rq j (e := 0) (q3 j) (by omega) (by omega) (by omega) (by omega)
  have r4 : rot (j + 4 + 1) (4 * 2 ^ j - 1) = 32 * 2 ^ j - 4 := rq j (e := 2) (q1 j) (by omega) (by omega) (by omega) (by omega)
  have r5 : rot (j + 4 + 1) (16 * 2 ^ j - 3) = 32 * 2 ^ j - 5 := rq j (e := 0) (q3 j) (by omega) (by omega) (by omega) (by omega)
  have r6 : rot (j + 4 + 1) (16 * 2 ^ j - 4) = 32 * 2 ^ j - 7 := rq j (e := 0) (q3 j) (by omega) (by omega) (by omega) (by omega)
  have r7 : rot (j + 4 + 1) (2 * 2 ^ j - 1) = 32 * 2 ^ j - 8 := rq j (s := j) (e := 3) (rfl) (by omega) (by omega) (by omega) (by omega)
  have r8 : rot (j + 4 + 1) (16 * 2 ^ j - 5) = 32 * 2 ^ j - 9 := rq j (e := 0) (q3 j) (by omega) (by omega) (by omega) (by omega)
  have e1 := q1 j; have e2 := q2 j; have e3 := q3 j; have e4 := p4 j; have e5 := q5 j
  set P := 2 ^ j with hPd
  have mS : ∀ c, c ∈ code (32 * P - 6) ↔ (32 * P - 6) / 2 < c ∧ c ≤ 32 * P - 6 := fun c => mem_code
  let f : ℕ → ℕ := fun c => if c = 16 * P - 1 then 16 * P - 2 else if c = 16 * P - 2 then 32 * P - 7 else if c = 24 * P - 1 then 16 * P - 1 else if c = 20 * P - 1 then 32 * P - 8 else if c = 18 * P - 1 then 32 * P - 9 else rot (j + 4 + 1) (bord c)
  have f0 : f (16 * P - 1) = 16 * P - 2 := by simp only [f]; split_ifs <;> omega
  have b0 : bord (16 * P - 1) = 8 * P - 1 := bord_add (s := j + 3) (by omega) (by omega)
  have f1 : f (16 * P - 2) = 32 * P - 7 := by simp only [f]; split_ifs <;> omega
  have b1 : bord (16 * P - 2) = 8 * P - 2 := bord_add (s := j + 3) (by omega) (by omega)
  have f2 : f (24 * P - 1) = 16 * P - 1 := by simp only [f]; split_ifs <;> omega
  have b2 : bord (24 * P - 1) = 8 * P - 1 := bord_add (s := j + 4) (by omega) (by omega)
  have f3 : f (20 * P - 1) = 32 * P - 8 := by simp only [f]; split_ifs <;> omega
  have b3 : bord (20 * P - 1) = 4 * P - 1 := bord_add (s := j + 4) (by omega) (by omega)
  have f4 : f (18 * P - 1) = 32 * P - 9 := by simp only [f]; split_ifs <;> omega
  have b4 : bord (18 * P - 1) = 2 * P - 1 := bord_add (s := j + 4) (by omega) (by omega)
  have bK : ∀ c, 16 * P ≤ c → c < 32 * P → bord c = c - 16 * P := fun c h1 h2 =>
    bord_add (s := j + 4) (by omega) (by omega)
  have bL : ∀ c, 32 * P ≤ c → c < 64 * P → bord c = c - 32 * P := fun c h1 h2 =>
    bord_add (s := j + 5) (by omega) (by omega)
  have mT : ∀ c, c ∈ ({16 * P - 1, 16 * P - 2, 24 * P - 1, 20 * P - 1, 18 * P - 1} : Finset ℕ) ↔ c = 16 * P - 1 ∨ c = 16 * P - 2 ∨ c = 24 * P - 1 ∨ c = 20 * P - 1 ∨ c = 18 * P - 1 := by
    intro c; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine fam (j := j) (z := 16 * P) f {16 * P - 1, 16 * P - 2, 24 * P - 1, 20 * P - 1, 18 * P - 1} {8 * P - 1, 4 * P - 1} (by rw [mS]; omega)
    (bord_add (s := j + 4) (by omega) (by omega)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro c hc hcT; rw [mT] at hcT; rw [mS] at hc; omega
  · intro c hcT; rw [mT] at hcT; simp only [f]; split_ifs <;> first | rfl | omega
  · intro c hc; rw [mT] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [f0, mS]; omega
    · rw [f1, mS]; omega
    · rw [f2, mS]; omega
    · rw [f3, mS]; omega
    · rw [f4, mS]; omega
  · intro c hc d hd h
    rw [Finset.mem_coe, mT] at hc hd
    have hc' : (c = 16 * P - 1 ∧ f c = 16 * P - 2) ∨ (c = 16 * P - 2 ∧ f c = 32 * P - 7) ∨ (c = 24 * P - 1 ∧ f c = 16 * P - 1) ∨ (c = 20 * P - 1 ∧ f c = 32 * P - 8) ∨ (c = 18 * P - 1 ∧ f c = 32 * P - 9) := by
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, f0⟩
      · exact Or.inr (Or.inl ⟨rfl, f1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, f2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, f4⟩))))
    have hd' : (d = 16 * P - 1 ∧ f d = 16 * P - 2) ∨ (d = 16 * P - 2 ∧ f d = 32 * P - 7) ∨ (d = 24 * P - 1 ∧ f d = 16 * P - 1) ∨ (d = 20 * P - 1 ∧ f d = 32 * P - 8) ∨ (d = 18 * P - 1 ∧ f d = 32 * P - 9) := by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, f0⟩
      · exact Or.inr (Or.inl ⟨rfl, f1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, f2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, f3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, f4⟩))))
    clear * - hc' hd' h hP
    rcases hc' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hd' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · intro c hc; rw [mT] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [f0, b0]; exact ⟨1, by omega⟩
    · rw [f1, b1]; exact ⟨2, by omega⟩
    · rw [f2, b2]; exact ⟨1, by omega⟩
    · rw [f3, b3]; exact ⟨3, by omega⟩
    · rw [f4, b4]; exact ⟨4, by omega⟩
  · intro y hy hyS hyT h1 h2
    rw [mS] at hyS; rw [mT] at hyT
    have n1 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (16 * P - 1) := fun h => by have := rot_inj h; omega
    have n2 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (8 * P - 1) := fun h => by have := rot_inj h; omega
    have n3 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (16 * P - 2) := fun h => by have := rot_inj h; omega
    have n4 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (4 * P - 1) := fun h => by have := rot_inj h; omega
    have n5 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (16 * P - 3) := fun h => by have := rot_inj h; omega
    have n6 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (16 * P - 4) := fun h => by have := rot_inj h; omega
    have n7 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (2 * P - 1) := fun h => by have := rot_inj h; omega
    have n8 : rot (j + 4 + 1) y ≠ rot (j + 4 + 1) (16 * P - 5) := fun h => by have := rot_inj h; omega
    rw [r1] at n1; rw [r2] at n2; rw [r3] at n3; rw [r4] at n4; rw [r5] at n5
    rw [r6] at n6; rw [r7] at n7; rw [r8] at n8
    generalize rot (j + 4 + 1) y = w at *
    clear * - h1 h2 n1 n2 n3 n4 n5 n6 n7 n8 hP mS mT f0 f1 f2 f3 f4 e4
    have g1 : w < 32 * P - 1 := by clear * - h2 n1 e4; omega
    have g2 : w < 32 * P - 2 := by clear * - g1 n2; omega
    have g3 : w < 32 * P - 3 := by clear * - g2 n3; omega
    have g4 : w < 32 * P - 4 := by clear * - g3 n4; omega
    have g5 : w < 32 * P - 5 := by clear * - g4 n5; omega
    clear n1 n2 n3 n4 n5 g1 g2 g3 g4 h2
    refine ⟨by rw [mS]; clear n6 n7 n8; omega, ?_⟩
    intro c hc; rw [mT] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [f0]; omega
    · rw [f1]; omega
    · rw [f2]; omega
    · rw [f3]; omega
    · rw [f4]; omega
  · intro d hd; have := bord_lt (N := d) (by rw [mS] at hd; omega); rw [mS] at hd
    rcases Nat.lt_or_ge d (16 * P) with h | h
    · omega
    · rw [bK d h (by omega)]; omega
  · intro d hd u b hub hle
    rw [mS] at hd
    have hv : bord d ≤ 16 * P - 6 := by
      rcases Nat.lt_or_ge d (16 * P) with h | h
      · have : d = 16 * P - 1 ∨ d = 16 * P - 2 := by omega
        rcases this with rfl | rfl <;> omega
      · rw [bK d h (by omega)]; omega
    have hB := Nat.two_pow_pos b
    have key : ¬ (u = 8 * P - 1 ∨ u = 4 * P - 1 ∨ u = 2 * P - 1) ∨ u = 8 * P - 1 ∨ u = 4 * P - 1 ∨ u = 2 * P - 1 := by omega
    generalize bord d = v at *
    rcases key with h | h | h | h
    · left; rw [mS, mT]; omega
    · omega
    · right; right
      rcases b with _ | b
      · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      · exfalso
        have : (2 * u + 1) * 2 ≤ (2 * u + 1) * 2 ^ (b + 1) := by
          apply Nat.mul_le_mul_left; rw [pow_succ]; have := Nat.two_pow_pos b; omega
        omega
    · rcases b with _ | _ | b
      · right; right; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      · right; left
        have hv' : v = 8 * P - 2 := by omega
        subst hv'
        exact ⟨20 * P - 1, by rw [mS]; omega, by rw [f3]; exact ⟨2, by omega⟩, by rw [b3]; exact not_pre_of_lt (by omega)⟩
      · exfalso
        have : (2 * u + 1) * 4 ≤ (2 * u + 1) * 2 ^ (b + 1 + 1) := by
          apply Nat.mul_le_mul_left; rw [pow_succ, pow_succ]; have := Nat.two_pow_pos b; omega
        omega
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · refine ⟨24 * P - 1, by rw [mS]; omega, b2, ?_⟩
      intro w hw _ ⟨i, hi⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases i with _ | _ | _ | i
      · simp at hi; omega
      · simp at hi; omega
      · simp at hi; omega
      · have : (24 * P - 1) / 2 ^ (i + 1 + 1 + 1) ≤ (24 * P - 1) / 8 := by
          apply Nat.div_le_div_left _ (by norm_num)
          rw [pow_succ, pow_succ, pow_succ]; have := Nat.two_pow_pos i; omega
        omega
    · refine ⟨20 * P - 1, by rw [mS]; omega, b3, ?_⟩
      intro w hw _ ⟨i, hi⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases i with _ | _ | _ | i
      · simp at hi; omega
      · simp at hi; omega
      · simp at hi; omega
      · have : (20 * P - 1) / 2 ^ (i + 1 + 1 + 1) ≤ (20 * P - 1) / 8 := by
          apply Nat.div_le_div_left _ (by norm_num)
          rw [pow_succ, pow_succ, pow_succ]; have := Nat.two_pow_pos i; omega
        omega

lemma sum_code_succ (K : ℕ) : ∑ c ∈ code (2 * 2 ^ (K + 1) + 1), gap c
    = ∑ c ∈ code (2 * 2 ^ (K + 1)), gap c + (K + 2) := by
  have hQ := Nat.two_pow_pos K
  have e1 : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
  have e2 : 2 ^ (K + 2) = 4 * 2 ^ K := by ring
  have h : code (2 * 2 ^ (K + 1) + 1) = insert (2 * 2 ^ (K + 1) + 1) (code (2 * 2 ^ (K + 1))) := by
    ext c; rw [Finset.mem_insert, mem_code, mem_code]; omega
  have hg : gap (2 * 2 ^ (K + 1) + 1) = K + 2 := by
    have e : 2 * 2 ^ (K + 1) + 1 = 2 ^ (K + 2) + 1 := by omega
    unfold gap
    rw [e, bord_form (by omega), size_form (by omega)]; simp
  rw [h, Finset.sum_insert (by rw [mem_code]; omega), hg, Nat.add_comm]

lemma log_size {N : ℕ} (h : N ≠ 0) : Nat.log 2 N + 1 = Nat.size N := by
  obtain ⟨s, r, hr, rfl⟩ := form N h
  rw [size_form hr, Nat.log_eq_of_pow_le_of_lt_pow (m := s) (by omega) (by rw [pow_succ]; omega)]

lemma covers_mono {m n N : ℕ} (h : m ≤ n) (hN : Covers n N) : Covers m N :=
  fun c h1 h2 => hN c h1 (h2.trans h)

lemma covers_ne_zero {n N : ℕ} (hn : 1 ≤ n) (h : Covers n N) : N ≠ 0 := by
  rintro rfl; exact not_infix_zero one_ne_zero (h 1 le_rfl hn)

/-- The leading word of a covering number with no spare 1-bits. -/
lemma head_word {n N : ℕ} (hn : 1 ≤ n) (hN : Covers n N) (ho : ones N = (n + 1) / 2) :
    ∃ c ∈ code n, Pre c N ∧ ¬ Has (bord N) c := by
  have hN0 := covers_ne_zero hn hN
  by_contra hno
  push Not at hno
  have hc := (covers_iff n N).1 hN
  have h2 : ∀ c ∈ code n, Has (bord N) c := by
    intro c hc'
    rcases (infix_iff ((free_code n).1 c hc') hN0).1 (hc c hc') with h | h
    · exact hno c hc' h
    · exact h
  have h3 := card_le_ones (free_code n) h2
  obtain ⟨s, r, hr, rfl⟩ := form N hN0
  rw [bord_form hr, card_code] at h3
  rw [ones_form hr] at ho; omega

lemma exists_pow_tail {N : ℕ} (h : N ≠ 0) : ∃ R ∈ tails N, bord R = 0 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hb : bord N = 0
    · exact ⟨N, by rw [tails_pos h]; exact Finset.mem_insert_self _ _, hb⟩
    · obtain ⟨R, hR, h0⟩ := ih _ (bord_lt h) hb
      exact ⟨R, by rw [tails_pos h]; exact Finset.mem_insert_of_mem hR, h0⟩

/-- With no spare 1-bits, every tail starts with a word of `S`. -/
lemma tail_word {S : Finset ℕ} (hS : Free S) {N : ℕ} (hN : ∀ c ∈ S, Has N c)
    (ho : ones N = S.card) : ∀ R ∈ tails N, ∃ d ∈ S, Pre d R := by
  obtain ⟨t, ht, hi⟩ := assign hS hN
  have h : S.image t = tails N := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx; exact (ht c hc).1
    · rw [Finset.card_image_of_injOn hi, card_tails, ho]
  intro R hR
  rw [← h] at hR
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hR
  exact ⟨c, hc, (ht c hc).2⟩

/-- With no spare 1-bits, each word of `S` starts exactly one tail. -/
lemma tail_unique {S : Finset ℕ} (hS : Free S) {N : ℕ} (hN : ∀ c ∈ S, Has N c)
    (ho : ones N = S.card) {c R R' : ℕ} (hc : c ∈ S) (hR : R ∈ tails N) (hR' : R' ∈ tails N)
    (h : Pre c R) (h' : Pre c R') : R = R' := by
  obtain ⟨t, ht, hi⟩ := assign hS hN
  have himg : S.image t = tails N := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx; exact (ht c hc).1
    · rw [Finset.card_image_of_injOn hi, card_tails, ho]
  have key : ∀ R ∈ tails N, Pre c R → R = t c := by
    intro R hR h
    rw [← himg] at hR
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hR
    rcases pre_total h (ht d hd).2 with h1 | h1
    · rw [hS.2 c hc d hd h1]
    · rw [hS.2 d hd c hc h1]
  rw [key R hR h, key R' hR' h']

lemma pow_of_bord {d : ℕ} (h : d ≠ 0) (hb : bord d = 0) : ∃ s, d = 2 ^ s := by
  obtain ⟨s, r, hr, rfl⟩ := form d h
  rw [bord_form hr] at hb; exact ⟨s, by omega⟩

lemma smith_succ_big (K : ℕ) :
    a (2 * 2 ^ (K + 1) + 1) = 2 ^ (K + 1 + Nat.size (a (2 * 2 ^ (K + 1)))) + a (2 * 2 ^ (K + 1)) := by
  obtain ⟨W, hW⟩ := tight_pow (K + 1) (by omega)
  have hQ := Nat.two_pow_pos K
  have e1 : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
  have e2 : 2 ^ (K + 2) = 4 * 2 ^ K := by ring
  set n := 2 * 2 ^ (K + 1) with hn
  set A := a n with hA
  obtain ⟨hAo, hAs⟩ := ones_a_of_tight hW
  have hAc : Covers n A := covers_a n
  have hA0 : A ≠ 0 := covers_ne_zero (by omega) hAc
  set L := Nat.size A with hL
  have hAL : A < 2 ^ L := Nat.lt_size_self A
  have hAL2 : A < 2 ^ (K + 1 + L) :=
    hAL.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  set N0 := 2 ^ (K + 1 + L) + A with hN0
  have hbN0 : bord N0 = A := bord_form hAL2
  have hN00 : N0 ≠ 0 := by omega
  have hpre : Pre (n + 1) N0 := by
    obtain ⟨s, r, hr, hs⟩ := form A hA0
    have hLs : L = s + 1 := by rw [hL, hs, size_form hr]
    refine ⟨s, ?_⟩
    have : N0 = r + 2 ^ s * (n + 1) := by
      rw [hN0, hs, hLs, hn]; ring
    rw [this, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add]
  have hN0c : Covers (n + 1) N0 := by
    intro m h1 h2
    rcases Nat.lt_or_ge m (n + 1) with h | h
    · exact has_of_bord hN00 (by omega) (by rw [hbN0]; exact hAc m h1 (by omega))
    · obtain rfl : m = n + 1 := by omega
      exact has_of_pre (by omega) hpre
  have hT : Tight (n + 1) N0 := by
    refine ⟨hN0c, ?_⟩
    rw [sum_code_succ K, ← hAs, hN0, size_form hAL2]; omega
  obtain ⟨hBo, hBs⟩ := ones_a_of_tight hT
  have hBc : Covers (n + 1) (a (n + 1)) := covers_a (n + 1)
  have hle : a (n + 1) ≤ N0 := a_le hN0c
  set B := a (n + 1) with hB
  have hB0 : B ≠ 0 := covers_ne_zero (by omega) hBc
  have hBsz : Nat.size B = K + 2 + L := by rw [hBs, sum_code_succ K, ← hAs]; omega
  have hBh := (covers_iff _ _).1 hBc
  obtain ⟨c, hc, hcB, hcn⟩ := head_word (by omega) hBc hBo
  have hcm := mem_code.1 hc
  have hothers : ∀ d ∈ code (n + 1), d ≠ c → Has (bord B) d := by
    intro d hd hdc
    rcases (infix_iff ((free_code _).1 d hd) hB0).1 (hBh d hd) with h | h
    · rcases pre_total h hcB with h' | h'
      · exact absurd ((free_code _).2 d hd c hc h') hdc
      · exact absurd ((free_code _).2 c hc d hd h').symm hdc
    · exact h
  apply le_antisymm hle
  obtain ⟨s, r, hr, hBr⟩ := form B hB0
  have hsz : s = K + 1 + L := by rw [hBr, size_form hr] at hBsz; omega
  have hbB : bord B = r := by rw [hBr, bord_form hr]
  rcases Nat.lt_trichotomy c n with h | h | h
  · -- the leading word is short: `B` is too large
    exfalso
    obtain ⟨y, hy, hcy⟩ : ∃ y, y < 2 ^ (K + 1) ∧ c = 2 ^ (K + 1) + y := ⟨c - 2 ^ (K + 1), by omega, by omega⟩
    obtain ⟨i, hi⟩ := hcB
    have h1 : c * 2 ^ i ≤ B := by rw [← hi]; exact Nat.div_mul_le_self _ _
    have h2 : B < (c + 1) * 2 ^ i := by
      have := Nat.lt_div_mul_add (a := B) (Nat.two_pow_pos i)
      rw [hi] at this; rw [add_mul]; omega
    have hiL : L ≤ i := by
      by_contra hlt
      have h3 : (c + 1) * 2 ^ i ≤ 2 ^ (K + 2) * 2 ^ i := Nat.mul_le_mul_right _ (by omega)
      have h4 : 2 ^ (K + 2) * 2 ^ i ≤ 2 ^ s := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h3 : (2 ^ (K + 1) + 1) * 2 ^ L ≤ c * 2 ^ i :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hiL)
    have h4 : (2 ^ (K + 1) + 1) * 2 ^ L = 2 ^ (K + 1 + L) + 2 ^ L := by ring
    omega
  · -- the leading word is the power of two: it would have to occur at the end as well
    exfalso
    have hS : Free ((code (n + 1)).erase c) :=
      ⟨fun d hd => (free_code _).1 d (Finset.mem_of_mem_erase hd),
        fun d hd d' hd' => (free_code _).2 d (Finset.mem_of_mem_erase hd) d' (Finset.mem_of_mem_erase hd')⟩
    have hh : ∀ d ∈ (code (n + 1)).erase c, Has (bord B) d := fun d hd =>
      hothers d (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd)
    have ho : ones (bord B) = ((code (n + 1)).erase c).card := by
      rw [Finset.card_erase_of_mem hc, card_code, hbB]
      rw [hBr, ones_form hr] at hBo; omega
    have hr0 : bord B ≠ 0 := by
      intro h0
      have := hothers (n + 1) (mem_code.2 (by omega)) (by omega)
      rw [h0] at this; exact not_infix_zero (by omega) this
    obtain ⟨R, hR, hR0⟩ := exists_pow_tail hr0
    obtain ⟨d, hd, hdR⟩ := tail_word hS hh ho R hR
    have hd0 : d ≠ 0 := hS.1 d hd
    have hbd : bord d = 0 := by
      have := pre_le (pre_bord (tails_le R hR).1 hd0 hdR); omega
    obtain ⟨t, rfl⟩ := pow_of_bord hd0 hbd
    have hd1 := mem_code.1 (Finset.mem_of_mem_erase hd)
    apply Finset.ne_of_mem_erase hd
    have h1 : t < K + 3 := by
      apply (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1
      rw [pow_add]; omega
    have h2 : K + 1 < t := by
      apply (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1; omega
    obtain rfl : t = K + 2 := by omega
    omega
  · -- the leading word is `2^k + 1`: what remains covers `1..2^k`
    obtain rfl : c = n + 1 := by omega
    have : A ≤ bord B := by
      apply a_le
      rw [covers_iff]
      intro d hd
      have := mem_code.1 hd
      exact hothers d (mem_code.2 (by omega)) (by omega)
    rw [hN0, hBr, hsz]; omega

lemma a_eq {n N : ℕ} (h : Covers n N) (h' : ∀ M < N, ¬ Covers n M) : a n = N := by
  apply le_antisymm (a_le h)
  by_contra hlt
  exact h' _ (by omega) (covers_a n)

instance (n N : ℕ) : Decidable (Covers n N) :=
  decidable_of_iff (∀ m ∈ Finset.Icc 1 n, Nat.digits 2 m <:+: Nat.digits 2 N)
    ⟨fun h m h1 h2 => h m (Finset.mem_Icc.2 ⟨h1, h2⟩),
      fun h m hm => h m (Finset.mem_Icc.1 hm).1 (Finset.mem_Icc.1 hm).2⟩

lemma a_zero : a 0 = 0 := a_eq (by decide) (by decide)
lemma a_one : a 1 = 1 := a_eq (by decide) (by decide)
lemma a_two : a 2 = 2 := a_eq (by decide) (by decide)
lemma a_three : a 3 = 6 := a_eq (by decide) (by decide)

/-- **Conjecture 2** (Smith): `a(2^k + 1)` is `a(2^k)` with `2^(k-1)` written in front. -/
theorem smith_succ (k : ℕ) :
    a (2 ^ k + 1) = 2 ^ (k + Nat.log 2 (a (2 ^ k))) + a (2 ^ k) := by
  rcases k with _ | _ | K
  · simp [a_one, a_two]
  · have h : Nat.log 2 2 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    simp [a_two, a_three, h]
  · have h := smith_succ_big K
    have e : 2 * 2 ^ (K + 1) = 2 ^ (K + 1 + 1) := by ring
    rw [e] at h
    have h0 : a (2 ^ (K + 1 + 1)) ≠ 0 := covers_ne_zero (Nat.one_le_two_pow) (covers_a _)
    rw [h, ← log_size h0]
    congr 2; omega

/-- `n = 2j - 1` needs nothing beyond `n = 2j`, unless `j` is a power of two. -/
lemma tight_odd {j N : ℕ} (hb : bord j ≠ 0) (h : Tight (2 * j) N) : Tight (2 * j - 1) N := by
  have hj : j ≠ 0 := by rintro rfl; simp [bord] at hb
  refine ⟨covers_mono (by omega) h.1, ?_⟩
  have e1 : code (2 * j) = insert (2 * j) (Finset.Ioc j (2 * j - 1)) := by
    ext c; rw [Finset.mem_insert, mem_code, Finset.mem_Ioc]; omega
  have e2 : code (2 * j - 1) = insert j (Finset.Ioc j (2 * j - 1)) := by
    ext c; rw [Finset.mem_insert, mem_code, Finset.mem_Ioc]; omega
  rw [h.2, e1, e2, Finset.sum_insert (by rw [Finset.mem_Ioc]; omega),
    Finset.sum_insert (by rw [Finset.mem_Ioc]; omega), gap_double hb]

lemma tight_small (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 22) : ∃ N, Tight n N := by
  interval_cases n
  · exact ⟨1, by unfold Tight; decide +kernel⟩
  · exact ⟨2, by unfold Tight; decide +kernel⟩
  · exact ⟨6, by unfold Tight; decide +kernel⟩
  · exact ⟨12, by unfold Tight; decide +kernel⟩
  · exact ⟨44, by unfold Tight; decide +kernel⟩
  · exact ⟨44, by unfold Tight; decide +kernel⟩
  · exact ⟨92, by unfold Tight; decide +kernel⟩
  · exact ⟨184, by unfold Tight; decide +kernel⟩
  · exact ⟨1208, by unfold Tight; decide +kernel⟩
  · exact ⟨1256, by unfold Tight; decide +kernel⟩
  · exact ⟨4792, by unfold Tight; decide +kernel⟩
  · exact ⟨4792, by unfold Tight; decide +kernel⟩
  · exact ⟨9912, by unfold Tight; decide +kernel⟩
  · exact ⟨9912, by unfold Tight; decide +kernel⟩
  · exact ⟨19832, by unfold Tight; decide +kernel⟩
  · exact ⟨39664, by unfold Tight; decide +kernel⟩
  · exact ⟨563952, by unfold Tight; decide +kernel⟩
  · exact ⟨576464, by unfold Tight; decide +kernel⟩
  · exact ⟨4496112, by unfold Tight; decide +kernel⟩
  · exact ⟨4499184, by unfold Tight; decide +kernel⟩
  · exact ⟨17996528, by unfold Tight; decide +kernel⟩
  · exact ⟨17997488, by unfold Tight; decide +kernel⟩

lemma tight_window {n m : ℕ} (hn : 1 ≤ n) (hm : 3 ≤ m) (h1 : 2 ^ m ≤ n + 7) (h2 : n ≤ 2 ^ m + 6) :
    ∃ N, Tight n N := by
  rcases Nat.lt_or_ge m 5 with h | h
  · apply tight_small n hn
    have : 2 ^ m ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 5 := ⟨m - 5, by omega⟩
  have hP := Nat.two_pow_pos j
  have e3 := q3 j; have e4 := p4 j; have e5 := q5 j
  rw [e5] at h1 h2
  have odd : ∀ i, bord i ≠ 0 → (∃ N, Tight (2 * i) N) → ∃ N, Tight (2 * i - 1) N :=
    fun i hb ⟨N, hN⟩ => ⟨N, tight_odd hb hN⟩
  have tm6 := fm6 j; have tm4 := fm4 j; have tp2 := fp2 j; have tp4 := fp4 j; have tp6 := fp6 j
  have tm2 := tight_near (j + 4) 2 (by omega) (Or.inr rfl)
  have tm1 := tight_near (j + 4) 1 (by omega) (Or.inl rfl)
  have t0 := tight_pow (j + 4) (by omega)
  rw [e4] at tm2 tm1 t0
  have lo : ∀ x, 1 ≤ x → x ≤ 3 → bord (16 * 2 ^ j - x) ≠ 0 := by
    intro x h1 h2
    rw [bord_add (s := j + 3) (r := 8 * 2 ^ j - x) (by omega) (by omega)]; omega
  have hi : ∀ x, 1 ≤ x → x ≤ 3 → bord (16 * 2 ^ j + x) ≠ 0 := by
    intro x h1 h2
    rw [bord_add (s := j + 4) (r := x) (by omega) (by omega)]; omega
  have cast : ∀ {x y : ℕ}, x = y → (∃ N, Tight x N) → ∃ N, Tight y N := fun h => h ▸ id
  have hc : n + 7 = 32 * 2 ^ j ∨ n + 6 = 32 * 2 ^ j ∨ n + 5 = 32 * 2 ^ j ∨ n + 4 = 32 * 2 ^ j ∨
      n + 3 = 32 * 2 ^ j ∨ n + 2 = 32 * 2 ^ j ∨ n + 1 = 32 * 2 ^ j ∨ n = 32 * 2 ^ j ∨
      n = 32 * 2 ^ j + 1 ∨ n = 32 * 2 ^ j + 2 ∨ n = 32 * 2 ^ j + 3 ∨ n = 32 * 2 ^ j + 4 ∨
      n = 32 * 2 ^ j + 5 ∨ n = 32 * 2 ^ j + 6 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact cast (by omega) (odd _ (lo 3 (by omega) (by omega)) (cast (by omega) tm6))
  · exact cast (by omega) tm6
  · exact cast (by omega) (odd _ (lo 2 (by omega) (by omega)) (cast (by omega) tm4))
  · exact cast (by omega) tm4
  · exact cast (by omega) (odd _ (lo 1 (by omega) (by omega)) (cast (by omega) tm2))
  · exact cast (by omega) tm2
  · exact cast (by omega) tm1
  · exact cast (by omega) t0
  · exact cast (by omega) (odd _ (hi 1 (by omega) (by omega)) (cast (by omega) tp2))
  · exact cast (by omega) tp2
  · exact cast (by omega) (odd _ (hi 2 (by omega) (by omega)) (cast (by omega) tp4))
  · exact cast (by omega) tp4
  · exact cast (by omega) (odd _ (hi 3 (by omega) (by omega)) (cast (by omega) tp6))
  · exact cast (by omega) tp6

/-- **Conjecture 3** (Schoenfield): `a(n)` has exactly `⌈n/2⌉` ones iff
`2^m - 7 ≤ n ≤ 2^m + 6` for some `m ≥ 3`. -/
theorem schoenfield_ones (n : ℕ) (hn : 1 ≤ n) :
    ones (a n) = (n + 1) / 2 ↔ ∃ m, 3 ≤ m ∧ (2 : ℤ) ^ m - 7 ≤ n ∧ (n : ℤ) ≤ 2 ^ m + 6 := by
  have cast : ∀ m : ℕ, ((2 : ℤ) ^ m - 7 ≤ n ∧ (n : ℤ) ≤ 2 ^ m + 6) ↔
      (2 ^ m ≤ n + 7 ∧ n ≤ 2 ^ m + 6) := by
    intro m
    have : ((2 ^ m : ℕ) : ℤ) = (2 : ℤ) ^ m := by push_cast; ring
    rw [← this]; omega
  simp only [cast]
  constructor
  · intro h; by_contra hw
    have := many_ones hn hw (covers_a n); omega
  · rintro ⟨m, h1, h2, h3⟩
    obtain ⟨N, hN⟩ := tight_window hn h1 h2 h3
    exact (ones_a_of_tight hN).1

/-- An Eulerian walk on `n`-bit nodes from `0` to `0` that admits no improving exchange of blocks
passes, at its very end, through `1…1, 1…10, …, 10…0, 0`. -/
theorem tail_walk {n L : ℕ} (hn : 1 ≤ n) (nd β : ℕ → ℕ) (h0 : nd 0 = 0) (hlt : ∀ t ≤ L, nd t < 2 ^ n)
    (hstep : ∀ t < L, nd (t + 1) = (2 * nd t + β t) % 2 ^ n) (hβ : ∀ t < L, β t < 2)
    (inj : ∀ t < L, ∀ t' < L, nd t = nd t' → β t = β t' → t = t')
    (hL : 0 < L) (surj : ∀ q < 2 ^ n, 0 < q → ∃ t < L, nd t = q ∧ β t = 0)
    (no00 : ∀ t < L, nd t = 0 → β t = 1)
    (ex : ∀ t1 t2 t3 t4, t1 < t2 → t2 ≤ t3 → t3 < t4 → t4 ≤ L → nd t1 = nd t3 → nd t2 = nd t4 →
      β t1 = 1 → β t3 = 0 → False) :
    ∀ i ≤ n, i ≤ L ∧ nd (L - i) = 2 ^ n - 2 ^ (n - i) := by
  have hM : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have hH := Nat.two_pow_pos (n - 1)
  have pred : ∀ t < L, 2 * nd t + β t = nd (t + 1) ∨ 2 * nd t + β t = nd (t + 1) + 2 ^ n := by
    intro t ht
    have h1 := hlt t ht.le; have h2 := hβ t ht
    rw [hstep t ht]
    rcases Nat.lt_or_ge (2 * nd t + β t) (2 ^ n) with h | h
    · left; rw [Nat.mod_eq_of_lt h]
    · right; rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
  have st : ∀ t < L, ∀ a, a + 1 ≤ n → nd (t + 1) % 2 ^ (a + 1) = 2 * (nd t % 2 ^ a) + β t := by
    intro t ht a ha
    have hd : 2 ^ (a + 1) ∣ 2 ^ n := pow_dvd_pow 2 ha
    rw [hstep t ht, Nat.mod_mod_of_dvd _ hd]
    have h2 := hβ t ht
    have h3 := Nat.mod_lt (nd t) (Nat.two_pow_pos a)
    have h4 := Nat.div_add_mod (nd t) (2 ^ a)
    have : 2 * nd t + β t = (2 * (nd t % 2 ^ a) + β t) + 2 ^ (a + 1) * (nd t / 2 ^ a) := by
      rw [pow_succ]; nlinarith
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    rw [pow_succ]; omega
  have hend : nd L = 0 := by
    obtain ⟨t, ht, h1, h2⟩ := surj (2 ^ (n - 1)) (by omega) (by omega)
    have h3 : nd (t + 1) = 0 := by
      rw [hstep t ht, h1, h2, add_zero, ← hM, Nat.mod_self]
    by_cases h : t + 1 < L
    · have := inj (t + 1) h 0 hL (by rw [h3, h0]) (by rw [no00 _ h h3, no00 _ hL h0])
      omega
    · have : t + 1 = L := by omega
      rw [← this]; exact h3
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases i with _ | i
    · simp [hend]
    obtain ⟨hiL, hF⟩ := ih i (by omega) (by omega)
    obtain ⟨m, hm⟩ : ∃ m, n = i + m + 1 := ⟨n - i - 1, by omega⟩
    have eg : 2 ^ (n - i) = 2 * 2 ^ m := by rw [← pow_succ']; congr 1; omega
    have eg' : 2 ^ (n - (i + 1)) = 2 ^ m := by congr 1; omega
    have hg := Nat.two_pow_pos m
    have eM : 2 ^ (n - 1) = 2 ^ i * 2 ^ m := by rw [← pow_add]; congr 1; omega
    have hi1 := Nat.two_pow_pos i
    have hgH : 2 ^ m ≤ 2 ^ (n - 1) := by rw [eM]; exact Nat.le_mul_of_pos_left _ hi1
    rw [eg] at hF
    rw [eg']
    have hiL' : i < L := by
      by_contra h
      have : i = L := by omega
      subst this
      rw [Nat.sub_self, h0] at hF
      have : 2 ^ (n - 1) = 2 ^ m := by omega
      rw [eM] at this
      have : 2 ^ i = 1 := by
        apply Nat.eq_of_mul_eq_mul_right hg; omega
      have := Nat.lt_two_pow_self (n := i); omega
    refine ⟨by omega, ?_⟩
    have hF1 : L - i = (L - (i + 1)) + 1 := by omega
    set F := L - i with hFd
    set E := L - (i + 1) with hEd
    have hEL : E < L := by omega
    have hp := pred E hEL
    rw [← hF1, hF] at hp
    have hbE := hβ E hEL
    have hE0 : β E = 0 := by omega
    rcases hp with hc | hu
    swap
    · omega
    exfalso
    have hcE : nd E = 2 ^ (n - 1) - 2 ^ m := by omega
    rcases i with _ | i'
    · -- `c = 0` with exit `0` is impossible
      have : nd E = 0 := by rw [hcE, eM]; simp
      have := no00 E hEL this; omega
    set i := i' + 1 with hid
    have hi2 : 2 ^ i = 2 * 2 ^ i' := by rw [hid, pow_succ]; ring
    have par : ∀ v j, v % 2 ^ (i + j + 1) = (2 ^ i - 1) * 2 ^ j → ¬ 2 ^ (j + 1) ∣ v := by
      intro v j hv hd
      have h1 : 2 ^ (j + 1) ∣ v % 2 ^ (i + j + 1) :=
        (Nat.dvd_mod_iff (pow_dvd_pow 2 (by omega))).2 hd
      rw [hv, pow_succ'] at h1
      have h2 := Nat.dvd_of_mul_dvd_mul_right (Nat.two_pow_pos j) h1
      have := Nat.two_pow_pos i'
      omega
    obtain ⟨T, hTL, hTu, hT0⟩ := surj (2 ^ n - 2 ^ m) (by omega) (by omega)
    have hT1 : nd (T + 1) = 2 ^ n - 2 * 2 ^ m := by
      rcases pred T hTL with h | h
      · have := hlt (T + 1) (by omega); omega
      · omega
    have late : ∀ s < L, F ≤ s → 2 ^ (m + 1) ∣ nd s := by
      intro s hs hFs
      obtain ⟨x, hx, rfl⟩ : ∃ x, x ≤ i ∧ s = L - x := ⟨L - s, by omega, by omega⟩
      rw [(ih x (by omega) (by omega)).2]
      exact Nat.dvd_sub (pow_dvd_pow 2 (by omega)) (pow_dvd_pow 2 (by omega))
    have hTF : T + 1 < F := by
      by_contra h
      rcases Nat.lt_or_ge T F with h' | h'
      · have : T = E := by omega
        rw [this, hcE] at hTu; omega
      · obtain ⟨x, hx⟩ := late T hTL h'
        have e1 : 2 ^ n = 2 ^ (m + 1) * 2 ^ i := by rw [← pow_add]; congr 1; omega
        have : 2 ^ m = 2 ^ (m + 1) * 2 ^ i - 2 ^ (m + 1) * x := by omega
        rw [← Nat.mul_sub, pow_succ, mul_assoc] at this
        have h3 : 1 = 2 * (2 ^ i - x) := by
          apply Nat.eq_of_mul_eq_mul_left hg; omega
        omega
    have hex : ∃ t, nd t = 2 ^ n - 2 ^ m := ⟨T, hTu⟩
    classical
    set T1 := Nat.find hex with hT1d
    have hT1u : nd T1 = 2 ^ n - 2 ^ m := Nat.find_spec hex
    have hT1T : T1 ≤ T := Nat.find_min' hex hTu
    have hT1m : ∀ t < T1, nd t ≠ 2 ^ n - 2 ^ m := fun t ht => Nat.find_min hex ht
    have early : ∀ t < T1, ∀ j ≤ m, nd t % 2 ^ (i + j + 1) = (2 ^ i - 1) * 2 ^ j →
        ∃ s < T1, nd s = nd t ∧ β s = 0 := by
      intro t ht j hj hr
      have hnd := par _ _ hr
      have hr0 : 0 < nd t := by
        rcases Nat.eq_zero_or_pos (nd t) with h | h
        · rw [h] at hnd; exact absurd (dvd_zero _) hnd
        · exact h
      obtain ⟨s, hs, hsq, hs0⟩ := surj (nd t) (hlt t (by omega)) (by omega)
      refine ⟨s, ?_, hsq, hs0⟩
      by_contra hsT
      have hsT1 : s ≠ T1 := by rintro rfl; exact hT1m t ht (by rw [← hsq, hT1u])
      have hsT' : s ≠ T := by rintro rfl; exact hT1m t ht (by rw [← hsq, hTu])
      have hb1 : β t = 1 := by
        have h2 := hβ t (by omega)
        by_contra h
        have := inj t (by omega) s hs hsq.symm (by omega); omega
      rcases Nat.lt_or_ge s T with h | h
      · exact ex t T1 s T ht (by omega) h (by omega) hsq.symm (by rw [hT1u, hTu]) hb1 hs0
      · have hsF : s < F := by
          by_contra h'
          have := late s hs (by omega)
          rw [hsq] at this
          exact hnd ((pow_dvd_pow 2 (by omega)).trans this)
        exact ex t (T + 1) s F (by omega) (by omega) hsF (by omega) hsq.symm (by rw [hT1, hF]) hb1 hs0
    have back : ∀ j ≤ m, ∃ t ≤ T1, nd t % 2 ^ (i + 1 + (m - j)) = (2 ^ (i + 1) - 1) * 2 ^ (m - j) := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨T1, le_rfl, ?_⟩
        rw [hT1u, Nat.sub_zero, show i + 1 + m = n by omega, Nat.mod_eq_of_lt (by omega)]
        have : 2 ^ n = 2 ^ (i + 1) * 2 ^ m := by rw [← pow_add]; congr 1; omega
        rw [this, Nat.sub_mul, one_mul]
      | succ j ihj =>
        intro hj
        obtain ⟨t, ht, hr⟩ := ihj (by omega)
        have hx : m - j = (m - (j + 1)) + 1 := by omega
        rw [hx] at hr
        have hpos : 0 < (2 ^ (i + 1) - 1) * 2 ^ (m - (j + 1) + 1) := by
          apply Nat.mul_pos _ (by positivity)
          have := Nat.lt_two_pow_self (n := i + 1); omega
        rcases t with _ | t
        · rw [h0] at hr; simp at hr; omega
        · refine ⟨t, by omega, ?_⟩
          have h2 := st t (by omega) (i + 1 + (m - (j + 1))) (by omega)
          rw [add_assoc] at h2
          rw [hr, pow_succ 2 (m - (j + 1)), ← mul_assoc] at h2
          have := hβ t (by omega)
          generalize (2 ^ (i + 1) - 1) * 2 ^ (m - (j + 1)) = q at *
          omega
    obtain ⟨ta, hta, hra⟩ := back m le_rfl
    rw [Nat.sub_self, pow_zero, mul_one, add_zero] at hra
    have hex2 : ∃ t, nd t % 2 ^ (i + 1) = 2 ^ (i + 1) - 1 := ⟨ta, hra⟩
    set t0 := Nat.find hex2 with ht0
    have ht0s : nd t0 % 2 ^ (i + 1) = 2 ^ (i + 1) - 1 := Nat.find_spec hex2
    have ht0l : t0 ≤ ta := Nat.find_min' hex2 hra
    have start : ∃ t < T1, nd t % 2 ^ (i + 0 + 1) = (2 ^ i - 1) * 2 ^ 0 := by
      have e2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
      rcases hz : t0 with _ | t
      · rw [hz, h0] at ht0s; simp at ht0s; omega
      · refine ⟨t, by omega, ?_⟩
        have h1 : nd t % 2 ^ (i + 1) ≠ 2 ^ (i + 1) - 1 := Nat.find_min hex2 (by omega)
        have h2 := st t (by omega) i (by omega)
        rw [← hz, ht0s] at h2
        have h3 := hβ t (by omega)
        have h4 : nd t % 2 ^ i = 2 ^ i - 1 := by omega
        have h5 : nd t % 2 ^ (i + 1) = nd t % 2 ^ i + 2 ^ i * (nd t / 2 ^ i % 2) := by
          rw [pow_succ, Nat.mod_mul]
        rw [add_zero, pow_zero, mul_one]
        rcases Nat.mod_two_eq_zero_or_one (nd t / 2 ^ i) with h6 | h6
        · rw [h5, h6, h4]; simp
        · rw [h6, h4] at h5; omega
    have chain : ∀ j ≤ m, ∃ t < T1, nd t % 2 ^ (i + j + 1) = (2 ^ i - 1) * 2 ^ j := by
      intro j
      induction j with
      | zero => intro _; exact start
      | succ j ihj =>
        intro hj
        obtain ⟨t, ht, hr⟩ := ihj (by omega)
        obtain ⟨s, hs, hsq, hs0⟩ := early t ht j (by omega) hr
        have h2 := st s (by omega) (i + j + 1) (by omega)
        rw [hsq, hr, hs0] at h2
        have h3 : nd (s + 1) % 2 ^ (i + (j + 1) + 1) = (2 ^ i - 1) * 2 ^ (j + 1) := by
          rw [show i + (j + 1) + 1 = i + j + 1 + 1 by omega, h2, pow_succ]; ring
        refine ⟨s + 1, ?_, h3⟩
        apply lt_of_le_of_ne hs
        intro he
        rw [he, hT1u] at h3
        rcases Nat.lt_or_ge (j + 1) m with h | h
        · exact par _ _ h3 (Nat.dvd_sub (pow_dvd_pow 2 (by omega)) (pow_dvd_pow 2 (by omega)))
        · have hjm : j + 1 = m := by omega
          rw [hjm, show i + m + 1 = n by omega, Nat.mod_eq_of_lt (by omega), Nat.sub_mul, one_mul,
            ← eM] at h3
          omega
    obtain ⟨t, ht, hr⟩ := chain m le_rfl
    obtain ⟨s, hs, hsq, hs0⟩ := early t ht m le_rfl hr
    rw [show i + m + 1 = n by omega, Nat.mod_eq_of_lt (hlt t (by omega)), Nat.sub_mul, one_mul,
      ← eM] at hr
    have := inj s (by omega) E hEL (by rw [hsq, hr, hcE]) (by rw [hs0, hE0])
    omega

lemma has_window {N m : ℕ} (hm : m ≠ 0) : Has N m ↔ ∃ i, N / 2 ^ i % 2 ^ Nat.size m = m := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h : N = 0
    · subst h
      constructor
      · intro h; exact absurd h (not_infix_zero hm)
      · rintro ⟨i, hi⟩; simp at hi; omega
    have hsm : m < 2 ^ Nat.size m := Nat.lt_size_self m
    have hsm' : 2 ^ (Nat.size m - 1) ≤ m := Nat.lt_size.1 (by have := Nat.size_pos.2 (Nat.pos_of_ne_zero hm); omega)
    have hsp := Nat.size_pos.2 (Nat.pos_of_ne_zero hm)
    obtain ⟨s, r, hr, rfl⟩ := form N h
    have ih' := ih r (by have := Nat.two_pow_pos s; omega)
    have split : ∀ i ≤ s, (2 ^ s + r) / 2 ^ i = 2 ^ (s - i) + r / 2 ^ i := by
      intro i hi
      have e : 2 ^ s = 2 ^ i * 2 ^ (s - i) := by rw [← pow_add]; congr 1; omega
      rw [e, Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.add_comm]
    have small : ∀ i ≤ s, r / 2 ^ i < 2 ^ (s - i) := by
      intro i hi
      apply Nat.div_lt_of_lt_mul; rw [← pow_add]; rwa [show i + (s - i) = s by omega]
    unfold Has at ih' ⊢
    rw [infix_iff hm h, bord_form hr, ih']
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨i, by rw [hi, Nat.mod_eq_of_lt hsm]⟩
      · refine ⟨i, ?_⟩
        have hle : m ≤ r / 2 ^ i := by rw [← hi]; exact Nat.mod_le _ _
        have his : i ≤ s := by
          by_contra hc
          have : r / 2 ^ i = 0 := Nat.div_eq_of_lt
            (hr.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
          omega
        have h1 := small i his
        have h2 : Nat.size m - 1 < s - i :=
          (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (by omega)
        have h3 : 2 ^ (s - i) = 2 ^ Nat.size m * 2 ^ (s - i - Nat.size m) := by
          rw [← pow_add]; congr 1; omega
        rw [split i his, h3, Nat.mul_add_mod, hi]
    · rintro ⟨i, hi⟩
      rcases Nat.lt_or_ge ((2 ^ s + r) / 2 ^ i) (2 ^ Nat.size m) with h1 | h1
      · left; exact ⟨i, by rwa [Nat.mod_eq_of_lt h1] at hi⟩
      · right; refine ⟨i, ?_⟩
        have his : i ≤ s := by
          by_contra hc
          have : (2 ^ s + r) / 2 ^ i = 0 := by
            apply Nat.div_eq_of_lt
            have : 2 ^ (s + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
            rw [pow_succ] at this; omega
          have := Nat.two_pow_pos (Nat.size m); omega
        have h2 := small i his
        rw [split i his] at h1 hi
        have h4 : Nat.size m < s - i + 1 :=
          (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (by rw [pow_succ]; omega)
        have h3 : 2 ^ (s - i) = 2 ^ Nat.size m * 2 ^ (s - i - Nat.size m) := by
          rw [← pow_add]; congr 1; omega
        rwa [h3, Nat.mul_add_mod] at hi

/-- The tail at a 1-bit in position `p`. -/
lemma mod_mem_tails {N p : ℕ} (h : 2 ^ p ≤ N % 2 ^ (p + 1)) : N % 2 ^ (p + 1) ∈ tails N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have hN : N ≠ 0 := by
      rintro rfl; have := Nat.two_pow_pos p; simp at h
    rw [tails_pos hN, Finset.mem_insert]
    rcases Nat.lt_or_ge N (2 ^ (p + 1)) with h1 | h1
    · left; exact Nat.mod_eq_of_lt h1
    · right
      obtain ⟨s, r, hr, rfl⟩ := form N hN
      have h4 : p + 1 < s + 1 :=
        (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (by rw [pow_succ 2 s]; omega)
      have h3 : 2 ^ s = 2 ^ (p + 1) * 2 ^ (s - (p + 1)) := by rw [← pow_add]; congr 1; omega
      have h5 : (2 ^ s + r) % 2 ^ (p + 1) = r % 2 ^ (p + 1) := by rw [h3, Nat.mul_add_mod]
      rw [h5] at h ⊢
      rw [bord_form hr]
      exact ih r (by have := Nat.two_pow_pos s; omega) h

/-- Value of a bit list read from the most significant end, starting from `a`. -/
def V (a : ℕ) (l : List ℕ) : ℕ := l.foldl (fun a b => 2 * a + b) a

lemma V_append (a : ℕ) (l l' : List ℕ) : V a (l ++ l') = V (V a l) l' := by simp [V]
lemma V_cons (a b : ℕ) (l : List ℕ) : V a (b :: l) = V (2 * a + b) l := rfl

lemma V_eq (l : List ℕ) : ∀ a, V a l = a * 2 ^ l.length + V 0 l := by
  induction l with
  | nil => intro a; simp [V]
  | cons b l ih =>
    intro a; rw [V_cons, V_cons, ih, ih (2 * 0 + b), List.length_cons, pow_succ]; ring

lemma V_lt {l : List ℕ} (h : ∀ b ∈ l, b < 2) : V 0 l < 2 ^ l.length := by
  induction l with
  | nil => simp [V]
  | cons b l ih =>
    rw [V_cons, V_eq, List.length_cons, pow_succ]
    have h1 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h2 := h b List.mem_cons_self
    have : (2 * 0 + b) * 2 ^ l.length ≤ 1 * 2 ^ l.length := Nat.mul_le_mul_right _ (by omega)
    omega

lemma V_div {a l' : List ℕ} (h : ∀ b ∈ l', b < 2) : V 0 (a ++ l') / 2 ^ l'.length = V 0 a := by
  rw [V_append, V_eq, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (V_lt h), zero_add]

lemma V_digits (N : ℕ) : V 0 (Nat.digits 2 N).reverse = N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h : N = 0
    · subst h; simp [V]
    · rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h), List.reverse_cons, V_append,
        ih _ (by omega), V_cons]
      simp only [V, List.foldl_nil]; omega

/-- `c` is read off (mod `2^(n+1)`) while running through `l` from state `a`. -/
def Win (n a : ℕ) (l : List ℕ) (c : ℕ) : Prop :=
  ∃ l1 b l2, l = l1 ++ b :: l2 ∧ V a (l1 ++ [b]) % 2 ^ (n + 1) = c

lemma win_append {n a c : ℕ} {l l' : List ℕ} :
    Win n a (l ++ l') c ↔ Win n a l c ∨ Win n (V a l) l' c := by
  constructor
  · rintro ⟨l1, b, l2, h, hc⟩
    rcases List.append_eq_append_iff.1 h with ⟨u, h1, h2⟩ | ⟨u, h1, h2⟩
    · right; exact ⟨u, b, l2, h2, by rw [← V_append, ← List.append_assoc, ← h1]; exact hc⟩
    · rcases u with _ | ⟨b', u⟩
      · right; refine ⟨[], b, l2, by simpa using h2.symm, ?_⟩
        rw [← V_append]; simp only [List.append_nil] at h1; rw [h1]; simpa using hc
      · left
        rw [List.cons_append] at h2
        obtain ⟨rfl, -⟩ := List.cons.inj h2
        exact ⟨l1, b, u, h1, hc⟩
  · rintro (⟨l1, b, l2, rfl, hc⟩ | ⟨l1, b, l2, rfl, hc⟩)
    · exact ⟨l1, b, l2 ++ l', by simp, hc⟩
    · exact ⟨l ++ l1, b, l2, by simp, by rw [List.append_assoc, V_append]; exact hc⟩

lemma win_congr {n a a' c : ℕ} {l : List ℕ} (h : a % 2 ^ n = a' % 2 ^ n) :
    Win n a l c ↔ Win n a' l c := by
  have key : ∀ (l1 : List ℕ) b, V a (l1 ++ [b]) % 2 ^ (n + 1) = V a' (l1 ++ [b]) % 2 ^ (n + 1) := by
    intro l1 b
    rw [V_eq, V_eq _ a']
    apply Nat.ModEq.add_right
    rw [List.length_append, List.length_singleton, pow_succ, pow_succ]
    have h1 : a * 2 ≡ a' * 2 [MOD 2 ^ n * 2] := Nat.ModEq.mul_right' 2 h
    have := h1.mul_right (2 ^ l1.length)
    convert this using 1 <;> ring
  constructor <;> rintro ⟨l1, b, l2, hl, hc⟩
  · exact ⟨l1, b, l2, hl, by rw [← key]; exact hc⟩
  · exact ⟨l1, b, l2, hl, by rw [key]; exact hc⟩

lemma win_iff {n c : ℕ} {l : List ℕ} (hl : ∀ b ∈ l, b < 2) (hc : c ≠ 0) :
    Win n 0 l c ↔ ∃ i, V 0 l / 2 ^ i % 2 ^ (n + 1) = c := by
  constructor
  · rintro ⟨l1, b, l2, rfl, h⟩
    refine ⟨l2.length, ?_⟩
    rw [show l1 ++ b :: l2 = (l1 ++ [b]) ++ l2 by simp, V_div]
    · exact h
    · intro x hx; exact hl x (by simp [hx])
  · rintro ⟨i, h⟩
    have hi : i < l.length := by
      by_contra hc'
      have : V 0 l / 2 ^ i = 0 := Nat.div_eq_of_lt
        ((V_lt hl).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [this] at h; simp at h; omega
    have h1 := List.take_append_drop (l.length - i) l
    have h2 : (l.drop (l.length - i)).length = i := by rw [List.length_drop]; omega
    have h3 : V 0 l / 2 ^ i = V 0 (l.take (l.length - i)) := by
      have h5 := V_div (a := l.take (l.length - i)) (l' := l.drop (l.length - i))
        fun x hx => hl x (List.mem_of_mem_drop hx)
      rwa [h1, h2] at h5
    rcases List.eq_nil_or_concat (l.take (l.length - i)) with h4 | ⟨l1, b, h4⟩
    · have := congrArg List.length h4; rw [List.length_take] at this; simp at this; omega
    · refine ⟨l1, b, l.drop (l.length - i), ?_, ?_⟩
      · rw [List.concat_eq_append] at h4
        conv_lhs => rw [← h1, h4]
        simp
      · rw [List.concat_eq_append] at h4; rw [← h4, ← h3]; exact h

lemma size_code {n c : ℕ} (h1 : 2 ^ n ≤ c) (h2 : c < 2 ^ (n + 1)) : Nat.size c = n + 1 :=
  le_antisymm (Nat.size_le.2 h2) (Nat.lt_size.2 h1)

lemma covers_full {n N : ℕ} : Covers (2 * 2 ^ n - 1) N ↔
    ∀ c, 2 ^ n ≤ c → c < 2 ^ (n + 1) → ∃ i, N / 2 ^ i % 2 ^ (n + 1) = c := by
  have hp := Nat.two_pow_pos n
  have e : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  rw [covers_iff]
  constructor
  · intro h c h1 h2
    have := (has_window (by omega)).1 (h c (mem_code.2 (by omega)))
    rwa [size_code h1 h2] at this
  · intro h c hc
    have := mem_code.1 hc
    rw [has_window (by omega), size_code (n := n) (by omega) (by omega)]
    exact h c (by omega) (by omega)

lemma covers_full' {n N : ℕ} (hn : 1 ≤ n) : Covers (2 * 2 ^ n - 2) N ↔
    ∀ c, 2 ^ n ≤ c → c + 1 < 2 ^ (n + 1) → ∃ i, N / 2 ^ i % 2 ^ (n + 1) = c := by
  have hp : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have e : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  rw [covers_iff]
  constructor
  · intro h c h1 h2
    have := (has_window (by omega)).1 (h c (mem_code.2 (by omega)))
    rwa [size_code h1 (by omega)] at this
  · intro h c hc
    have := mem_code.1 hc
    rw [has_window (by omega), size_code (n := n) (by omega) (by omega)]
    exact h c (by omega) (by omega)

lemma sum_double (f : ℕ → ℕ) (a b : ℕ) (h : a ≤ b) :
    ∑ i ∈ Finset.Ico (2 * a) (2 * b), f i = ∑ i ∈ Finset.Ico a b, (f (2 * i) + f (2 * i + 1)) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [show 2 * (b + 1) = 2 * b + 1 + 1 by ring, Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_Ico_succ_top hb]; ring

lemma sum_gap_full (n : ℕ) : ∑ c ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), gap c + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => simp [gap, bord]
  | succ n ih =>
    have hp := Nat.two_pow_pos n
    have e : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have e' : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
    rw [e', show (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n from e, show 2 * (2 * 2 ^ n) = 2 * 2 ^ (n + 1) by ring,
      sum_double _ _ _ (by omega)]
    have h1 : ∀ y, 2 ^ n ≤ y → y < 2 ^ (n + 1) →
        gap (2 * y) + gap (2 * y + 1) = 2 * gap y + if y = 2 ^ n then 1 else 0 := by
      intro y h1 h2
      obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h1
      have hz : z < 2 ^ n := by omega
      have b1 : 2 * (2 ^ n + z) = 2 ^ (n + 1) + 2 * z := by omega
      have b2 : 2 * (2 ^ n + z) + 1 = 2 ^ (n + 1) + (2 * z + 1) := by omega
      have s1 : Nat.size (2 * z + 1) = Nat.size z + 1 := by
        rcases Nat.eq_zero_or_pos z with rfl | h0
        · simp
        · obtain ⟨p, q, hq, rfl⟩ := form z h0.ne'
          have e : 2 * (2 ^ p + q) + 1 = 2 ^ (p + 1) + (2 * q + 1) := by ring
          rw [e, size_form (by rw [pow_succ]; omega), size_form hq]
      have g2 : gap (2 * (2 ^ n + z) + 1) = gap (2 ^ n + z) := by
        unfold gap
        rw [b2, bord_form (by omega), size_form (by omega), bord_form hz, size_form hz, s1]; omega
      rw [g2]
      by_cases h0 : z = 0
      · subst h0
        have g1 : gap (2 * (2 ^ n + 0)) = gap (2 ^ n + 0) + 1 := by
          unfold gap
          rw [b1, bord_form (by omega), size_form (by omega), bord_form hz, size_form hz]; simp
        rw [g1]; simp; ring
      · rw [gap_double (by rw [bord_form hz]; exact h0), ite_eq_right (by omega)]; ring
    rw [Finset.sum_congr rfl fun y hy => h1 y (Finset.mem_Ico.1 hy).1 (Finset.mem_Ico.1 hy).2,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' , ite_eq_left (Finset.mem_Ico.2 (by omega))]
    omega

lemma V_congr {n : ℕ} (l : List ℕ) {a b : ℕ} (h : a % 2 ^ n = b % 2 ^ n) :
    V a l % 2 ^ n = V b l % 2 ^ n := by
  rw [V_eq, V_eq _ b]
  exact Nat.ModEq.add_right _ (Nat.ModEq.mul_right _ h)

lemma V_take_succ {l : List ℕ} {t : ℕ} (ht : t < l.length) :
    V 0 (l.take (t + 1)) = 2 * V 0 (l.take t) + l.getD t 0 := by
  rw [List.take_succ_eq_append_getElem ht, V_append, List.getD_eq_getElem _ _ ht]; rfl

lemma win_mod {n x b : ℕ} (hb : b < 2) : (2 * x + b) % 2 ^ (n + 1) = 2 * (x % 2 ^ n) + b := by
  have h3 := Nat.mod_lt x (Nat.two_pow_pos n)
  have h4 := Nat.div_add_mod x (2 ^ n)
  have : 2 * x + b = (2 * (x % 2 ^ n) + b) + 2 ^ (n + 1) * (x / 2 ^ n) := by
    rw [pow_succ]; nlinarith
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  rw [pow_succ]; omega

/-- Swapping two blocks that start in the same state and end in the same state keeps all windows. -/
lemma swap_win {n c : ℕ} {A X Y Z W : List ℕ}
    (h1 : V 0 A % 2 ^ n = V 0 (A ++ X ++ Y) % 2 ^ n)
    (h2 : V 0 (A ++ X) % 2 ^ n = V 0 (A ++ X ++ Y ++ Z) % 2 ^ n)
    (h : Win n 0 (A ++ X ++ Y ++ Z ++ W) c) : Win n 0 (A ++ Z ++ Y ++ X ++ W) c := by
  have k1 : V 0 (A ++ Z) % 2 ^ n = V 0 (A ++ X) % 2 ^ n := by
    rw [h2, V_append, V_append _ (A ++ X ++ Y)]; exact V_congr _ h1
  have k2 : V 0 (A ++ Z ++ Y) % 2 ^ n = V 0 A % 2 ^ n := by
    rw [h1, V_append, V_append _ (A ++ X)]; exact V_congr _ k1
  have k3 : V 0 (A ++ Z ++ Y ++ X) % 2 ^ n = V 0 (A ++ X ++ Y ++ Z) % 2 ^ n := by
    rw [← h2, V_append, V_append _ A]; exact V_congr _ k2
  rw [win_append, win_append, win_append, win_append] at h ⊢
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  · exact Or.inl (Or.inr ((win_congr k2).2 h))
  · exact Or.inl (Or.inl (Or.inr ((win_congr k1).2 h)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ((win_congr h1).2 h))))
  · exact Or.inr ((win_congr k3).2 h)

lemma V_lt_V {a : ℕ} {x z : List ℕ} (hz : ∀ b ∈ z, b < 2) (hl : z.length = x.length) :
    V a (0 :: z) < V a (1 :: x) := by
  rw [V_cons, V_cons, V_eq, V_eq x, hl, add_zero, add_mul]
  have := V_lt hz; rw [hl] at this; omega

/-- The shape of a least covering word, `e = 0` for `2^(n+1) - 1` and `e = 1` for `2^(n+1) - 2`. -/
lemma shape {n e : ℕ} (hn : 1 ≤ n) (he : e ≤ 1) {l : List ℕ} (hl : ∀ b ∈ l, b < 2)
    (hlen : l.length + e + 1 = 2 * 2 ^ n)
    (cov : ∀ c, 2 ^ n ≤ c → c + e < 2 * 2 ^ n → Win n 0 l c)
    (uniq : ∀ t < l.length, ∀ t' < l.length, 2 ^ n ≤ V 0 (l.take (t + 1)) % 2 ^ (n + 1) →
      V 0 (l.take (t + 1)) % 2 ^ (n + 1) = V 0 (l.take (t' + 1)) % 2 ^ (n + 1) → t = t')
    (allow : ∀ t < l.length, 2 ^ n ≤ V 0 (l.take (t + 1)) % 2 ^ (n + 1) →
      V 0 (l.take (t + 1)) % 2 ^ (n + 1) + e < 2 * 2 ^ n)
    (least : ∀ l' : List ℕ, (∀ b ∈ l', b < 2) →
      (∀ c, 2 ^ n ≤ c → c + e < 2 * 2 ^ n → Win n 0 l' c) → V 0 l ≤ V 0 l') :
    ∃ l1 l2, l = l1 ++ l2 ∧ l2.length = n ∧ V 0 l2 = 0 ∧ V 0 l1 % 2 ^ n = 2 ^ n - 1 ∧
      (e = 0 → ∃ l0, l1 = l0 ++ [1] ∧ V 0 l0 % 2 ^ n = 2 ^ n - 1) := by
  have hM : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have hH := Nat.two_pow_pos (n - 1)
  have hM1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  set L := l.length with hLd
  set nd : ℕ → ℕ := fun t => V 0 (l.take t) % 2 ^ n with hnd
  set β : ℕ → ℕ := fun t => l.getD t 0 with hβd
  have ndv : ∀ t, nd t = V 0 (l.take t) % 2 ^ n := fun t => rfl
  have hβ : ∀ t < L, β t < 2 := by
    intro t ht; simp only [hβd]; rw [List.getD_eq_getElem _ _ ht]; exact hl _ (List.getElem_mem ht)
  have hlt : ∀ t, nd t < 2 ^ n := fun t => Nat.mod_lt _ (Nat.two_pow_pos n)
  have h0 : nd 0 = 0 := by simp [hnd, V]
  have w : ∀ t < L, V 0 (l.take (t + 1)) % 2 ^ (n + 1) = 2 * nd t + β t := by
    intro t ht; rw [V_take_succ ht]; exact win_mod (hβ t ht)
  have hstep : ∀ t < L, nd (t + 1) = (2 * nd t + β t) % 2 ^ n := by
    intro t ht; rw [← w t ht, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
  have uniq' : ∀ t < L, ∀ t' < L, 2 ^ n ≤ 2 * nd t + β t → 2 * nd t + β t = 2 * nd t' + β t' →
      t = t' := by
    intro t ht t' ht' h1 h2
    exact uniq t ht t' ht' (by rw [w t ht]; exact h1) (by rw [w t ht, w t' ht']; exact h2)
  have allow' : ∀ t < L, 2 ^ n ≤ 2 * nd t + β t → 2 * nd t + β t + e < 2 * 2 ^ n := by
    intro t ht h1; have := allow t ht; rw [w t ht] at this; exact this h1
  have hit : ∀ c, 2 ^ n ≤ c → c + e < 2 * 2 ^ n → ∃ t < L, 2 * nd t + β t = c := by
    intro c h1 h2
    obtain ⟨l1, b, l2, h3, h4⟩ := cov c h1 h2
    have hlt' : l1.length < L := by rw [hLd, h3]; simp
    refine ⟨l1.length, hlt', ?_⟩
    rw [← w _ hlt', ← h4]; congr 2
    rw [h3, show l1 ++ b :: l2 = (l1 ++ [b]) ++ l2 by simp]
    exact List.take_left' (by simp)
  have all : ∀ x, ∀ c, c + x = 2 * 2 ^ n → 0 < c → c + e < 2 * 2 ^ n → ∃ t < L, 2 * nd t + β t = c := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro c hx hc0 hc
      rcases Nat.lt_or_ge c (2 ^ n) with h | h
      swap
      · exact hit c h hc
      by_contra hno
      push Not at hno
      have back : ∀ s < L, nd s = c → ∃ s' < L, s = s' + 1 ∧ 2 * nd s' + β s' = c + 2 ^ n := by
        intro s hs hsc
        rcases s with _ | s
        · omega
        · refine ⟨s, by omega, rfl, ?_⟩
          have h1 := hstep s (by omega); have h2 := hlt s; have h3 := hβ s (by omega)
          have h4 := hno s (by omega)
          rw [hsc] at h1
          rcases Nat.lt_or_ge (2 * nd s + β s) (2 ^ n) with h5 | h5
          · rw [Nat.mod_eq_of_lt h5] at h1; omega
          · rw [Nat.mod_eq_sub_mod h5, Nat.mod_eq_of_lt (by omega)] at h1; omega
      obtain ⟨s, hs, hsc⟩ := ih (2 * 2 ^ n - 2 * c) (by omega) (2 * c) (by omega) (by omega) (by omega)
      have := hβ s hs
      obtain ⟨p, hp, rfl, hp2⟩ := back s hs (by omega)
      by_cases hlast : 2 * c + 1 + e < 2 * 2 ^ n
      · obtain ⟨r, hr, hrc⟩ := ih (2 * 2 ^ n - (2 * c + 1)) (by omega) (2 * c + 1) (by omega) (by omega)
          (by omega)
        have := hβ r hr
        obtain ⟨q, hq, rfl, hq2⟩ := back r hr (by omega)
        have := uniq' p hp q hq (by omega) (by omega)
        subst this; omega
      · have := allow' p hp (by omega); omega
  have himg : (Finset.Ico 1 (2 * 2 ^ n - e)) = (Finset.range L).image fun t => 2 * nd t + β t := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      rw [Finset.mem_Ico] at hc
      obtain ⟨t, ht, h⟩ := all (2 * 2 ^ n - c) c (by omega) (by omega) (by omega)
      exact Finset.mem_image.2 ⟨t, Finset.mem_range.2 ht, h⟩
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_range, Nat.card_Ico]; omega
  have hinj : Set.InjOn (fun t => 2 * nd t + β t) (Finset.range L) := by
    apply Finset.card_image_iff.1
    rw [← himg, Finset.card_range, Nat.card_Ico]; omega
  have inj : ∀ t < L, ∀ t' < L, nd t = nd t' → β t = β t' → t = t' := by
    intro t ht t' ht' h1 h2
    exact hinj (by simpa using ht) (by simpa using ht') (by simp only [h1, h2])
  have no00 : ∀ t < L, nd t = 0 → β t = 1 := by
    intro t ht h
    have h1 : 2 * nd t + β t ∈ Finset.Ico 1 (2 * 2 ^ n - e) := by
      rw [himg]; exact Finset.mem_image.2 ⟨t, Finset.mem_range.2 ht, rfl⟩
    rw [Finset.mem_Ico] at h1; have := hβ t ht; omega
  have ex : ∀ t1 t2 t3 t4, t1 < t2 → t2 ≤ t3 → t3 < t4 → t4 ≤ L → nd t1 = nd t3 → nd t2 = nd t4 →
      β t1 = 1 → β t3 = 0 → False := by
    intro t1 t2 t3 t4 h12 h23 h34 h4 e1 e2 b1 b3
    have cut : ∀ i j, i ≤ j → l.take j = l.take i ++ (l.take j).drop i := by
      intro i j hij
      conv_lhs => rw [← List.take_append_drop i (l.take j)]
      rw [List.take_take, min_eq_left hij]
    have hd : ∀ i j, i < j → j ≤ L → (l.take j).drop i = β i :: (l.take j).drop (i + 1) := by
      intro i j hij hj
      have hi : i < (l.take j).length := by rw [List.length_take]; omega
      rw [List.drop_eq_getElem_cons hi]
      congr 1
      rw [List.getElem_take]; simp only [hβd]; rw [List.getD_eq_getElem _ _ (by omega)]
    set A := l.take t1
    set X := (l.take t2).drop t1 with hX
    set Y := (l.take t3).drop t2 with hY
    set Z := (l.take t4).drop t3 with hZ
    set W := l.drop t4
    have c2 : l.take t2 = A ++ X := cut _ _ h12.le
    have c3 : l.take t3 = A ++ X ++ Y := by rw [← c2]; exact cut _ _ h23
    have c4 : l.take t4 = A ++ X ++ Y ++ Z := by rw [← c3]; exact cut _ _ h34.le
    have hall : l = A ++ X ++ Y ++ Z ++ W := by rw [← c4]; exact (List.take_append_drop t4 l).symm
    have q1 : V 0 A % 2 ^ n = V 0 (A ++ X ++ Y) % 2 ^ n := by rw [← c3]; exact e1
    have q2 : V 0 (A ++ X) % 2 ^ n = V 0 (A ++ X ++ Y ++ Z) % 2 ^ n := by rw [← c4, ← c2]; exact e2
    have mem : ∀ b, b ∈ A ++ Z ++ Y ++ X ++ W → b ∈ l := by
      intro b hb; rw [hall]; simp only [List.mem_append] at hb ⊢; tauto
    have hbits : ∀ b ∈ A ++ Z ++ Y ++ X ++ W, b < 2 := fun b hb => hl b (mem b hb)
    have hle := least (A ++ Z ++ Y ++ X ++ W) hbits
      (fun c h1 h2 => swap_win q1 q2 (by rw [← hall]; exact cov c h1 h2))
    have hX1 : X = 1 :: (l.take t2).drop (t1 + 1) := by rw [hX, hd _ _ h12 (by omega), b1]
    have hZ1 : Z = 0 :: (l.take t4).drop (t3 + 1) := by rw [hZ, hd _ _ h34 h4, b3]
    set X1 := (l.take t2).drop (t1 + 1)
    set Z1 := (l.take t4).drop (t3 + 1)
    have hlt2 : V (V 0 A) (0 :: (Z1 ++ Y ++ X ++ W)) < V (V 0 A) (1 :: (X1 ++ Y ++ Z ++ W)) := by
      apply V_lt_V
      · intro b hb; apply hbits; rw [hZ1]
        simp only [List.mem_append, List.mem_cons] at hb ⊢; tauto
      · rw [hX1, hZ1]; simp only [List.length_append, List.length_cons]; omega
    rw [hall] at hle
    have g1 : A ++ X ++ Y ++ Z ++ W = A ++ (1 :: (X1 ++ Y ++ Z ++ W)) := by
      conv_lhs => rw [hX1]
      simp
    have g2 : A ++ Z ++ Y ++ X ++ W = A ++ (0 :: (Z1 ++ Y ++ X ++ W)) := by
      conv_lhs => rw [hZ1]
      simp
    rw [g1, g2, V_append, V_append] at hle
    omega
  have hL0 : 0 < L := by omega
  have tw := tail_walk hn nd β h0 (fun t _ => hlt t) hstep hβ inj hL0
    (by
      intro q hq hq0
      obtain ⟨t, ht, h⟩ := all (2 * 2 ^ n - 2 * q) (2 * q) (by omega) (by omega) (by omega)
      have := hβ t ht
      exact ⟨t, ht, by omega, by omega⟩)
    no00 ex
  obtain ⟨hnL, hu⟩ := tw n le_rfl
  rw [Nat.sub_self, pow_zero] at hu
  have hend : nd L = 0 := by have := (tw 0 (by omega)).2; simpa using this
  refine ⟨l.take (L - n), l.drop (L - n), (List.take_append_drop _ _).symm, ?_, ?_, hu, ?_⟩
  · rw [List.length_drop]; omega
  · have h1 : V 0 l = V 0 (l.take (L - n)) * 2 ^ n + V 0 (l.drop (L - n)) := by
      conv_lhs => rw [← List.take_append_drop (L - n) l, V_append, V_eq, List.length_drop]
      rw [← hLd, show L - (L - n) = n by omega]
    have h2 : V 0 (l.drop (L - n)) < 2 ^ n := by
      have := V_lt (l := l.drop (L - n)) fun b hb => hl b (List.mem_of_mem_drop hb)
      rwa [List.length_drop, ← hLd, show L - (L - n) = n by omega] at this
    have h3 : V 0 l % 2 ^ n = 0 := by rw [ndv, hLd, List.take_length] at hend; exact hend
    rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2] at h3
    exact h3
  · intro he0
    obtain ⟨t, ht, htw⟩ := hit (2 * 2 ^ n - 1) (by omega) (by omega)
    have hb := hβ t ht; have h1 := hlt t
    have ht1 : nd t = 2 ^ n - 1 := by omega
    have hs := hstep t ht
    rw [htw, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hs
    have ht2 : t + 1 < L := by
      by_contra h
      have : t + 1 = L := by omega
      rw [this, hend] at hs; omega
    have b1 : β (t + 1) = 0 := by
      have := hβ (t + 1) ht2
      by_contra h
      have := inj (t + 1) ht2 t ht (by omega) (by omega); omega
    have hF := (tw (n - 1) (by omega)).2
    rw [show n - (n - 1) = 1 by omega, pow_one, show L - (n - 1) = L - n + 1 by omega,
      hstep (L - n) (by omega), hu, Nat.mod_eq_sub_mod (by omega)] at hF
    have b2 : β (L - n) = 0 := by
      have := hβ (L - n) (by omega)
      rcases Nat.lt_or_ge (2 * (2 ^ n - 1) + β (L - n) - 2 ^ n) (2 ^ n) with h | h
      · rw [Nat.mod_eq_of_lt h] at hF; omega
      · omega
    have hT := inj (t + 1) ht2 (L - n) (by omega) (by omega) (by omega)
    refine ⟨l.take t, ?_, ht1⟩
    rw [← hT, List.take_succ_eq_append_getElem ht]
    congr 2
    have : β t = 1 := by omega
    simp only [hβd] at this; rwa [List.getD_eq_getElem _ _ ht] at this

lemma window_code {n m N : ℕ} (hS : ∀ c ∈ code m, 2 ^ n ≤ c ∧ c < 2 ^ (n + 1)) (hN : Covers m N)
    (ho : ones N = (code m).card) {c i : ℕ} (h1 : 2 ^ n ≤ c) (hc : N / 2 ^ i % 2 ^ (n + 1) = c) :
    c ∈ code m ∧ N % 2 ^ (n + i + 1) ∈ tails N ∧ Pre c (N % 2 ^ (n + i + 1)) ∧
      Nat.size (N % 2 ^ (n + i + 1)) = n + i + 1 := by
  have hc2 : c < 2 ^ (n + 1) := by rw [← hc]; exact Nat.mod_lt _ (by positivity)
  have hR : N % 2 ^ (n + i + 1) / 2 ^ i = c := by
    rw [show n + i + 1 = i + (n + 1) by omega, pow_add, Nat.mod_mul_right_div_self, hc]
  have hlo : 2 ^ (n + i) ≤ N % 2 ^ (n + i + 1) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ h1).trans (by rw [← hR]; exact Nat.div_mul_le_self _ _)
  have hmem := mod_mem_tails hlo
  have hcov := (covers_iff m N).1 hN
  obtain ⟨d, hd, hdR⟩ := tail_word (free_code m) hcov ho _ hmem
  have hd' := hS d hd
  have hp := Nat.two_pow_pos n
  refine ⟨?_, hmem, ⟨i, hR⟩, size_code hlo (Nat.mod_lt _ (by positivity))⟩
  have s1 := size_code h1 hc2; have s2 := size_code hd'.1 hd'.2
  rcases pre_total (⟨i, hR⟩ : Pre c _) hdR with h | h
  · rw [pre_eq_of_size (by omega) h (by omega)]; exact hd
  · rw [← pre_eq_of_size (by omega) h (by omega)]; exact hd

lemma digits_facts {N : ℕ} (hN : N ≠ 0) :
    (∀ b ∈ (Nat.digits 2 N).reverse, b < 2) ∧ (Nat.digits 2 N).reverse.length = Nat.size N := by
  constructor
  · intro b hb; exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.1 hb)
  · rw [List.length_reverse, Nat.digits_len 2 N (by norm_num) hN, log_size hN]

/-- `shape` for the least number itself. -/
lemma shape_a {n e m : ℕ} (hn : 1 ≤ n) (he : e ≤ 1) (hm : m + 1 + e = 2 * 2 ^ n)
    (hs : ∑ c ∈ code m, gap c + e + 1 = 2 * 2 ^ n) :
    ∃ l1 l2, a m = V 0 (l1 ++ l2) ∧ (∀ b ∈ l1 ++ l2, b < 2) ∧
      (∀ c, 2 ^ n ≤ c → c + e < 2 * 2 ^ n → Win n 0 (l1 ++ l2) c) ∧
      l2.length = n ∧ V 0 l2 = 0 ∧ V 0 l1 % 2 ^ n = 2 ^ n - 1 ∧
      (e = 0 → ∃ l0, l1 = l0 ++ [1] ∧ V 0 l0 % 2 ^ n = 2 ^ n - 1) := by
  have hp : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hM1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  obtain ⟨T, hT⟩ : ∃ N, Tight m N := by
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · obtain ⟨N, h⟩ := tight_near n 1 hn (Or.inl rfl)
      exact ⟨N, by rwa [show m = 2 * 2 ^ n - 1 by omega]⟩
    · obtain ⟨N, h⟩ := tight_near n 2 hn (Or.inr rfl)
      exact ⟨N, by rwa [show m = 2 * 2 ^ n - 2 by omega]⟩
  obtain ⟨ho, hsz⟩ := ones_a_of_tight hT
  have hc := covers_a m
  have hN0 : a m ≠ 0 := covers_ne_zero (by omega) hc
  have hS : ∀ c ∈ code m, 2 ^ n ≤ c ∧ c < 2 ^ (n + 1) := by intro c hc; rw [mem_code] at hc; omega
  have cv : ∀ N, Covers m N ↔ ∀ c, 2 ^ n ≤ c → c + e < 2 * 2 ^ n →
      ∃ i, N / 2 ^ i % 2 ^ (n + 1) = c := by
    intro N
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · rw [show m = 2 * 2 ^ n - 1 by omega, covers_full, hM1]; rfl
    · rw [show m = 2 * 2 ^ n - 2 by omega, covers_full' hn, hM1]
  obtain ⟨hb, hlen⟩ := digits_facts hN0
  set l := (Nat.digits 2 (a m)).reverse with hl
  have hV : V 0 l = a m := V_digits _
  have cvl : ∀ l' : List ℕ, (∀ b ∈ l', b < 2) → ((∀ c, 2 ^ n ≤ c → c + e < 2 * 2 ^ n →
      Win n 0 l' c) ↔ Covers m (V 0 l')) := by
    intro l' hl'
    rw [cv]
    constructor
    · intro h c h1 h2; exact (win_iff hl' (by omega)).1 (h c h1 h2)
    · intro h c h1 h2; exact (win_iff hl' (by omega)).2 (h c h1 h2)
  have tk : ∀ t < l.length, V 0 (l.take (t + 1)) = a m / 2 ^ (l.length - (t + 1)) := by
    intro t ht
    have h5 := V_div (a := l.take (t + 1)) (l' := l.drop (t + 1))
      fun x hx => hb x (List.mem_of_mem_drop hx)
    rw [List.take_append_drop, List.length_drop, hV] at h5; exact h5.symm
  have ho' : ones (a m) = (code m).card := by rw [ho, card_code]
  have cov : ∀ c, 2 ^ n ≤ c → c + e < 2 * 2 ^ n → Win n 0 l c := (cvl l hb).2 (by rw [hV]; exact hc)
  obtain ⟨l1, l2, h1, h2, h3, h4, h5⟩ := shape hn he hb (by rw [hlen, hsz]; exact hs) cov
    (by
      intro t ht t' ht' h1 h2
      rw [tk t ht] at h1 h2; rw [tk t' ht'] at h2
      obtain ⟨hc1, m1, p1, s1⟩ := window_code hS hc ho' h1 rfl
      obtain ⟨-, m2, p2, s2⟩ := window_code hS hc ho' (by rw [← h2]; exact h1) rfl
      rw [← h2] at p2
      have := tail_unique (free_code m) ((covers_iff _ _).1 hc) ho' hc1 m1 m2 p1 p2
      rw [this, s2] at s1; omega)
    (by
      intro t ht h1
      rw [tk t ht] at h1 ⊢
      have := mem_code.1 (window_code hS hc ho' h1 rfl).1
      omega)
    (by
      intro l' hl' h; rw [hV]; exact a_le ((cvl l' hl').1 h))
  refine ⟨l1, l2, by rw [← h1, hV], by rw [← h1]; exact hb, by rw [← h1]; exact cov, h2, h3, h4, h5⟩

lemma gap_top {n : ℕ} (hn : 1 ≤ n) : gap (2 * 2 ^ n - 1) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hp := Nat.two_pow_pos k
  have e : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have e1 : 2 * 2 ^ (k + 1) - 1 = 2 ^ (k + 1) + (2 ^ (k + 1) - 1) := by omega
  have e2 : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by omega
  unfold gap
  rw [e1, bord_form (by omega), size_form (by omega), e2, size_form (by omega)]; omega

lemma smith_pred_big {n : ℕ} (hn : 1 ≤ n) :
    a (2 * 2 ^ n - 1) = 2 * a (2 * 2 ^ n - 2) + 2 ^ n := by
  have hp : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hM1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have c1 : code (2 * 2 ^ n - 1) = Finset.Ico (2 ^ n) (2 ^ (n + 1)) := by
    ext c; rw [mem_code, Finset.mem_Ico]; omega
  have c2 : code (2 * 2 ^ n - 1) = insert (2 * 2 ^ n - 1) (code (2 * 2 ^ n - 2)) := by
    ext c; rw [Finset.mem_insert, mem_code, mem_code]; omega
  have g1 : ∑ c ∈ code (2 * 2 ^ n - 1), gap c + 0 + 1 = 2 * 2 ^ n := by
    rw [c1, add_zero, sum_gap_full, hM1]
  have g2 : ∑ c ∈ code (2 * 2 ^ n - 2), gap c + 1 + 1 = 2 * 2 ^ n := by
    rw [c2, Finset.sum_insert (by rw [mem_code]; omega), gap_top hn] at g1; omega
  have mk : ∀ x : ℕ, x % 2 ^ n = 2 ^ n - 1 → (2 * x + 1) % 2 ^ n = x % 2 ^ n := by
    intro x hx
    have h := win_mod (n := n) (x := x) (b := 1) (by norm_num)
    have h2 := Nat.mod_mod_of_dvd (2 * x + 1) (pow_dvd_pow 2 (show n ≤ n + 1 by omega))
    rw [h, hx] at h2
    rw [← h2, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), hx]; omega
  apply le_antisymm
  · -- insert a 1
    obtain ⟨l1, l2, h1, hb, hcov, hl2, hz, hst, -⟩ :=
      shape_a (e := 1) (m := 2 * 2 ^ n - 2) hn le_rfl (by omega) g2
    have hb' : ∀ b ∈ l1 ++ [1] ++ l2, b < 2 := by
      intro b h; simp only [List.mem_append, List.mem_singleton] at h
      rcases h with (h | h) | h
      · exact hb b (List.mem_append_left _ h)
      · omega
      · exact hb b (List.mem_append_right _ h)
    have hval : V 0 (l1 ++ [1] ++ l2) = 2 * a (2 * 2 ^ n - 2) + 2 ^ n := by
      rw [h1, V_append, V_append, V_append, V_eq, V_eq l2 (V 0 l1), hl2, hz, V_cons]
      simp only [V, List.foldl_nil]; ring
    rw [← hval]
    apply a_le
    rw [covers_full]
    intro c hc1 hc2
    rw [← win_iff hb' (by omega)]
    have hs : V 0 (l1 ++ [1]) % 2 ^ n = V 0 l1 % 2 ^ n := by rw [V_append, V_cons]; exact mk _ hst
    rw [win_append, win_append]
    by_cases hc : c + 1 < 2 * 2 ^ n
    · rcases win_append.1 (hcov c hc1 hc) with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr ((win_congr hs).2 h)
    · refine Or.inl (Or.inr ⟨[], 1, [], rfl, ?_⟩)
      rw [List.nil_append, V_cons]
      show (2 * V 0 l1 + 1) % 2 ^ (n + 1) = c
      rw [win_mod (by norm_num), hst]; omega
  · -- delete a 1
    obtain ⟨l1, l2, h1, hb, hcov, hl2, hz, -, h0⟩ :=
      shape_a (e := 0) (m := 2 * 2 ^ n - 1) hn (by omega) (by omega) g1
    obtain ⟨l0, rfl, hst⟩ := h0 rfl
    have hb' : ∀ b ∈ l0 ++ l2, b < 2 := by
      intro b h; apply hb; simp only [List.mem_append] at h ⊢; tauto
    have hval : a (2 * 2 ^ n - 1) = 2 * V 0 (l0 ++ l2) + 2 ^ n := by
      rw [h1, V_append, V_append, V_append, V_eq, V_eq l2 (V 0 l0), hl2, hz, V_cons]
      simp only [V, List.foldl_nil]; ring
    have : a (2 * 2 ^ n - 2) ≤ V 0 (l0 ++ l2) := by
      apply a_le
      rw [covers_full' hn]
      intro c hc1 hc2
      rw [← win_iff hb' (by omega)]
      have hs : V 0 (l0 ++ [1]) % 2 ^ n = V 0 l0 % 2 ^ n := by rw [V_append, V_cons]; exact mk _ hst
      have h := hcov c hc1 (by omega)
      rw [win_append, win_append] at h
      rw [win_append]
      rcases h with (h | h) | h
      · exact Or.inl h
      · exfalso
        obtain ⟨u, b, u', h2, h3⟩ := h
        rcases u with _ | ⟨x, u⟩
        · simp only [List.nil_append, List.cons.injEq] at h2
          obtain ⟨rfl, -⟩ := h2
          rw [List.nil_append, V_cons] at h3
          have h4 : (2 * V 0 l0 + 1) % 2 ^ (n + 1) = c := h3
          rw [win_mod (by norm_num), hst] at h4; omega
        · simp at h2
      · exact Or.inr ((win_congr hs).1 h)
    omega

/-- **Conjecture 1** (Smith): `a(2^k - 1) = 2 a(2^k - 2) + 2^(k-1)`. -/
theorem smith_pred (k : ℕ) (hk : 1 ≤ k) : a (2 ^ k - 1) = 2 * a (2 ^ k - 2) + 2 ^ (k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a_zero, a_one]
  · have h := smith_pred_big hn
    rw [Nat.add_sub_cancel, show 2 ^ (n + 1) = 2 * 2 ^ n by ring]; exact h

/-- The special case `n = 2^k + 1` of Smith's prefix conjecture: `a(n)` begins with the binary
expansion of `2^⌊log₂(n-1)⌋ + 1`. The general case is not proved here. -/
theorem smith_prefix_succ (k : ℕ) :
    Nat.digits 2 (2 ^ k + 1) <:+ Nat.digits 2 (a (2 ^ k + 1)) := by
  have h0 : a (2 ^ k) ≠ 0 := covers_ne_zero Nat.one_le_two_pow (covers_a _)
  rw [suffix_iff_pre (Nat.succ_ne_zero _)]
  obtain ⟨s, r, hr, hs⟩ := form _ h0
  have hlog : Nat.log 2 (a (2 ^ k)) = s := by
    have := log_size h0; rw [hs, size_form hr] at this; rw [hs]; omega
  refine ⟨s, ?_⟩
  rw [smith_succ, hlog, hs, show 2 ^ (k + s) + (2 ^ s + r) = r + 2 ^ s * (2 ^ k + 1) by ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add]

end ShortestBinarySuperstring

#print axioms ShortestBinarySuperstring.smith_pred
#print axioms ShortestBinarySuperstring.smith_succ
#print axioms ShortestBinarySuperstring.schoenfield_ones
#print axioms ShortestBinarySuperstring.smith_prefix_succ
