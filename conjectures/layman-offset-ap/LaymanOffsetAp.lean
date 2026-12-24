-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
OEIS A105266 (J. W. Layman, 2005). The greedy sequence `a(1) = 1`, `a(n)` least above `a(n-1)` with
no three terms `x < y < z` satisfying `z - y = y - x + 1`, consists exactly of the positive integers
whose base-3 representation satisfies (i) only 0's follow a 1, (ii) a final run of 0's follows a 1.
-/

namespace LaymanOffsetAp

/-- No three elements `x < y < z` of `S` satisfy `z - y = y - x + 1`. -/
def OffsetFree (S : Set ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → z - y ≠ y - x + 1

/-- The literal definition of A105266 (offset 1; the value `a 0` is irrelevant). -/
def IsLayman (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n, 1 ≤ n →
    IsLeast {m | a n < m ∧ OffsetFree (insert m (a '' Set.Icc 1 n))} (a (n + 1))

/-- Base-3 representation, most significant digit first. -/
def rep (n : ℕ) : List ℕ := (Nat.digits 3 n).reverse

/-- (i) only 0's follow a 1. -/
def OnlyZerosFollowOne (w : List ℕ) : Prop :=
  ∀ u v, w = u ++ 1 :: v → ∀ d ∈ v, d = 0

/-- (ii) a final (maximal, nonempty) run of 0's follows a 1. -/
def FinalZerosFollowOne (w : List ℕ) : Prop :=
  ∀ u d k, w = u ++ d :: List.replicate (k + 1) 0 → d ≠ 0 → d = 1

/-- Layman's condition. -/
def Digit (n : ℕ) : Prop := OnlyZerosFollowOne (rep n) ∧ FinalZerosFollowOne (rep n)

/-- No base-3 digit equal to 1. -/
def D (n : ℕ) : Prop := 1 ∉ Nat.digits 3 n

/-- Working form of the set. -/
def P (n : ℕ) : Prop := 0 < n ∧ D ((n - 1) / 3)

lemma digits_step (q r : ℕ) (hr : r < 3) (h : 0 < 3 * q + r) :
    Nat.digits 3 (3 * q + r) = r :: Nat.digits 3 q := by
  rw [Nat.digits_def' (by norm_num) h]
  congr 1
  · omega
  · congr 1; omega

lemma D_zero : D 0 := by simp [D]

lemma D_step (q r : ℕ) (hr : r < 3) : D (3 * q + r) ↔ r ≠ 1 ∧ D q := by
  rcases Nat.eq_zero_or_pos (3 * q + r) with h | h
  · obtain ⟨rfl, rfl⟩ : q = 0 ∧ r = 0 := by omega
    simp [D]
  · unfold D
    rw [digits_step q r hr h, List.mem_cons, not_or]
    exact and_congr_left fun _ => ne_comm

lemma D_even (n : ℕ) (h : D n) : n % 2 = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · have e : n = 3 * (n / 3) + n % 3 := by omega
      rw [e, D_step _ _ (by omega)] at h
      have := ih (n / 3) (by omega) h.2
      omega

lemma D_apfree (a b c : ℕ) (ha : D a) (hb : D b) (hc : D c) (h : a + c = 2 * b) : a = b := by
  induction b using Nat.strong_induction_on generalizing a c with
  | _ b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hn
    · omega
    · rw [show a = 3 * (a / 3) + a % 3 by omega, D_step _ _ (by omega)] at ha
      rw [show b = 3 * (b / 3) + b % 3 by omega, D_step _ _ (by omega)] at hb
      rw [show c = 3 * (c / 3) + c % 3 by omega, D_step _ _ (by omega)] at hc
      have := ih (b / 3) (by omega) (a / 3) (c / 3) ha.2 hb.2 hc.2 (by omega)
      omega

lemma P_free : OffsetFree {n | P n} := by
  rintro x ⟨hx, dx⟩ y ⟨hy, dy⟩ z ⟨hz, dz⟩ hxy hyz h
  have ex := D_even _ dx
  have ey := D_even _ dy
  have ez := D_even _ dz
  have := D_apfree _ _ _ dx dy dz (by omega)
  omega

lemma cover (c : ℕ) : D c ∨ ∃ a b, D a ∧ D b ∧ b < c ∧ (a + c = 2 * b ∨ a + c = 2 * b + 1) := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · exact Or.inl D_zero
    have mk : ∀ q r, r < 3 → r ≠ 1 → D q → D (3 * q + r) := fun q r h h' hq =>
      (D_step q r h).2 ⟨h', hq⟩
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ c = 3 * q + r := ⟨c / 3, c % 3, by omega, by omega⟩
    rcases ih q (by omega) with h | ⟨a, b, ha, hb, hlt, h | h⟩
    · by_cases h1 : r = 1
      · exact Or.inr ⟨3 * q + 0, 3 * q + 0, mk _ _ (by omega) (by omega) h,
          mk _ _ (by omega) (by omega) h, by omega, by omega⟩
      · exact Or.inl (mk _ _ hr h1 h)
    · right
      by_cases h2 : r = 2
      · exact ⟨3 * a + 2, 3 * b + 2, mk _ _ (by omega) (by omega) ha,
          mk _ _ (by omega) (by omega) hb, by omega, by omega⟩
      · exact ⟨3 * a + 0, 3 * b + 0, mk _ _ (by omega) (by omega) ha,
          mk _ _ (by omega) (by omega) hb, by omega, by omega⟩
    · right
      by_cases h0 : r = 0
      · exact ⟨3 * a + 2, 3 * b + 2, mk _ _ (by omega) (by omega) ha,
          mk _ _ (by omega) (by omega) hb, by omega, by omega⟩
      · exact ⟨3 * a + 0, 3 * b + 2, mk _ _ (by omega) (by omega) ha,
          mk _ _ (by omega) (by omega) hb, by omega, by omega⟩

lemma P_mk (a i : ℕ) (ha : D a) (hi : i < 3) : P (3 * a + i + 1) :=
  ⟨by omega, by rwa [show (3 * a + i + 1 - 1) / 3 = a by omega]⟩

lemma P_blocked (z : ℕ) (hz : 0 < z) (h : ¬ P z) :
    ∃ x y, P x ∧ P y ∧ x < y ∧ y < z ∧ z - y = y - x + 1 := by
  obtain ⟨c, k, hk, rfl⟩ : ∃ c k, k < 3 ∧ z = 3 * c + k + 1 :=
    ⟨(z - 1) / 3, (z - 1) % 3, by omega, by omega⟩
  rcases cover c with hc | ⟨a, b, ha, hb, hlt, e | e⟩
  · exact absurd (P_mk c k hc hk) h
  · have go : ∀ i j, i < 3 → j < 3 → i + k = 2 * j + 1 → ∃ x y, P x ∧ P y ∧ x < y ∧
        y < 3 * c + k + 1 ∧ 3 * c + k + 1 - y = y - x + 1 := fun i j hi hj hij =>
      ⟨_, _, P_mk a i ha hi, P_mk b j hb hj, by omega, by omega, by omega⟩
    interval_cases k
    · exact go 1 0 (by omega) (by omega) (by omega)
    · exact go 0 0 (by omega) (by omega) (by omega)
    · exact go 1 1 (by omega) (by omega) (by omega)
  · have go : ∀ i j, i < j → j < 3 → 3 + i + k = 2 * j + 1 → ∃ x y, P x ∧ P y ∧ x < y ∧
        y < 3 * c + k + 1 ∧ 3 * c + k + 1 - y = y - x + 1 := fun i j hi hj hij =>
      ⟨_, _, P_mk a i ha (by omega), P_mk b j hb hj, by omega, by omega, by omega⟩
    interval_cases k
    · exact go 0 1 (by omega) (by omega) (by omega)
    · exact go 1 2 (by omega) (by omega) (by omega)
    · exact go 0 2 (by omega) (by omega) (by omega)

/-! ### The literal digit condition -/

/-- `w` (least significant digit first) has a lowest nonzero digit equal to 1, if any. -/
def LowOne (w : List ℕ) : Prop := ∀ k d u, w = List.replicate k 0 ++ d :: u → d ≠ 0 → d = 1

lemma only_iff (w : List ℕ) :
    OnlyZerosFollowOne w.reverse ↔ ∀ v u, w = v ++ 1 :: u → ∀ d ∈ v, d = 0 := by
  constructor
  · intro h v u e d hd
    exact h u.reverse v.reverse (by simp [e]) d (by simpa using hd)
  · intro h u v e d hd
    exact h v.reverse u.reverse (by simpa using congrArg List.reverse e) d (by simpa using hd)

lemma final_iff (w : List ℕ) :
    FinalZerosFollowOne w.reverse ↔
      ∀ k d u, w = List.replicate (k + 1) 0 ++ d :: u → d ≠ 0 → d = 1 := by
  constructor
  · intro h k d u e
    exact h u.reverse d k (by simp [e])
  · intro h u d k e
    exact h k d u.reverse (by
      have := congrArg List.reverse e
      simpa only [List.reverse_reverse, List.reverse_append, List.reverse_cons,
        List.reverse_replicate, List.append_assoc, List.singleton_append] using this)

lemma only_zero (w : List ℕ) :
    OnlyZerosFollowOne (0 :: w).reverse ↔ OnlyZerosFollowOne w.reverse := by
  rw [only_iff, only_iff]
  constructor
  · intro h v u e d hd
    exact h (0 :: v) u (by simp [e]) d (List.mem_cons_of_mem _ hd)
  · intro h v u e d hd
    cases v with
    | nil => simp at hd
    | cons b v =>
      simp only [List.cons_append, List.cons.injEq] at e
      rcases List.mem_cons.1 hd with rfl | hd
      · exact e.1.symm
      · exact h v u e.2 d hd

lemma only_ne (r : ℕ) (hr : r ≠ 0) (w : List ℕ) :
    OnlyZerosFollowOne (r :: w).reverse ↔ 1 ∉ w := by
  rw [only_iff]
  constructor
  · intro h hm
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hm
    exact hr (h (r :: s) t rfl r (by simp))
  · intro h v u e d hd
    cases v with
    | nil => simp at hd
    | cons b v =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact absurd (by simp [e.2]) h

lemma final_ne (r : ℕ) (hr : r ≠ 0) (w : List ℕ) : FinalZerosFollowOne (r :: w).reverse := by
  rw [final_iff]
  intro k d u e
  simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at e
  exact absurd e.1 hr

lemma final_zero (w : List ℕ) : FinalZerosFollowOne (0 :: w).reverse ↔ LowOne w := by
  rw [final_iff]
  constructor
  · intro h k d u e
    exact h k d u (by simp [e, List.replicate_succ])
  · intro h k d u e
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at e
    exact h k d u e.2

lemma low_zero (w : List ℕ) : LowOne (0 :: w) ↔ LowOne w := by
  constructor
  · intro h k d u e
    exact h (k + 1) d u (by simp [e, List.replicate_succ])
  · intro h k d u e hd
    cases k with
    | zero => simp at e; exact absurd e.1.symm hd
    | succ k =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at e
      exact h k d u e.2 hd

lemma low_ne (r : ℕ) (hr : r ≠ 0) (w : List ℕ) : LowOne (r :: w) ↔ r = 1 := by
  constructor
  · intro h
    exact h 0 r w rfl hr
  · intro h k d u e _
    cases k with
    | zero => simp at e; omega
    | succ k =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at e
      exact absurd e.1 hr

lemma trailing (q : ℕ) (hq : 0 < q) :
    (OnlyZerosFollowOne (rep q) ∧ LowOne (Nat.digits 3 q)) ↔ D (q - 1) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    obtain ⟨p, r, hr, rfl⟩ : ∃ p r, r < 3 ∧ q = 3 * p + r := ⟨q / 3, q % 3, by omega, by omega⟩
    unfold rep
    rw [digits_step p r hr hq]
    interval_cases r
    · rw [only_zero, low_zero, show 3 * p + 0 - 1 = 3 * (p - 1) + 2 by omega,
        D_step _ _ (by omega)]
      simpa [rep] using ih p (by omega) (by omega)
    · rw [only_ne 1 (by omega), low_ne 1 (by omega), show 3 * p + 1 - 1 = 3 * p + 0 by omega,
        D_step _ _ (by omega)]
      simp [D]
    · rw [low_ne 2 (by omega), show 3 * p + 2 - 1 = 3 * p + 1 by omega, D_step _ _ (by omega)]
      simp

lemma digit_iff (n : ℕ) (hn : 0 < n) : Digit n ↔ P n := by
  obtain ⟨p, r, hr, rfl⟩ : ∃ p r, r < 3 ∧ n = 3 * p + r := ⟨n / 3, n % 3, by omega, by omega⟩
  unfold Digit P rep
  rw [digits_step p r hr hn]
  by_cases h0 : r = 0
  · subst h0
    rw [only_zero, final_zero, show (3 * p + 0 - 1) / 3 = p - 1 by omega]
    simpa [rep, show 0 < p by omega] using trailing p (by omega)
  · rw [only_ne r h0, show (3 * p + r - 1) / 3 = p by omega]
    exact ⟨fun h => ⟨hn, h.1⟩, fun h => ⟨h.2, final_ne r h0 _⟩⟩

/-! ### The greedy sequence -/

lemma P_infinite : {n | P n}.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  have key : ∀ k, ∃ a, D a ∧ k ≤ a := by
    intro k
    induction k with
    | zero => exact ⟨0, D_zero, le_rfl⟩
    | succ k ih =>
      obtain ⟨a, ha, h⟩ := ih
      exact ⟨3 * a + 2, (D_step a 2 (by omega)).2 ⟨by omega, ha⟩, by omega⟩
  obtain ⟨a, ha, h⟩ := key B
  have : 3 * a + 0 + 1 ≤ B := hB (P_mk a 0 ha (by omega))
  omega

/-- The increasing enumeration of `P`, indexed from 1. -/
noncomputable def e (n : ℕ) : ℕ := Nat.nth P (n - 1)

lemma e_isLayman : IsLayman e := by
  have hinf := P_infinite
  have mono := Nat.nth_strictMono hinf
  have mem : ∀ n, P (Nat.nth P n) := Nat.nth_mem_of_infinite hinf
  have surj : ∀ m, P m → ∃ k, Nat.nth P k = m := fun m hm => by
    have : m ∈ Set.range (Nat.nth P) := by rw [Nat.range_nth_of_infinite hinf]; exact hm
    exact this
  constructor
  · obtain ⟨k, hk⟩ := surj 1 (P_mk 0 0 D_zero (by omega))
    have h1 : Nat.nth P 0 ≤ Nat.nth P k := mono.monotone (Nat.zero_le k)
    have h2 : 0 < Nat.nth P 0 := (mem 0).1
    show Nat.nth P 0 = 1
    omega
  · intro n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine ⟨⟨mono (show n < n + 1 by omega), ?_⟩, ?_⟩
    · have sub : insert (e (n + 1 + 1)) (e '' Set.Icc 1 (n + 1)) ⊆ {n | P n} := by
        rintro x (rfl | ⟨k, -, rfl⟩) <;> exact mem _
      exact fun x hx y hy z hz => P_free x (sub hx) y (sub hy) z (sub hz)
    · rintro m ⟨hm, hfree⟩
      by_contra hlt
      have hlt : m < Nat.nth P (n + 1) := not_le.1 hlt
      have hm : Nat.nth P n < m := hm
      have early : ∀ x, P x → x < Nat.nth P (n + 1) → x ∈ e '' Set.Icc 1 (n + 1) := by
        intro x hx hxl
        obtain ⟨k, rfl⟩ := surj x hx
        have := mono.lt_iff_lt.1 hxl
        exact ⟨k + 1, ⟨by omega, by omega⟩, rfl⟩
      have notP : ¬ P m := by
        intro h
        obtain ⟨k, rfl⟩ := surj m h
        have h1 := mono.lt_iff_lt.1 hlt
        have h2 := mono.lt_iff_lt.1 hm
        omega
      obtain ⟨x, y, hx, hy, hxy, hym, h⟩ := P_blocked m (by omega) notP
      exact hfree x (Or.inr (early x hx (by omega))) y (Or.inr (early y hy (by omega))) m
        (Or.inl rfl) hxy hym h

lemma unique (a b : ℕ → ℕ) (ha : IsLayman a) (hb : IsLayman b) (n : ℕ) (hn : 1 ≤ n) :
    a n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge 1 n with h | h
    · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have img : a '' Set.Icc 1 n = b '' Set.Icc 1 n :=
        Set.image_congr fun k hk => ih k (by have := hk.2; omega) hk.1
      have h1 := ha.2 n (by omega)
      rw [img, ih n (by omega) (by omega)] at h1
      exact h1.unique (hb.2 n (by omega))
    · obtain rfl : n = 1 := by omega
      rw [ha.1, hb.1]

/-- The greedy sequence of A105266 exists. -/
theorem layman_exists : ∃ a, IsLayman a := ⟨e, e_isLayman⟩

/-- Layman's conjecture (A105266): the terms are exactly the positive integers whose base-3
representation satisfies (i) and (ii). -/
theorem layman_conjecture (a : ℕ → ℕ) (ha : IsLayman a) :
    {m | ∃ n, 1 ≤ n ∧ a n = m} =
      {m | 0 < m ∧ OnlyZerosFollowOne (rep m) ∧ FinalZerosFollowOne (rep m)} := by
  ext m
  constructor
  · rintro ⟨n, hn, rfl⟩
    rw [unique a e ha e_isLayman n hn]
    have : P (e n) := Nat.nth_mem_of_infinite P_infinite _
    exact ⟨this.1, (digit_iff _ this.1).2 this⟩
  · rintro ⟨hm, hd⟩
    have hP : m ∈ Set.range (Nat.nth P) := by
      rw [Nat.range_nth_of_infinite P_infinite]; exact (digit_iff m hm).1 hd
    obtain ⟨k, hk⟩ := hP
    exact ⟨k + 1, by omega, (unique a e ha e_isLayman (k + 1) (by omega)).trans hk⟩

end LaymanOffsetAp

#print axioms LaymanOffsetAp.layman_exists
#print axioms LaymanOffsetAp.layman_conjecture
