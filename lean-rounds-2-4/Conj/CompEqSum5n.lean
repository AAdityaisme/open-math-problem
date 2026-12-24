-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# Kimberling's complementary equation a(n) + b(n) = 5n (OEIS A305847, A305848)

OEIS comment (Clark Kimberling, Jun 11 2018): "The increasing complementary sequences a() and b()
are uniquely determined by the titular equation and initial value. Let x = (5 - sqrt(5))/2 and
y = (5 + sqrt(5))/2. Let r = y - 2 = golden ratio (A001622). It appears that
2 - r <= n*x - a(n) < r and 2 - r < b(n) - n*y < r for all n >= 1."

The first chain is true. In the second chain the strict lower bound fails at n = 1 (equality) and
holds for n >= 2. Sequences are indexed by `ℕ`; only the indices n >= 1 carry meaning.
-/

namespace CompEqSum5n

/-- The titular equation with its initial value: `a`, `b` increasing and complementary on the
positive integers, `a 1 = 1`, `a n + b n = 5 n`. -/
structure IsSolution (a b : ℕ → ℕ) : Prop where
  init : a 1 = 1
  eqn : ∀ n, 1 ≤ n → a n + b n = 5 * n
  mono_a : ∀ i j, 1 ≤ i → i < j → a i < a j
  mono_b : ∀ i j, 1 ≤ i → i < j → b i < b j
  pos_b : ∀ n, 1 ≤ n → 1 ≤ b n
  cover : ∀ m, 1 ≤ m → (∃ n, 1 ≤ n ∧ a n = m) ∨ (∃ n, 1 ≤ n ∧ b n = m)
  disj : ∀ i j, 1 ≤ i → 1 ≤ j → a i ≠ b j

noncomputable def x : ℝ := (5 - √5) / 2
noncomputable def y : ℝ := (5 + √5) / 2
noncomputable def r : ℝ := y - 2

theorem r_eq_goldenRatio : r = Real.goldenRatio := by
  unfold r y Real.goldenRatio; ring

section Solution

variable {a b : ℕ → ℕ}

theorem split (h : IsSolution a b) (m : ℕ) : ∃ i j, i + j = m ∧
    (1 ≤ i → a i ≤ m) ∧ m < a (i + 1) ∧ (1 ≤ j → b j ≤ m) ∧ m < b (j + 1) := by
  induction m with
  | zero =>
    refine ⟨0, 0, rfl, by omega, ?_, by omega, ?_⟩
    · simp [h.init]
    · exact h.pos_b 1 le_rfl
  | succ m ih =>
    obtain ⟨i, j, hij, hai, hai', hbj, hbj'⟩ := ih
    rcases h.cover (m + 1) (by omega) with ⟨n, hn, e⟩ | ⟨n, hn, e⟩
    · have h1 : n = i + 1 := by
        rcases lt_trichotomy n (i + 1) with l | l | l
        · have := hai (by omega)
          rcases Nat.lt_or_ge n i with l' | l'
          · have := h.mono_a n i hn l'; omega
          · have : n = i := by omega
            subst this; omega
        · exact l
        · have := h.mono_a (i + 1) n (by omega) l; omega
      subst h1
      refine ⟨i + 1, j, by omega, fun _ => e.le, ?_, fun hj => (hbj hj).trans (by omega), ?_⟩
      · have := h.mono_a (i + 1) (i + 1 + 1) (by omega) (by omega); omega
      · have := h.disj (i + 1) (j + 1) (by omega) (by omega); omega
    · have h1 : n = j + 1 := by
        rcases lt_trichotomy n (j + 1) with l | l | l
        · have := hbj (by omega)
          rcases Nat.lt_or_ge n j with l' | l'
          · have := h.mono_b n j hn l'; omega
          · have : n = j := by omega
            subst this; omega
        · exact l
        · have := h.mono_b (j + 1) n (by omega) l; omega
      subst h1
      refine ⟨i, j + 1, by omega, fun hi => (hai hi).trans (by omega), ?_, fun _ => e.le, ?_⟩
      · have := h.disj (i + 1) (j + 1) (by omega) (by omega); omega
      · have := h.mono_b (j + 1) (j + 1 + 1) (by omega) (by omega); omega

/-- `a n = n + k`, where `k` is the number of terms of `b` below `a n`. -/
theorem count_a (h : IsSolution a b) {n : ℕ} (hn : 1 ≤ n) :
    ∃ k, a n = n + k ∧ (1 ≤ k → b k < a n) ∧ a n < b (k + 1) := by
  obtain ⟨i, j, hij, hai, hai', hbj, hbj'⟩ := split h (a n)
  have h1 : i = n := by
    rcases lt_trichotomy i n with l | l | l
    · rcases Nat.lt_or_ge (i + 1) n with l' | l'
      · have := h.mono_a (i + 1) n (by omega) l'; omega
      · have : i + 1 = n := by omega
        rw [this] at hai'; omega
    · exact l
    · have := h.mono_a n i hn l
      have := hai (by omega); omega
  subst h1
  exact ⟨j, hij.symm, fun hj => lt_of_le_of_ne (hbj hj) (h.disj i j hn hj).symm, hbj'⟩

theorem add_le_b (h : IsSolution a b) {i : ℕ} (hi : 1 ≤ i) (t : ℕ) : b i + t ≤ b (i + t) := by
  induction t with
  | zero => simp
  | succ t ih => have := h.mono_b (i + t) (i + (t + 1)) (by omega) (by omega); omega

theorem a_le (h : IsSolution a b) {n : ℕ} (hn : 1 ≤ n) : a n ≤ 2 * n := by
  induction n, hn using Nat.le_induction with
  | base => simp [h.init]
  | succ n hn ih =>
    obtain ⟨k, hk, hbk, -⟩ := count_a h (n := n + 1) (by omega)
    by_contra hc
    have h1 := add_le_b h (i := n + 2) (by omega) (k - (n + 2))
    rw [show n + 2 + (k - (n + 2)) = k by omega] at h1
    have h2 := hbk (by omega)
    have h3 := add_le_b h hn 2
    have h4 := h.eqn n hn
    omega

/-- The structure step: `a n` is `b k + i` with `i ∈ {1, 2, 3}`, `k = a n - n` small compared with
`n`, and `i = 3` only if `a (k + 1) = a k + 1`. The case `k = 0` is separate. -/
theorem step (h : IsSolution a b) {n : ℕ} (hn : 1 ≤ n) :
    (a n = n ∧ n ≤ 3) ∨ ∃ k i, 1 ≤ k ∧ 1 ≤ i ∧ i ≤ 3 ∧ a n = n + k ∧ a n = b k + i ∧
      2 * k + i ≤ n ∧ (i = 3 → a (k + 1) = a k + 1) := by
  obtain ⟨k, hk, hbk, hbk'⟩ := count_a h hn
  rcases Nat.eq_zero_or_pos k with rfl | hkp
  · left
    have := h.eqn 1 le_rfl
    have := h.init
    simp only [zero_add] at hbk'
    omega
  · right
    have h1 := hbk hkp
    have h2 := h.eqn k hkp
    have h3 := h.eqn (k + 1) (by omega)
    have h4 := h.mono_a k (k + 1) hkp (by omega)
    have h5 := a_le h hkp
    exact ⟨k, a n - b k, hkp, by omega, by omega, hk, by omega, by omega, by omega⟩

theorem sqrt5_bounds : (2.2 : ℝ) < √5 ∧ √5 < 2.25 ∧ √5 * √5 = 5 := by
  refine ⟨?_, ?_, Real.mul_self_sqrt (by norm_num)⟩
  · rw [Real.lt_sqrt] <;> norm_num
  · rw [Real.sqrt_lt'] <;> norm_num

/-- With `D n = n x - a n`, the step reads `D n = (2 - r) (D k + i)`. -/
theorem disc_rec {n k i ak an : ℝ} (h1 : an = n + k) (h2 : an = 5 * k - ak + i) :
    n * x - an = (2 - r) * (k * x - ak + i) := by
  obtain ⟨-, -, hs⟩ := sqrt5_bounds
  have hn : n = 4 * k - ak + i := by linarith
  subst hn
  unfold r y x
  subst h2
  linear_combination (-(k : ℝ) / 4) * hs

theorem disc_rec' (h : IsSolution a b) {n k i : ℕ} (hk : 1 ≤ k) (h1 : a n = n + k)
    (h2 : a n = b k + i) : (n : ℝ) * x - a n = (2 - r) * ((k : ℝ) * x - a k + i) := by
  have e : (a k : ℝ) + b k = 5 * k := by exact_mod_cast h.eqn k hk
  have e1 : (a n : ℝ) = n + k := by exact_mod_cast h1
  have e2 : (a n : ℝ) = b k + i := by exact_mod_cast h2
  exact disc_rec e1 (by linarith)

theorem bounds_aux (h : IsSolution a b) (n : ℕ) (hn : 1 ≤ n) :
    2 - r ≤ n * x - a n ∧ n * x - a n < r ∧ (2 ≤ n → 7 - 4 * r ≤ n * x - a n) := by
  obtain ⟨s1, s2, hs⟩ := sqrt5_bounds
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases step h hn with ⟨e, hn3⟩ | ⟨k, i, hk, hi, hi3, e1, e2, hkn, h3⟩
    · rw [e]
      unfold r y x
      interval_cases n
      · refine ⟨?_, ?_, by omega⟩ <;> push_cast <;> linarith
      · refine ⟨?_, ?_, fun _ => ?_⟩ <;> push_cast <;> linarith
      · refine ⟨?_, ?_, fun _ => ?_⟩ <;> push_cast <;> linarith
    · obtain ⟨l, u, -⟩ := ih k (by omega) hk
      rw [disc_rec' h hk e1 e2]
      have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
      have t : (0 : ℝ) < 2 - r := by unfold r y; linarith
      have low : 7 - 4 * r ≤ (2 - r) * ((k : ℝ) * x - a k + i) := by
        have : (2 - r) * (2 - r + 1) ≤ (2 - r) * ((k : ℝ) * x - a k + i) :=
          mul_le_mul_of_nonneg_left (by linarith) t.le
        refine le_trans (le_of_eq ?_) this
        unfold r y
        linear_combination (-(1 : ℝ) / 4) * hs
      refine ⟨le_trans ?_ low, ?_, fun _ => low⟩
      · unfold r y; linarith
      · rcases Nat.lt_or_ge i 3 with hi2 | hi2
        · have hi2' : (i : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp hi2
          have : (2 - r) * ((k : ℝ) * x - a k + i) < (2 - r) * (r + 2) :=
            mul_lt_mul_of_pos_left (by linarith) t
          refine this.trans ?_
          unfold r y
          nlinarith
        · have hi3' : i = 3 := by omega
          obtain ⟨-, u', -⟩ := ih (k + 1) (by omega) (by omega)
          rw [h3 hi3'] at u'
          push_cast at u'
          have : (2 - r) * ((k : ℝ) * x - a k + i) < (2 - r) * (r - x + 1 + 3) := by
            refine mul_lt_mul_of_pos_left ?_ t
            rw [hi3']; push_cast; linarith
          refine this.trans_le (le_of_eq ?_)
          unfold r y x
          linear_combination (-(1 : ℝ) / 2) * hs

theorem disc_eq (h : IsSolution a b) {n : ℕ} (hn : 1 ≤ n) :
    (b n : ℝ) - n * y = n * x - a n := by
  have e : (a n : ℝ) + b n = 5 * n := by exact_mod_cast h.eqn n hn
  unfold x y
  linarith

/-- First chain of the OEIS comment, exactly as stated. -/
theorem conjecture_a (h : IsSolution a b) :
    ∀ n : ℕ, 1 ≤ n → 2 - r ≤ n * x - a n ∧ n * x - a n < r :=
  fun n hn => ⟨(bounds_aux h n hn).1, (bounds_aux h n hn).2.1⟩

/-- Second chain, corrected: `≤` for all `n ≥ 1`, and strict for `n ≥ 2`. -/
theorem conjecture_b_corrected (h : IsSolution a b) :
    ∀ n : ℕ, 1 ≤ n → 2 - r ≤ b n - n * y ∧ b n - n * y < r ∧ (2 ≤ n → 2 - r < b n - n * y) := by
  intro n hn
  obtain ⟨s1, s2, -⟩ := sqrt5_bounds
  obtain ⟨l, u, l2⟩ := bounds_aux h n hn
  rw [disc_eq h hn]
  refine ⟨l, u, fun h2 => lt_of_lt_of_le ?_ (l2 h2)⟩
  unfold r y; linarith

theorem equality_at_one (h : IsSolution a b) : (b 1 : ℝ) - (1 : ℕ) * y = 2 - r := by
  rw [disc_eq h le_rfl, h.init]
  unfold r y x; push_cast; ring

/-- Second chain of the OEIS comment as printed (strict lower bound for all `n ≥ 1`) is false. -/
theorem conjecture_b_printed_false (h : IsSolution a b) :
    ¬ ∀ n : ℕ, 1 ≤ n → 2 - r < b n - n * y ∧ b n - n * y < r :=
  fun H => absurd (H 1 le_rfl).1 (by rw [equality_at_one h]; exact lt_irrefl _)

/-- Best lower constant for `n ≥ 2`: `7 - 4 r = 0.5278...`, attained at `n = 4`. -/
theorem sharp_lower (h : IsSolution a b) :
    (∀ n : ℕ, 2 ≤ n → 7 - 4 * r ≤ n * x - a n) ∧ ((4 : ℕ) : ℝ) * x - a 4 = 7 - 4 * r := by
  refine ⟨fun n hn => (bounds_aux h n (by omega)).2.2 hn, ?_⟩
  have e : a 4 = 5 := by
    have h1 := h.init
    have h2 := h.eqn 1 le_rfl
    rcases step h (n := 4) (by omega) with ⟨-, h4⟩ | ⟨k, i, hk, hi, -, e1, e2, hkn, -⟩
    · omega
    · have : k = 1 := by omega
      omega
  rw [e]; unfold r y x; push_cast; ring

theorem sup_step (h : IsSolution a b) {n : ℕ} (hn : 2 ≤ n) (e : a n = a (n - 1) + 1) :
    ∃ n', 2 ≤ n' ∧ a n' = a (n' - 1) + 1 ∧
      r - (n' * x - a n') = (2 - r) * (r - (n * x - a n)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at e
  have hk : 1 ≤ k := by omega
  have e1 := h.eqn k hk
  have e2 := h.eqn (k + 1) (by omega)
  have e3 := a_le h hk
  have key : ∀ t, 1 ≤ t → t ≤ 3 → a (b k + t - k) = b k + t := by
    intro t ht ht3
    rcases h.cover (b k + t) (by omega) with ⟨m, hm, em⟩ | ⟨m, hm, em⟩
    · obtain ⟨j, hj, hbj, hbj'⟩ := count_a h hm
      have : j = k := by
        rcases lt_trichotomy j k with l | l | l
        · rcases Nat.lt_or_ge (j + 1) k with l' | l'
          · have := h.mono_b (j + 1) k (by omega) l'; omega
          · have : j + 1 = k := by omega
            rw [this] at hbj'; omega
        · exact l
        · have h1 := hbj (by omega)
          rcases Nat.lt_or_ge (k + 1) j with l' | l'
          · have := h.mono_b (k + 1) j (by omega) l'; omega
          · have : j = k + 1 := by omega
            rw [this] at h1; omega
      rw [show b k + t - k = m by omega, em]
    · exfalso
      rcases Nat.lt_or_ge k m with l | l
      · rcases Nat.lt_or_ge (k + 1) m with l' | l'
        · have := h.mono_b (k + 1) m (by omega) l'; omega
        · have : m = k + 1 := by omega
          rw [this] at em; omega
      · rcases Nat.lt_or_ge m k with l' | l'
        · have := h.mono_b m k hm l'; omega
        · have : m = k := by omega
          rw [this] at em; omega
  have k3 := key 3 (by omega) le_rfl
  have k2 := key 2 (by omega) (by omega)
  refine ⟨b k + 3 - k, by omega, ?_, ?_⟩
  · rw [k3, show b k + 3 - k - 1 = b k + 2 - k by omega, k2]
  · rw [disc_rec' h hk (n := b k + 3 - k) (i := 3) (by omega) k3, e]
    obtain ⟨-, -, hs⟩ := sqrt5_bounds
    unfold r y x
    push_cast
    linear_combination ((1 : ℝ) / 2) * hs

/-- The upper constant `r` is best possible. -/
theorem sharp_upper (h : IsSolution a b) :
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 1 ≤ n ∧ r - ε < n * x - a n := by
  intro ε hε
  obtain ⟨s1, s2, -⟩ := sqrt5_bounds
  have a2 : a 2 = a 1 + 1 := by
    have h1 := h.init
    rcases step h (n := 2) (by omega) with ⟨h2, -⟩ | ⟨k, i, hk, hi, -, e1, e2, hkn, -⟩ <;> omega
  have iter : ∀ t : ℕ, ∃ n, 2 ≤ n ∧ a n = a (n - 1) + 1 ∧
      r - (n * x - a n) = (2 - r) ^ t * (r - ((2 : ℕ) * x - a 2)) := by
    intro t
    induction t with
    | zero => exact ⟨2, le_rfl, a2, by simp⟩
    | succ t ih =>
      obtain ⟨n, hn, e, hd⟩ := ih
      obtain ⟨n', hn', e', hd'⟩ := sup_step h hn e
      exact ⟨n', hn', e', by rw [hd', hd]; ring⟩
  have hc : 0 < r - ((2 : ℕ) * x - a 2) := by linarith [(conjecture_a h 2 (by omega)).2]
  have t0 : (0 : ℝ) < 2 - r := by unfold r y; linarith
  have t1 : 2 - r < 1 := by unfold r y; linarith
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (div_pos hε hc) t1
  obtain ⟨n, hn, -, hd⟩ := iter t
  refine ⟨n, by omega, ?_⟩
  have := (lt_div_iff₀ hc).1 ht
  linarith

end Solution

/-! ### The sequences exist and are unique -/

theorem exists_fresh (l : List ℕ) (s : ℕ) : ∃ m, s ≤ m ∧ m ∉ l := by
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (l.toFinset ∪ Finset.range s)
  simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_range, not_or, not_lt] at hm
  exact ⟨m, hm.2, hm.1⟩

/-- `mex[list, start]` of the OEIS program: the least integer `≥ start` not in `list`. -/
def mex (l : List ℕ) (s : ℕ) : ℕ := Nat.find (exists_fresh l s)

/-- The OEIS program: the lists `(a 1, ..., a (n+1))` and `(b 1, ..., b (n+1))`, newest first. -/
def prog : ℕ → List ℕ × List ℕ
  | 0 => ([1], [4])
  | n + 1 =>
    let p := prog n
    let m := mex (p.1 ++ p.2) (p.1.headD 0)
    (m :: p.1, (5 * (n + 2) - m) :: p.2)

/-- A305847 -/
def A305847 (n : ℕ) : ℕ := (prog (n - 1)).1.headD 0

/-- A305848 -/
def A305848 (n : ℕ) : ℕ := (prog (n - 1)).2.headD 0

theorem mem_prog (n v : ℕ) : (v ∈ (prog n).1 ↔ ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ A305847 i = v) ∧
    (v ∈ (prog n).2 ↔ ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ A305848 i = v) := by
  induction n with
  | zero =>
    constructor
    · constructor
      · intro hv; exact ⟨1, le_rfl, le_rfl, by simpa [prog, A305847, eq_comm] using hv⟩
      · rintro ⟨i, h1, h2, rfl⟩
        obtain rfl : i = 1 := by omega
        simp [prog, A305847]
    · constructor
      · intro hv; exact ⟨1, le_rfl, le_rfl, by simpa [prog, A305848, eq_comm] using hv⟩
      · rintro ⟨i, h1, h2, rfl⟩
        obtain rfl : i = 1 := by omega
        simp [prog, A305848]
  | succ n ih =>
    have ha : (prog (n + 1)).1 = A305847 (n + 2) :: (prog n).1 := by simp [prog, A305847]
    have hb : (prog (n + 1)).2 = A305848 (n + 2) :: (prog n).2 := by simp [prog, A305848]
    rw [ha, hb, List.mem_cons, List.mem_cons, ih.1, ih.2]
    constructor
    · constructor
      · rintro (rfl | ⟨i, h1, h2, h3⟩)
        exacts [⟨n + 2, by omega, by omega, rfl⟩, ⟨i, h1, by omega, h3⟩]
      · rintro ⟨i, h1, h2, h3⟩
        rcases Nat.lt_or_ge i (n + 2) with l | l
        · exact Or.inr ⟨i, h1, by omega, h3⟩
        · obtain rfl : i = n + 2 := by omega
          exact Or.inl h3.symm
    · constructor
      · rintro (rfl | ⟨i, h1, h2, h3⟩)
        exacts [⟨n + 2, by omega, by omega, rfl⟩, ⟨i, h1, by omega, h3⟩]
      · rintro ⟨i, h1, h2, h3⟩
        rcases Nat.lt_or_ge i (n + 2) with l | l
        · exact Or.inr ⟨i, h1, by omega, h3⟩
        · obtain rfl : i = n + 2 := by omega
          exact Or.inl h3.symm

theorem A_one : A305847 1 = 1 := rfl
theorem B_one : A305848 1 = 4 := rfl

theorem B_succ {n : ℕ} (hn : 1 ≤ n) : A305848 (n + 1) = 5 * (n + 1) - A305847 (n + 1) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [A305848, A305847, prog]

/-- The defining property of the greedy step, in terms of the sequences. -/
theorem A_succ {n : ℕ} (hn : 1 ≤ n) :
    A305847 n ≤ A305847 (n + 1) ∧
    (∀ i, 1 ≤ i → i ≤ n → A305847 i ≠ A305847 (n + 1) ∧ A305848 i ≠ A305847 (n + 1)) ∧
    ∀ m, A305847 n ≤ m → m < A305847 (n + 1) →
      ∃ i, 1 ≤ i ∧ i ≤ n ∧ (A305847 i = m ∨ A305848 i = m) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : A305847 (n + 1 + 1) = mex ((prog n).1 ++ (prog n).2) (A305847 (n + 1)) := by
    simp [A305847, prog]
  have sp := Nat.find_spec (exists_fresh ((prog n).1 ++ (prog n).2) (A305847 (n + 1)))
  change A305847 (n + 1) ≤ mex _ _ ∧ mex _ _ ∉ _ at sp
  rw [← e] at sp
  refine ⟨sp.1, fun i h1 h2 => ⟨fun h => sp.2 ?_, fun h => sp.2 ?_⟩, fun m h1 h2 => ?_⟩
  · exact List.mem_append.2 (Or.inl ((mem_prog n _).1.2 ⟨i, h1, h2, h⟩))
  · exact List.mem_append.2 (Or.inr ((mem_prog n _).2.2 ⟨i, h1, h2, h⟩))
  · rw [e] at h2
    have := Nat.find_min _ h2
    have hm : m ∈ (prog n).1 ++ (prog n).2 := by
      by_contra hc; exact this ⟨h1, hc⟩
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨i, a1, a2, a3⟩ := (mem_prog n m).1.1 hm
      exact ⟨i, a1, a2, Or.inl a3⟩
    · obtain ⟨i, a1, a2, a3⟩ := (mem_prog n m).2.1 hm
      exact ⟨i, a1, a2, Or.inr a3⟩

theorem lt_of_step {f : ℕ → ℕ} {N : ℕ} (hf : ∀ m, 1 ≤ m → m < N → f m < f (m + 1)) :
    ∀ i j, 1 ≤ i → i < j → j ≤ N → f i < f j := by
  intro i j hi hij
  induction j, hij using Nat.le_induction with
  | base => intro h; exact hf i hi (by omega)
  | succ j hj ih => intro h; exact (ih (by omega)).trans (hf j (by omega) (by omega))

/-- Consecutive terms of the greedy `a` differ by 1 or 2. -/
theorem gap (n : ℕ) (hn : 1 ≤ n) : A305847 n ≤ 2 * n ∧
    A305847 n < A305847 (n + 1) ∧ A305847 (n + 1) ≤ A305847 n + 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have le2 : A305847 n ≤ 2 * n := by
      rcases Nat.lt_or_ge 1 n with l | l
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have := ih m (by omega) (by omega); omega
      · obtain rfl : n = 1 := by omega
        simp [A_one]
    obtain ⟨h1, h2, h3⟩ := A_succ hn
    have lt : A305847 n < A305847 (n + 1) := lt_of_le_of_ne h1 (h2 n hn le_rfl).1
    refine ⟨le2, lt, ?_⟩
    by_contra hc
    have bstep : ∀ m, 1 ≤ m → m < n → A305848 m + 3 ≤ A305848 (m + 1) := by
      intro m hm hmn
      have := ih m hmn hm
      have h5 := B_succ hm
      rcases Nat.lt_or_ge 1 m with l | l
      · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
        have := B_succ (n := p) (by omega); omega
      · obtain rfl : m = 1 := by omega
        have := A_one; have := B_one; omega
    have amono := lt_of_step (f := A305847) (N := n) fun m hm hmn => (ih m hmn hm).2.1
    have notA : ∀ i, 1 ≤ i → i ≤ n → A305847 i ≤ A305847 n := by
      intro i hi hin
      rcases Nat.lt_or_ge i n with l | l
      · exact (amono i n hi l le_rfl).le
      · rw [show i = n by omega]
    have bgap : ∀ i j, 1 ≤ i → i < j → j ≤ n → A305848 i + 3 ≤ A305848 j := by
      intro i j hi hij hjn
      have bm := lt_of_step (f := A305848) (N := n) fun m hm hmn => by have := bstep m hm hmn; omega
      have := bstep i hi (by omega)
      rcases Nat.lt_or_ge (i + 1) j with l | l
      · have := bm (i + 1) j (by omega) l hjn; omega
      · rw [show j = i + 1 by omega]; exact this
    obtain ⟨i, i1, i2, hi⟩ := h3 (A305847 n + 1) (by omega) (by omega)
    obtain ⟨j, j1, j2, hj⟩ := h3 (A305847 n + 2) (by omega) (by omega)
    have := notA i i1 i2
    have := notA j j1 j2
    rcases lt_trichotomy i j with l | l | l
    · have := bgap i j i1 l j2; omega
    · subst l; omega
    · have := bgap j i j1 l i2; omega

theorem AB_sum (n : ℕ) (hn : 1 ≤ n) : A305847 n + A305848 n = 5 * n := by
  rcases Nat.lt_or_ge 1 n with l | l
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := B_succ (n := m) (by omega)
    have := (gap (m + 1) hn).1
    omega
  · obtain rfl : n = 1 := by omega
    rfl

/-- The sequences produced by the OEIS program solve the equation, so nothing above is vacuous. -/
theorem isSolution : IsSolution A305847 A305848 := by
  have ma : ∀ i j, 1 ≤ i → i < j → A305847 i < A305847 j := fun i j hi hij =>
    lt_of_step (N := j) (fun m hm _ => (gap m hm).2.1) i j hi hij le_rfl
  have mb : ∀ i j, 1 ≤ i → i < j → A305848 i < A305848 j := fun i j hi hij =>
    lt_of_step (N := j) (fun m hm _ => by
      have := gap m hm; have := AB_sum m hm; have := AB_sum (m + 1) (by omega); omega)
      i j hi hij le_rfl
  refine ⟨A_one, AB_sum, ma, mb, fun n hn => ?_, fun m hm => ?_, fun i j hi hj he => ?_⟩
  · have := gap n hn; have := AB_sum n hn; omega
  · have big : ∀ n, 1 ≤ n → n ≤ A305847 n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp [A_one]
      | succ n hn ih => have := (gap n hn).2.1; omega
    have low : ∀ n, 1 ≤ n → m < A305847 n →
        (∃ i, 1 ≤ i ∧ A305847 i = m) ∨ (∃ i, 1 ≤ i ∧ A305848 i = m) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => intro h; rw [A_one] at h; omega
      | succ n hn ih =>
        intro h
        rcases Nat.lt_or_ge m (A305847 n) with l | l
        · exact ih l
        · obtain ⟨i, i1, -, hi | hi⟩ := (A_succ hn).2.2 m l h
          exacts [Or.inl ⟨i, i1, hi⟩, Or.inr ⟨i, i1, hi⟩]
    exact low (m + 1) (by omega) (by have := big (m + 1) (by omega); omega)
  · rcases Nat.lt_or_ge j i with l | l
    · obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
      exact ((A_succ (n := p) (by omega)).2.1 j hj (by omega)).2 he.symm
    · have h1 := gap j hj
      have h2 := AB_sum j hj
      rcases Nat.lt_or_ge i j with l' | l'
      · have := ma i j hi l'; omega
      · rw [show i = j by omega] at he; omega

theorem unique {a b : ℕ → ℕ} (h : IsSolution a b) :
    ∀ n, 1 ≤ n → a n = A305847 n ∧ b n = A305848 n := by
  have aux : ∀ {a b a' b' : ℕ → ℕ}, IsSolution a b → IsSolution a' b' → ∀ n, 1 ≤ n →
      (∀ i, 1 ≤ i → i ≤ n → a i = a' i ∧ b i = b' i) → ¬ a' (n + 1) < a (n + 1) := by
    intro a b a' b' h h' n hn ih hlt
    have h1 := h'.mono_a n (n + 1) hn (by omega)
    rw [← (ih n hn le_rfl).1] at h1
    rcases h.cover (a' (n + 1)) (by omega) with ⟨j, hj, e⟩ | ⟨j, hj, e⟩
    · rcases Nat.lt_or_ge n j with l | l
      · rcases Nat.lt_or_ge (n + 1) j with l' | l'
        · have := h.mono_a (n + 1) j (by omega) l'; omega
        · rw [show j = n + 1 by omega] at e; omega
      · rcases Nat.lt_or_ge j n with l' | l'
        · have := h.mono_a j n hj l'; omega
        · rw [show j = n by omega] at e; omega
    · rcases Nat.lt_or_ge n j with l | l
      · have h2 := a_le h (n := n + 1) (by omega)
        have h3 := h.eqn (n + 1) (by omega)
        rcases Nat.lt_or_ge (n + 1) j with l' | l'
        · have := h.mono_b (n + 1) j (by omega) l'; omega
        · rw [show j = n + 1 by omega] at e; omega
      · exact h'.disj (n + 1) j (by omega) hj (by rw [← (ih j hj l).2, e])
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have s := h.eqn n hn
    have s' := isSolution.eqn n hn
    rcases Nat.lt_or_ge 1 n with l | l
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have ih' : ∀ i, 1 ≤ i → i ≤ m → a i = A305847 i ∧ b i = A305848 i :=
        fun i hi him => ih i (by omega) hi
      have u := aux h isSolution m (by omega) ih'
      have v := aux isSolution h m (by omega)
        fun i hi him => ⟨(ih' i hi him).1.symm, (ih' i hi him).2.symm⟩
      omega
    · obtain rfl : n = 1 := by omega
      have := h.init; have := A_one; omega

/-- Main statement for the OEIS sequences themselves. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → 2 - r ≤ n * x - A305847 n ∧ n * x - A305847 n < r) ∧
    (∀ n : ℕ, 1 ≤ n → 2 - r ≤ A305848 n - n * y ∧ A305848 n - n * y < r ∧
      (2 ≤ n → 2 - r < A305848 n - n * y)) ∧
    ¬ ∀ n : ℕ, 1 ≤ n → 2 - r < A305848 n - n * y ∧ A305848 n - n * y < r :=
  ⟨conjecture_a isSolution, conjecture_b_corrected isSolution, conjecture_b_printed_false isSolution⟩

end CompEqSum5n

#print axioms CompEqSum5n.main
#print axioms CompEqSum5n.unique
#print axioms CompEqSum5n.sharp_lower
#print axioms CompEqSum5n.sharp_upper
#print axioms CompEqSum5n.r_eq_goldenRatio
