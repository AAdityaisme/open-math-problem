-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-!
# Ghosts, first instance: one sequence, one local statement, one statement with a ghost

OEIS A077477 is the greedy set of positive integers with "if `a` is a member then `2a+1` and
`3a+1` are not".  Its membership recursion is `Rule`: `y` is a member iff neither `(y-1)/2`
(for odd `y`) nor `(y-1)/3` (for `y ≡ 1 mod 3`) is a member.

A statement `Φ μ n` about a labelling `μ : ℕ → Bool` is `Local K` when, for all large `n`, it holds
for EVERY labelling that obeys the recursion at all `y > n / K`, whatever the labelling does
below.  This is what a finite unfolding of the recursion followed by a case split on residues
can establish, and nothing else can be established that way.

* `gapS_local`: "consecutive members differ by at most 4" (OEIS A325496) is local, with `K = 1`.
* `gapC_not_local`: "consecutive non-members differ by 1, 2, 3, 4 or 6" (OEIS A325497, open) is
  not local for any `K`.  The witness is `chi8`, the same recursion with the single value at 8
  changed: it has a run of six members after the non-member `27 * 4 ^ j - 7`, for every `j ≥ 2`.
* `chi_val`: the lemma the ghost points to.  For the true sequence, a member test on the class
  `5 mod 6` is a parity of a 2-adic valuation: `3k * 2 ^ i - 1` (k odd) is a member iff `i` is even.
-/

namespace Ghost

/-- The membership recursion of A077477 at `y`. -/
def Rule (μ : ℕ → Bool) (y : ℕ) : Prop :=
  μ y = !((decide (y % 2 = 1) && μ ((y - 1) / 2)) || (decide (y % 3 = 1) && μ ((y - 1) / 3)))

/-- `Φ` is local at scale `K`: for large `n` it holds for every labelling obeying the recursion
at all `y > n / K`. -/
def Local (K : ℕ) (Φ : (ℕ → Bool) → ℕ → Prop) : Prop :=
  ∃ N, ∀ n, N ≤ n → ∀ μ : ℕ → Bool, (∀ y, n < K * y → Rule μ y) → Φ μ n

/-- A325496 at `n`: a member is followed by another member within 4. -/
def GapS (μ : ℕ → Bool) (n : ℕ) : Prop :=
  μ n = true → ∃ d, 1 ≤ d ∧ d ≤ 4 ∧ μ (n + d) = true

/-- A325497 at `n`: after a non-member, the next non-member is at distance 1, 2, 3, 4 or 6. -/
def GapC (μ : ℕ → Bool) (n : ℕ) : Prop :=
  μ n = false → ∃ d, (d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) ∧ μ (n + d) = false ∧
    ∀ e, 1 ≤ e → e < d → μ (n + e) = true

/-- A labelling that obeys the recursion above some bound and breaks `Φ` infinitely often
rules out locality at every scale. -/
theorem not_local_of_seed {Φ : (ℕ → Bool) → ℕ → Prop} (μ : ℕ → Bool) (B : ℕ)
    (hrule : ∀ y, B < y → Rule μ y) (hbad : ∀ N, ∃ n, N ≤ n ∧ ¬ Φ μ n) :
    ∀ K, ¬ Local K Φ := by
  rintro K ⟨N, hN⟩
  obtain ⟨n, hn, hφ⟩ := hbad (N + K * B)
  refine hφ (hN n (by omega) μ ?_)
  intro y hy
  apply hrule
  by_contra hle
  have : K * y ≤ K * B := Nat.mul_le_mul_left K (by omega)
  omega

section rule
variable {μ : ℕ → Bool} {x : ℕ} (hr : ∀ y, 2 ≤ y → y ≠ x → Rule μ y)
include hr

theorem leaf (y : ℕ) (h2 : 2 ≤ y) (hx : y ≠ x) (he : y % 2 = 0) (h3 : y % 3 ≠ 1) :
    μ y = true := by
  have h := hr y h2 hx
  unfold Rule at h
  rw [h]; simp [he, h3]

theorem onlyA (y : ℕ) (h2 : 2 ≤ y) (hx : y ≠ x) (ho : y % 2 = 1) (h3 : y % 3 ≠ 1) :
    μ y = !μ ((y - 1) / 2) := by
  have h := hr y h2 hx
  unfold Rule at h
  rw [h]; simp [ho, h3]

theorem onlyB (y : ℕ) (h2 : 2 ≤ y) (hx : y ≠ x) (he : y % 2 = 0) (h3 : y % 3 = 1) :
    μ y = !μ ((y - 1) / 3) := by
  have h := hr y h2 hx
  unfold Rule at h
  rw [h]; simp [he, h3]

theorem both (y : ℕ) (h2 : 2 ≤ y) (hx : y ≠ x) (ho : y % 2 = 1) (h3 : y % 3 = 1) :
    μ y = !(μ ((y - 1) / 2) || μ ((y - 1) / 3)) := by
  have h := hr y h2 hx
  unfold Rule at h
  rw [h]; simp [ho, h3]

/-- One step up a chain: for `3 ∣ t`, the number `2t - 1` has the single preimage `t - 1`. -/
theorem flip (hx : x % 2 = 0) (t : ℕ) (h3 : t % 3 = 0) (ht : 1 ≤ t) :
    μ (2 * t - 1) = !μ (t - 1) := by
  rw [onlyA hr (2 * t - 1) (by omega) (by omega) (by omega) (by omega)]
  congr 2
  omega

/-- A chain: for `3 ∣ m` the label of `m * 2 ^ i - 1` only depends on the parity of `i` and on
the label at the bottom of the chain, `m - 1`. -/
theorem chain (hx : x % 2 = 0) (m : ℕ) (hm : m % 3 = 0) (hm1 : 1 ≤ m) (i : ℕ) :
    μ (m * 2 ^ (2 * i) - 1) = μ (m - 1) ∧ μ (m * 2 ^ (2 * i + 1) - 1) = !μ (m - 1) := by
  induction i with
  | zero =>
    refine ⟨by simp, ?_⟩
    have := flip hr hx m hm hm1
    simpa [Nat.mul_comm] using this
  | succ i ih =>
    have hpos : 1 ≤ m * 2 ^ (2 * i + 1) := Nat.mul_pos hm1 (by positivity)
    have h3 : (m * 2 ^ (2 * i + 1)) % 3 = 0 := by simp [Nat.mul_mod, hm]
    have e1 : m * 2 ^ (2 * (i + 1)) = 2 * (m * 2 ^ (2 * i + 1)) := by ring
    have s1 : μ (m * 2 ^ (2 * (i + 1)) - 1) = μ (m - 1) := by
      rw [e1, flip hr hx _ h3 hpos, ih.2]; simp
    have hpos' : 1 ≤ m * 2 ^ (2 * (i + 1)) := Nat.mul_pos hm1 (by positivity)
    have h3' : (m * 2 ^ (2 * (i + 1))) % 3 = 0 := by simp [Nat.mul_mod, hm]
    have e2 : m * 2 ^ (2 * (i + 1) + 1) = 2 * (m * 2 ^ (2 * (i + 1))) := by ring
    exact ⟨s1, by rw [e2, flip hr hx _ h3' hpos', s1]⟩

end rule

/-! ## The local statement -/

/-- Numbers `≡ 0, 2 (mod 6)` have no preimage, so the recursion makes them members. -/
theorem free_of_rule {μ : ℕ → Bool} {y : ℕ} (h : Rule μ y) (hy : y % 6 = 0 ∨ y % 6 = 2) :
    μ y = true := by
  unfold Rule at h
  have he : y % 2 = 0 := by omega
  have h3 : y % 3 ≠ 1 := by omega
  rw [h]; simp [he, h3]

/-- A325496 is local: it follows from the recursion at the four numbers after `n` alone. -/
theorem gapS_local : Local 1 GapS := by
  refine ⟨0, fun n _ μ hμ _ => ?_⟩
  have key : ∃ d, 1 ≤ d ∧ d ≤ 4 ∧ ((n + d) % 6 = 0 ∨ (n + d) % 6 = 2) := by
    have h6 : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
    interval_cases h : n % 6
    · exact ⟨2, by omega, by omega, by omega⟩
    · exact ⟨1, by omega, by omega, by omega⟩
    · exact ⟨4, by omega, by omega, by omega⟩
    · exact ⟨3, by omega, by omega, by omega⟩
    · exact ⟨2, by omega, by omega, by omega⟩
    · exact ⟨1, by omega, by omega, by omega⟩
  obtain ⟨d, h1, h4, hd⟩ := key
  exact ⟨d, h1, h4, free_of_rule (hμ (n + d) (by omega)) hd⟩

/-! ## The true sequence and the lemma the ghost points to -/

/-- Characteristic function of A077477. -/
def chi (n : ℕ) : Bool :=
  if h2 : n < 2 then decide (n = 1)
  else !((decide (n % 2 = 1) && chi ((n - 1) / 2)) || (decide (n % 3 = 1) && chi ((n - 1) / 3)))
termination_by n
decreasing_by all_goals omega

theorem chi_rule (y : ℕ) (h2 : 2 ≤ y) : Rule chi y := by
  unfold Rule
  conv_lhs => rw [chi]
  simp [show ¬ y < 2 by omega]

/-- For odd `k`, the number `3k * 2 ^ i - 1` is a member of A077477 iff `i` is even. -/
theorem chi_val (m : ℕ) (hm : m % 6 = 3) (i : ℕ) :
    chi (m * 2 ^ (2 * i) - 1) = true ∧ chi (m * 2 ^ (2 * i + 1) - 1) = false := by
  have hr : ∀ y, 2 ≤ y → y ≠ 0 → Rule chi y := fun y h2 _ => chi_rule y h2
  have hb : chi (m - 1) = true := leaf hr (m - 1) (by omega) (by omega) (by omega) (by omega)
  have := chain hr (by norm_num) m (by omega) (by omega) i
  rw [hb] at this
  simpa using this

/-! ## The ghost: the same recursion with the value at 8 changed -/

/-- A077477's recursion with one value corrupted: 8 is declared a non-member. -/
def chi8 (n : ℕ) : Bool :=
  if h8 : n = 8 then false
  else if h2 : n < 2 then decide (n = 1)
  else !((decide (n % 2 = 1) && chi8 ((n - 1) / 2)) || (decide (n % 3 = 1) && chi8 ((n - 1) / 3)))
termination_by n
decreasing_by all_goals omega

theorem chi8_rule (y : ℕ) (h2 : 2 ≤ y) (h8 : y ≠ 8) : Rule chi8 y := by
  unfold Rule
  conv_lhs => rw [chi8]
  simp [h8, show ¬ y < 2 by omega]

theorem chi8_eight : chi8 8 = false := by rw [chi8]; simp

/-- The window of `chi8` at `n = 108 q - 7`, `q = 4 ^ i`, `i ≥ 1`: a non-member followed by six
members. -/
theorem chi8_window (i : ℕ) (hi : 1 ≤ i) :
    chi8 (108 * 2 ^ (2 * i) - 7) = false ∧ chi8 (108 * 2 ^ (2 * i) - 6) = true ∧
    chi8 (108 * 2 ^ (2 * i) - 5) = true ∧ chi8 (108 * 2 ^ (2 * i) - 4) = true ∧
    chi8 (108 * 2 ^ (2 * i) - 3) = true ∧ chi8 (108 * 2 ^ (2 * i) - 2) = true ∧
    chi8 (108 * 2 ^ (2 * i) - 1) = true := by
  have hr : ∀ y, 2 ≤ y → y ≠ 8 → Rule chi8 y := chi8_rule
  have hx : 8 % 2 = 0 := by norm_num
  have b2 : chi8 (3 - 1) = true := leaf hr 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b26 : chi8 (27 - 1) = true :=
    leaf hr 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 : chi8 (9 - 1) = false := chi8_eight
  have c3 := chain hr hx 3 (by norm_num) (by norm_num) (i + 1)
  have c9 := chain hr hx 9 (by norm_num) (by norm_num) i
  have c9' := chain hr hx 9 (by norm_num) (by norm_num) (i + 1)
  have c27 := chain hr hx 27 (by norm_num) (by norm_num) (i + 1)
  rw [b2] at c3; rw [b8] at c9 c9'; rw [b26] at c27
  obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ (2 * i) := ⟨_, rfl⟩
  have hq4 : 4 ≤ q := by
    rw [hq]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * i) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hqe : q % 2 = 0 := by
    rw [hq, show 2 * i = (2 * i - 1) + 1 by omega, pow_succ]; omega
  have p1 : 2 ^ (2 * i + 1) = 2 * q := by rw [pow_succ, hq]; ring
  have p2 : 2 ^ (2 * (i + 1)) = 4 * q := by rw [show 2 * (i + 1) = 2 * i + 2 by ring, pow_add, hq]; ring
  rw [← hq]
  rw [p2] at c3 c9' c27
  rw [← hq] at c9
  rw [p1] at c9
  -- the chain values that the window uses
  have v9 : chi8 (9 * q - 1) = false := c9.1
  have v18 : chi8 (18 * q - 1) = true := by
    have := c9.2; rw [show 9 * (2 * q) = 18 * q by ring] at this; simpa using this
  have v36 : chi8 (36 * q - 1) = false := by
    have := c9'.1; rw [show 9 * (4 * q) = 36 * q by ring] at this; exact this
  have v12 : chi8 (12 * q - 1) = true := by
    have := c3.1; rw [show 3 * (4 * q) = 12 * q by ring] at this; exact this
  have v108 : chi8 (108 * q - 1) = true := by
    have := c27.1; rw [show 27 * (4 * q) = 108 * q by ring] at this; exact this
  -- window position 0
  have w0 : chi8 (108 * q - 7) = false := by
    rw [onlyA hr (108 * q - 7) (by omega) (by omega) (by omega) (by omega),
      show (108 * q - 7 - 1) / 2 = 54 * q - 4 by omega,
      leaf hr (54 * q - 4) (by omega) (by omega) (by omega) (by omega)]
    rfl
  have w1 : chi8 (108 * q - 6) = true :=
    leaf hr (108 * q - 6) (by omega) (by omega) (by omega) (by omega)
  have a2 : chi8 (27 * q - 2) = true := by
    rw [onlyB hr (27 * q - 2) (by omega) (by omega) (by omega) (by omega),
      show (27 * q - 2 - 1) / 3 = 9 * q - 1 by omega, v9]
    rfl
  have a1 : chi8 (54 * q - 3) = false := by
    rw [onlyA hr (54 * q - 3) (by omega) (by omega) (by omega) (by omega),
      show (54 * q - 3 - 1) / 2 = 27 * q - 2 by omega, a2]
    rfl
  have b1 : chi8 (36 * q - 2) = false := by
    rw [onlyB hr (36 * q - 2) (by omega) (by omega) (by omega) (by omega),
      show (36 * q - 2 - 1) / 3 = 12 * q - 1 by omega, v12]
    rfl
  have w2 : chi8 (108 * q - 5) = true := by
    rw [both hr (108 * q - 5) (by omega) (by omega) (by omega) (by omega),
      show (108 * q - 5 - 1) / 2 = 54 * q - 3 by omega,
      show (108 * q - 5 - 1) / 3 = 36 * q - 2 by omega, a1, b1]
    rfl
  have w3 : chi8 (108 * q - 4) = true :=
    leaf hr (108 * q - 4) (by omega) (by omega) (by omega) (by omega)
  have d1 : chi8 (54 * q - 2) = false := by
    rw [onlyB hr (54 * q - 2) (by omega) (by omega) (by omega) (by omega),
      show (54 * q - 2 - 1) / 3 = 18 * q - 1 by omega, v18]
    rfl
  have w4 : chi8 (108 * q - 3) = true := by
    rw [onlyA hr (108 * q - 3) (by omega) (by omega) (by omega) (by omega),
      show (108 * q - 3 - 1) / 2 = 54 * q - 2 by omega, d1]
    rfl
  have w5 : chi8 (108 * q - 2) = true := by
    rw [onlyB hr (108 * q - 2) (by omega) (by omega) (by omega) (by omega),
      show (108 * q - 2 - 1) / 3 = 36 * q - 1 by omega, v36]
    rfl
  exact ⟨w0, w1, w2, w3, w4, w5, v108⟩

/-- `chi8` breaks A325497 at `n = 108 * 4 ^ i - 7 = 27 * 4 ^ (i + 1) - 7` for every `i ≥ 1`. -/
theorem chi8_bad (i : ℕ) (hi : 1 ≤ i) : ¬ GapC chi8 (108 * 2 ^ (2 * i) - 7) := by
  obtain ⟨w0, w1, w2, w3, w4, _, w6⟩ := chi8_window i hi
  have hq4 : 4 ≤ 2 ^ (2 * i) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * i) := Nat.pow_le_pow_right (by norm_num) (by omega)
  intro h
  obtain ⟨d, hd, hf, _⟩ := h w0
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · rw [show 108 * 2 ^ (2 * i) - 7 + 1 = 108 * 2 ^ (2 * i) - 6 by omega, w1] at hf; cases hf
  · rw [show 108 * 2 ^ (2 * i) - 7 + 2 = 108 * 2 ^ (2 * i) - 5 by omega, w2] at hf; cases hf
  · rw [show 108 * 2 ^ (2 * i) - 7 + 3 = 108 * 2 ^ (2 * i) - 4 by omega, w3] at hf; cases hf
  · rw [show 108 * 2 ^ (2 * i) - 7 + 4 = 108 * 2 ^ (2 * i) - 3 by omega, w4] at hf; cases hf
  · rw [show 108 * 2 ^ (2 * i) - 7 + 6 = 108 * 2 ^ (2 * i) - 1 by omega, w6] at hf; cases hf

/-- A325497 is not local at any scale: no bounded unfolding of the recursion, with any case split
on residues, proves it, because every such argument also applies to `chi8`, for which it is
false infinitely often. -/
theorem gapC_not_local : ∀ K, ¬ Local K GapC := by
  apply not_local_of_seed chi8 8 (fun y hy => chi8_rule y (by omega) (by omega))
  intro N
  refine ⟨108 * 2 ^ (2 * (N + 1)) - 7, ?_, chi8_bad (N + 1) (by omega)⟩
  have : 2 * (N + 1) < 2 ^ (2 * (N + 1)) := Nat.lt_two_pow_self
  omega

end Ghost

#print axioms Ghost.gapS_local
#print axioms Ghost.gapC_not_local
#print axioms Ghost.chi_val
