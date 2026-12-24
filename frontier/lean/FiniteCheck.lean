-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mathlib

/-! # The finite-check principle for linear representations

A *linear representation* of a function `f : List σ → K` (a "recognizable series", a weighted
automaton) is a finite-dimensional space `V`, a start vector `v`, one linear map `M a` per letter
`a : σ`, and a linear functional `φ`, with `f w = φ (run M w v)`.

Main results (all for an arbitrary field `K` and alphabet `σ`):

* `LinRep.eq_zero_of_short`: if `φ (run M w v) = 0` for every word `w` shorter than `dim V`,
  then it is `0` for every word.
* `LinRep.eq_of_short`: two representations of dimensions `m` and `n` that agree on all words
  shorter than `m + n` agree on all words (Schützenberger 1961; the bound is the one in
  Tzeng 1992 for probabilistic automata).
* `LinRep.pow_eq_of_short`: the one-letter case. Two sequences `k ↦ φ (A^k v)` and
  `k ↦ ψ (B^k w)` that agree for `k < m + n` are equal. This is the statement behind every
  "conjectured linear recurrence / rational generating function / closed form" for a sequence
  counted by a transfer matrix.
* `LinRep.matrix_pow_eq_of_short`: the same for matrices, in the form a transfer-matrix count
  is usually written: `u ⬝ᵥ (A ^ k) *ᵥ v`.
-/

namespace LinRep

variable {K : Type*} [Field K] {σ : Type*} {V : Type*} [AddCommGroup V] [Module K V]

/-- Run the word `w` (first letter applied first) from the vector `v`. -/
def run (M : σ → V →ₗ[K] V) : List σ → V → V
  | [], v => v
  | a :: w, v => run M w (M a v)

@[simp] lemma run_nil (M : σ → V →ₗ[K] V) (v : V) : run M [] v = v := rfl

@[simp] lemma run_cons (M : σ → V →ₗ[K] V) (a : σ) (w : List σ) (v : V) :
    run M (a :: w) v = run M w (M a v) := rfl

lemma run_append (M : σ → V →ₗ[K] V) (w₁ w₂ : List σ) (v : V) :
    run M (w₁ ++ w₂) v = run M w₂ (run M w₁ v) := by
  induction w₁ generalizing v with
  | nil => rfl
  | cons a w ih => simp [ih]

lemma run_concat (M : σ → V →ₗ[K] V) (w : List σ) (a : σ) (v : V) :
    run M (w ++ [a]) v = M a (run M w v) := by
  rw [run_append]; rfl

/-- The span of everything reachable from `v` by words of length at most `k`. -/
def reach (M : σ → V →ₗ[K] V) (v : V) (k : ℕ) : Submodule K V :=
  Submodule.span K {x | ∃ w : List σ, w.length ≤ k ∧ run M w v = x}

lemma reach_mono (M : σ → V →ₗ[K] V) (v : V) {j k : ℕ} (h : j ≤ k) :
    reach M v j ≤ reach M v k := by
  apply Submodule.span_mono
  rintro x ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans h, rfl⟩

lemma run_mem_reach (M : σ → V →ₗ[K] V) (v : V) (w : List σ) :
    run M w v ∈ reach M v w.length :=
  Submodule.subset_span ⟨w, le_rfl, rfl⟩

/-- One more letter maps `reach k` into `reach (k+1)`. -/
lemma map_reach_le (M : σ → V →ₗ[K] V) (v : V) (k : ℕ) (a : σ) :
    (reach M v k).map (M a) ≤ reach M v (k + 1) := by
  rw [reach, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, ⟨w, hw, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨w ++ [a], ?_, run_concat M w a v⟩
  simp; omega

/-- If the reachable space stops growing at step `k`, it is closed under every letter. -/
lemma map_reach_le_of_stable (M : σ → V →ₗ[K] V) (v : V) (k : ℕ)
    (h : reach M v (k + 1) = reach M v k) (a : σ) :
    (reach M v k).map (M a) ≤ reach M v k :=
  h ▸ map_reach_le M v k a

/-- Once stable, every reachable vector is already in `reach k`. -/
lemma run_mem_of_stable (M : σ → V →ₗ[K] V) (v : V) (k : ℕ)
    (h : reach M v (k + 1) = reach M v k) (w : List σ) : run M w v ∈ reach M v k := by
  induction w using List.reverseRecOn with
  | nil => exact reach_mono M v (Nat.zero_le k) (run_mem_reach M v [])
  | append_singleton w a ih =>
    rw [run_concat]
    exact map_reach_le_of_stable M v k h a (Submodule.mem_map_of_mem ih)

variable [FiniteDimensional K V]

/-- Either the reachable space has stabilised by step `k`, or its dimension is at least `k+1`
(assuming `v ≠ 0`). -/
lemma stable_or_finrank (M : σ → V →ₗ[K] V) (v : V) (hv : v ≠ 0) (k : ℕ) :
    (∃ j ≤ k, reach M v (j + 1) = reach M v j) ∨ k + 1 ≤ Module.finrank K (reach M v k) := by
  induction k with
  | zero =>
    by_cases h : reach M v 1 = reach M v 0
    · exact Or.inl ⟨0, le_rfl, h⟩
    · right
      have hmem : v ∈ reach M v 0 := run_mem_reach M v []
      have : 0 < Module.finrank K (reach M v 0) := by
        apply Module.finrank_pos_iff_exists_ne_zero.mpr
        exact ⟨⟨v, hmem⟩, fun h0 => hv (congrArg Subtype.val h0)⟩
      omega
  | succ k ih =>
    rcases ih with ⟨j, hj, hst⟩ | hk
    · exact Or.inl ⟨j, hj.trans (Nat.le_succ k), hst⟩
    · by_cases h : reach M v (k + 1 + 1) = reach M v (k + 1)
      · exact Or.inl ⟨k + 1, le_rfl, h⟩
      · by_cases h' : reach M v (k + 1) = reach M v k
        · exact Or.inl ⟨k, Nat.le_succ k, h'⟩
        · right
          have hlt : reach M v k < reach M v (k + 1) :=
            lt_of_le_of_ne (reach_mono M v (Nat.le_succ k)) (Ne.symm h')
          have := Submodule.finrank_lt_finrank_of_lt hlt
          omega

/-- **Finite-check principle.** A linear functional that vanishes on everything reachable by
words shorter than `dim V` vanishes on everything reachable. -/
theorem eq_zero_of_short (M : σ → V →ₗ[K] V) (v : V) (φ : V →ₗ[K] K)
    (h : ∀ w : List σ, w.length < Module.finrank K V → φ (run M w v) = 0) :
    ∀ w : List σ, φ (run M w v) = 0 := by
  intro w
  by_cases hv : v = 0
  · have : ∀ u : List σ, run M u (0 : V) = 0 := by
      intro u
      induction u with
      | nil => rfl
      | cons a u ih => simp [ih]
    rw [hv, this, map_zero]
  set n := Module.finrank K V with hn
  have hnpos : 0 < n := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v, hv⟩
  -- φ vanishes on reach (n-1)
  have hker : reach M v (n - 1) ≤ LinearMap.ker φ := by
    apply Submodule.span_le.mpr
    rintro x ⟨u, hu, rfl⟩
    exact h u (by omega)
  have key : run M w v ∈ reach M v (n - 1) := by
    rcases stable_or_finrank M v hv (n - 1) with ⟨j, hj, hst⟩ | hfull
    · exact reach_mono M v hj (run_mem_of_stable M v j hst w)
    · have htop : reach M v (n - 1) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have := Submodule.finrank_le (reach M v (n - 1))
        omega
      rw [htop]; exact Submodule.mem_top
  exact hker key

/-- **Equality of two linear representations is a finite check.** If two representations, of
dimensions `m` and `n`, give the same value on every word shorter than `m + n`, they give the
same value on every word. -/
theorem eq_of_short {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (M : σ → V →ₗ[K] V) (v : V) (φ : V →ₗ[K] K)
    (N : σ → W →ₗ[K] W) (w₀ : W) (ψ : W →ₗ[K] K)
    (h : ∀ w : List σ, w.length < Module.finrank K V + Module.finrank K W →
      φ (run M w v) = ψ (run N w w₀)) :
    ∀ w : List σ, φ (run M w v) = ψ (run N w w₀) := by
  have hrun : ∀ (w : List σ) (x : V) (y : W),
      run (fun a => (M a).prodMap (N a)) w (x, y) = (run M w x, run N w y) := by
    intro w
    induction w with
    | nil => intro x y; rfl
    | cons a w ih => intro x y; simp [ih]
  have := eq_zero_of_short (fun a => (M a).prodMap (N a)) (v, w₀)
    (φ.coprod (-ψ)) (by
      intro w hw
      rw [Module.finrank_prod] at hw
      rw [hrun, LinearMap.coprod_apply, LinearMap.neg_apply, h w hw]
      ring)
  intro w
  have h2 := this w
  rw [hrun, LinearMap.coprod_apply, LinearMap.neg_apply] at h2
  linear_combination h2

lemma run_const {U : Type*} [AddCommGroup U] [Module K U] (C : U →ₗ[K] U) (w : List Unit)
    (x : U) : run (fun _ : Unit => C) w x = (C ^ w.length) x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [run_cons, ih, List.length_cons, pow_succ, Module.End.mul_apply]

/-- The one-letter case: sequences `k ↦ φ (A^k v)`. -/
theorem pow_eq_of_short {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (A : V →ₗ[K] V) (v : V) (φ : V →ₗ[K] K) (B : W →ₗ[K] W) (w₀ : W) (ψ : W →ₗ[K] K)
    (h : ∀ k < Module.finrank K V + Module.finrank K W, φ ((A ^ k) v) = ψ ((B ^ k) w₀)) :
    ∀ k, φ ((A ^ k) v) = ψ ((B ^ k) w₀) := by
  intro k
  have := eq_of_short (σ := Unit) (fun _ => A) v φ (fun _ => B) w₀ ψ (by
    intro w hw
    rw [run_const, run_const]
    exact h _ hw) (List.replicate k ())
  rw [run_const, run_const, List.length_replicate] at this
  exact this

/-- One-letter finite check: `φ (A^k v) = 0` for `k < dim V` implies it for all `k`. -/
theorem pow_eq_zero_of_short (A : V →ₗ[K] V) (v : V) (φ : V →ₗ[K] K)
    (h : ∀ k < Module.finrank K V, φ ((A ^ k) v) = 0) : ∀ k, φ ((A ^ k) v) = 0 := by
  intro k
  have := eq_zero_of_short (σ := Unit) (fun _ => A) v φ (by
    intro w hw
    rw [run_const]
    exact h _ hw) (List.replicate k ())
  rw [run_const, List.length_replicate] at this
  exact this

/-- `x ↦ u ⬝ᵥ x` as a linear functional. -/
def dotL {m : ℕ} (u : Fin m → K) : (Fin m → K) →ₗ[K] K where
  toFun x := u ⬝ᵥ x
  map_add' x y := dotProduct_add u x y
  map_smul' c x := by simp [dotProduct_smul]

lemma toLin'_pow_apply {d : ℕ} (C : Matrix (Fin d) (Fin d) K) (x : Fin d → K) (k : ℕ) :
    ((Matrix.toLin' C) ^ k) x = (C ^ k).mulVec x := by
  rw [← Matrix.toLin'_pow, Matrix.toLin'_apply]

/-- The matrix form: two transfer-matrix sequences `k ↦ u ⬝ᵥ (A^k *ᵥ v)` of sizes `m` and `n`
that agree for `k < m + n` are equal. -/
theorem matrix_pow_eq_of_short {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (u v : Fin m → K)
    (B : Matrix (Fin n) (Fin n) K) (u' v' : Fin n → K)
    (h : ∀ k < m + n, u ⬝ᵥ (A ^ k).mulVec v = u' ⬝ᵥ (B ^ k).mulVec v') :
    ∀ k, u ⬝ᵥ (A ^ k).mulVec v = u' ⬝ᵥ (B ^ k).mulVec v' := by
  have := pow_eq_of_short (Matrix.toLin' A) v (dotL u) (Matrix.toLin' B) v' (dotL u') (by
    intro k hk
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hk
    rw [toLin'_pow_apply, toLin'_pow_apply]
    exact h k hk)
  intro k
  have h2 := this k
  rw [toLin'_pow_apply, toLin'_pow_apply] at h2
  exact h2

end LinRep

/-! ## Counting the words of a regular language

For a DFA `M` with state type `σ`, the number of accepted words of length `n` is
`e_start ⬝ (B^n χ)`, where `B` acts on `σ → ℚ` by `(B f) s = ∑ a, f (step s a)` and `χ` is the
indicator of the accepting states. So it is a one-letter linear representation of dimension
`card σ`, and the finite-check principle applies:

* `DFACount.recurrence_of_short`: a linear recurrence with constant coefficients that the
  counting sequence satisfies for `card σ` consecutive `n` holds for every `n`.
* `DFACount.count_eq_of_short`: two DFAs with `m` and `n` states that accept the same number of
  words of each length below `m + n` accept the same number of words of every length.
-/

namespace DFACount

open Classical in
/-- The number of words of length `n` that `M` accepts starting from state `s`. -/
noncomputable def count {α σ : Type*} [Fintype α] (M : DFA α σ) (n : ℕ) (s : σ) : ℕ :=
  ((Finset.univ : Finset (Fin n → α)).filter
    (fun w => M.evalFrom s (List.ofFn w) ∈ M.accept)).card

/-- Words of length `n + 1` are a first letter and a word of length `n`. -/
def consE (α : Type*) (n : ℕ) : α × (Fin n → α) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by simp
  right_inv f := by simp

variable {α σ : Type*} [Fintype α] (M : DFA α σ)

open Classical in
/-- `count M n M.start` is the number of words of length `n` in the language of `M`. -/
theorem count_start_eq_card (n : ℕ) :
    count M n M.start = Fintype.card {w : Fin n → α // List.ofFn w ∈ M.accepts} := by
  rw [Fintype.card_subtype]
  rfl

open Classical in
theorem count_zero (s : σ) : count M 0 s = if s ∈ M.accept then 1 else 0 := by
  unfold count
  have h0 : ∀ w : Fin 0 → α, List.ofFn w = [] := fun w => by simp
  simp only [h0, DFA.evalFrom_nil]
  split_ifs with h
  · rw [Finset.filter_true_of_mem (fun _ _ => h)]; simp
  · rw [Finset.filter_false_of_mem (fun _ _ => h)]; simp

theorem count_succ (n : ℕ) (s : σ) : count M (n + 1) s = ∑ a : α, count M n (M.step s a) := by
  classical
  unfold count
  simp only [Finset.card_filter]
  rw [← Equiv.sum_comp (consE α n), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [consE, Equiv.coe_fn_mk, List.ofFn_cons, DFA.evalFrom_cons]

/-- One step of the automaton, acting on functions on the states. -/
noncomputable def stepOp : (σ → ℚ) →ₗ[ℚ] (σ → ℚ) where
  toFun f s := ∑ a : α, f (M.step s a)
  map_add' f g := by funext s; simp [Finset.sum_add_distrib]
  map_smul' c f := by funext s; simp [Finset.mul_sum]

open Classical in
/-- The indicator of the accepting states. -/
noncomputable def chi : σ → ℚ := fun s => if s ∈ M.accept then 1 else 0

theorem count_eq_pow (n : ℕ) : (fun s => (count M n s : ℚ)) = ((stepOp M) ^ n) (chi M) := by
  induction n with
  | zero =>
    funext s
    simp only [pow_zero, Module.End.one_apply, chi, count_zero]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ← ih]
    funext s
    simp [stepOp, count_succ]

/-- Evaluation at a state, as a linear functional. -/
noncomputable def evalAt (s : σ) : (σ → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj s

theorem count_eq (n : ℕ) (s : σ) : (count M n s : ℚ) = evalAt s (((stepOp M) ^ n) (chi M)) := by
  rw [← count_eq_pow]; rfl

variable [Fintype σ]

/-- **A recurrence for the number of accepted words is a finite check.** If the counting
sequence of a DFA with state type `σ` satisfies a linear recurrence with constant coefficients
for the first `card σ` values of `n`, it satisfies it for all `n`. -/
theorem recurrence_of_short {d : ℕ} (c : Fin (d + 1) → ℚ)
    (h : ∀ n < Fintype.card σ, ∑ i : Fin (d + 1), c i * (count M (n + i) M.start : ℚ) = 0) :
    ∀ n, ∑ i : Fin (d + 1), c i * (count M (n + i) M.start : ℚ) = 0 := by
  set B := stepOp M
  set v : σ → ℚ := ∑ i : Fin (d + 1), c i • (B ^ (i : ℕ)) (chi M) with hv
  have key : ∀ n, ∑ i : Fin (d + 1), c i * (count M (n + i) M.start : ℚ)
      = evalAt M.start ((B ^ n) v) := by
    intro n
    rw [hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, ← Module.End.mul_apply, ← pow_add, count_eq, smul_eq_mul]
  have hfin : Module.finrank ℚ (σ → ℚ) = Fintype.card σ := Module.finrank_fintype_fun_eq_card ℚ
  intro n
  rw [key]
  exact LinRep.pow_eq_zero_of_short B v (evalAt M.start)
    (fun k hk => by rw [← key]; exact h k (hfin ▸ hk)) n

/-- **Counting-equivalence of two DFAs is a finite check.** -/
theorem count_eq_of_short {τ : Type*} [Fintype τ] (N : DFA α τ)
    (h : ∀ n < Fintype.card σ + Fintype.card τ, count M n M.start = count N n N.start) :
    ∀ n, count M n M.start = count N n N.start := by
  have hσ : Module.finrank ℚ (σ → ℚ) = Fintype.card σ := Module.finrank_fintype_fun_eq_card ℚ
  have hτ : Module.finrank ℚ (τ → ℚ) = Fintype.card τ := Module.finrank_fintype_fun_eq_card ℚ
  have := LinRep.pow_eq_of_short (stepOp M) (chi M) (evalAt M.start)
    (stepOp N) (chi N) (evalAt N.start) (by
      intro k hk
      rw [hσ, hτ] at hk
      rw [← count_eq, ← count_eq, h k hk])
  intro n
  have h2 := this n
  rw [← count_eq, ← count_eq] at h2
  exact_mod_cast h2

end DFACount

/-! ## A worked instance

Binary words with no two consecutive `true` (the golden-mean shift), as a three-state DFA. The
counting sequence is 1, 2, 3, 5, 8, …; the Fibonacci recurrence for every `n` follows from the
theorem and a check of `card Q = 3` instances. -/

namespace GoldenMean

open DFACount

/-- State 0: last letter `false` (or empty word); 1: last letter `true`; 2: dead. -/
def stp (s : Fin 3) (b : Bool) : Fin 3 :=
  if b then (if s = 0 then 1 else 2) else (if s = 2 then 2 else 0)

def gm : DFA Bool (Fin 3) where
  step := stp
  start := 0
  accept := {s | s ≠ 2}

/-- The counts, computably. -/
def c : ℕ → Fin 3 → ℕ
  | 0, s => if s = 2 then 0 else 1
  | n + 1, s => c n (stp s false) + c n (stp s true)

theorem count_c : ∀ (n : ℕ) (s : Fin 3), count gm n s = c n s := by
  intro n
  induction n with
  | zero =>
    intro s
    rw [count_zero]
    by_cases h : s = 2 <;> simp [gm, c, h]
  | succ n ih =>
    intro s
    rw [count_succ, Fintype.sum_bool, c, add_comm]
    exact congrArg₂ (· + ·) (ih _) (ih _)

theorem fib_rec : ∀ n, count gm (n + 2) gm.start
    = count gm (n + 1) gm.start + count gm n gm.start := by
  have e0 : c 0 0 = 1 := by decide
  have e1 : c 1 0 = 2 := by decide
  have e2 : c 2 0 = 3 := by decide
  have e3 : c 3 0 = 5 := by decide
  have e4 : c 4 0 = 8 := by decide
  have hs : gm.start = 0 := rfl
  have h := recurrence_of_short gm (d := 2) ![-1, -1, 1] (by
    intro n hn
    rw [Fintype.card_fin] at hn
    simp only [count_c, hs]
    interval_cases n <;> simp [Fin.sum_univ_succ, e0, e1, e2, e3, e4] <;> norm_num)
  intro n
  have h1 := h n
  simp [Fin.sum_univ_succ] at h1
  have h2 : (count gm (n + 2) gm.start : ℚ)
      = count gm (n + 1) gm.start + count gm n gm.start := by linarith
  exact_mod_cast h2

end GoldenMean

#print axioms LinRep.eq_zero_of_short
#print axioms LinRep.eq_of_short
#print axioms LinRep.pow_eq_of_short
#print axioms LinRep.matrix_pow_eq_of_short
#print axioms LinRep.pow_eq_zero_of_short
#print axioms DFACount.count_start_eq_card
#print axioms DFACount.recurrence_of_short
#print axioms DFACount.count_eq_of_short
#print axioms GoldenMean.fib_rec
