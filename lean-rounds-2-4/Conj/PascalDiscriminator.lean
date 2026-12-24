-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
OEIS A273098, conjecture of Robert Israel (15 May 2016): "It appears that a(2^k-1) = 2^k for k >= 3",
where a(n) is the discriminator of binomial(n,0), ..., binomial(n, floor(n/2)).
Paper proof: PROOF.md. Upper bound (2^k separates the values) is IMO Shortlist 2008 N4.
-/
import Mathlib

open Finset

namespace PascalDiscriminator

/-- `binomial(n,0), ..., binomial(n, floor(n/2))` are pairwise incongruent modulo `m`. -/
def Separates (n m : ℕ) : Prop :=
  ∀ i j, i ≤ n / 2 → j ≤ n / 2 → i ≠ j → ¬ n.choose i ≡ n.choose j [MOD m]

/-- A273098: the least positive `m` modulo which `binomial(n,0), ..., binomial(n, floor(n/2))`
are pairwise incongruent. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ Separates n m}

/-! ### Lower bound tools. Throughout `M = N + 1`. -/

lemma pigeon {N m D : ℕ} (hN : N % 2 = 1) (hm : 0 < m) (hD : D ∣ m) (Z : Finset ℕ)
    (hZ : ∀ j ∈ Z, j ≤ N ∧ D ∣ N.choose j) (hc : m / D * 2 < Z.card) : ¬ Separates N m := by
  intro hs
  obtain ⟨c, rfl⟩ := hD
  have hD0 : 0 < D := Nat.pos_of_mul_pos_right hm
  have hc0 : 0 < c := Nat.pos_of_mul_pos_left hm
  rw [Nat.mul_div_cancel_left _ hD0] at hc
  have hmaps : ∀ j ∈ Z, N.choose j / D % c ∈ range c := fun j _ => mem_range.2 (Nat.mod_lt _ hc0)
  obtain ⟨y, -, hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps
    (n := 2) (by simpa using hc)
  have key : ∀ i ∈ Z, ∀ j ∈ Z, N.choose i / D % c = y → N.choose j / D % c = y → i ≠ j →
      i + j = N := by
    intro i hi j hj h1 h2 hij
    by_contra hne
    obtain ⟨hiN, x, hx⟩ := hZ i hi
    obtain ⟨hjN, z, hz⟩ := hZ j hj
    rw [hx, Nat.mul_div_cancel_left _ hD0] at h1
    rw [hz, Nat.mul_div_cancel_left _ hD0] at h2
    have hcong : N.choose i ≡ N.choose j [MOD D * c] := by
      rw [hx, hz]; exact Nat.ModEq.mul_left' D (h1.trans h2.symm)
    have hred : ∀ t ≤ N, ∃ s ≤ N / 2, N.choose s = N.choose t ∧ (s = t ∨ s + t = N) := by
      intro t ht
      by_cases h : t ≤ N / 2
      · exact ⟨t, h, rfl, Or.inl rfl⟩
      · exact ⟨N - t, by omega, Nat.choose_symm ht, Or.inr (by omega)⟩
    obtain ⟨s, hs1, hs2, hs3⟩ := hred i hiN
    obtain ⟨t, ht1, ht2, ht3⟩ := hred j hjN
    refine hs s t hs1 ht1 (by omega) ?_
    rw [hs2, ht2]; exact hcong
  obtain ⟨i, hi, j, hj, l, hl, hij, hil, hjl⟩ := two_lt_card.1 hy
  simp only [mem_filter] at hi hj hl
  have h1 := key i hi.1 j hj.1 hi.2 hj.2 hij
  have h2 := key i hi.1 l hl.1 hi.2 hl.2 hil
  omega

lemma dvd_pred {N D j : ℕ} (hc : D.Coprime (N + 1)) (h : D ∣ j + 1) : D ∣ N.choose j := by
  have := Nat.add_one_mul_choose_eq N j
  exact hc.dvd_of_dvd_mul_left (this ▸ h.mul_left _)

lemma dvd_sym {N D j : ℕ} (hc : D.Coprime (N + 1)) (hj : j ≤ N) (h : D ∣ N + 1 - j) :
    D ∣ N.choose j := by
  rw [← Nat.choose_symm hj]
  exact dvd_pred hc (by rwa [show N - j + 1 = N + 1 - j by omega])

lemma prime_dvd_choose {p n k t : ℕ} (hp : p.Prime) (h : n % p ^ t < k % p ^ t) :
    p ∣ n.choose k := by
  by_cases hkn : k ≤ n
  · have ht : t ≠ 0 := by rintro rfl; simp [Nat.mod_one] at h
    have hP : 0 < p ^ t := pow_pos hp.pos t
    have hf := Nat.factorization_choose hp hkn (b := Nat.log p n + t + 1) (by omega)
    refine Nat.dvd_of_factorization_pos ?_
    rw [hf]
    refine (card_pos.2 ⟨t, ?_⟩).ne'
    simp only [mem_filter, mem_Ico]
    refine ⟨by omega, ?_⟩
    by_contra hlt
    have e : (k % p ^ t + (n - k) % p ^ t) % p ^ t = n % p ^ t := by
      rw [← Nat.add_mod, Nat.add_sub_cancel' hkn]
    rw [Nat.mod_eq_of_lt (not_le.1 hlt)] at e
    exact absurd (e ▸ Nat.le_add_right _ _) (not_le.2 h)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact dvd_zero _

lemma mul_dvd_choose {N L p j x : ℕ} (hc : (L * p).Coprime (N + 1)) (hj : j + 1 = L * x)
    (h : p ∣ (N + 1).choose (L * x)) : L * p ∣ N.choose j := by
  have := Nat.add_one_mul_choose_eq N j
  rw [hj] at this
  refine hc.dvd_of_dvd_mul_left (this ▸ ?_)
  rw [mul_comm L p]
  exact mul_dvd_mul h (dvd_mul_right _ _)

/-- The `2 * ((N+1)/D)` positions `D h - 1` and `N + 1 - D h`. -/
def cls (N D : ℕ) : Finset ℕ :=
  (Icc 1 ((N + 1) / D)).image (fun h => D * h - 1) ∪
    (Icc 1 ((N + 1) / D)).image (fun h => N + 1 - D * h)

lemma mem_cls {N D j : ℕ} (hD : 0 < D) (h : j ∈ cls N D) :
    j ≤ N ∧ (D ∣ j + 1 ∨ D ∣ N + 1 - j) := by
  simp only [cls, mem_union, mem_image, mem_Icc] at h
  rcases h with ⟨h, ⟨h1, h2⟩, rfl⟩ | ⟨h, ⟨h1, h2⟩, rfl⟩
  all_goals
    have h3 : D * h ≤ N + 1 := (Nat.mul_le_mul_left D h2).trans (Nat.mul_div_le _ _)
    have h4 : 0 < D * h := Nat.mul_pos hD h1
  · exact ⟨by omega, Or.inl ⟨h, by omega⟩⟩
  · exact ⟨by omega, Or.inr ⟨h, by omega⟩⟩

lemma card_cls {N D : ℕ} (hD : 0 < D) (hn : ¬ D ∣ N + 2) :
    (cls N D).card = 2 * ((N + 1) / D) := by
  have bd : ∀ h ∈ Icc 1 ((N + 1) / D), 0 < D * h ∧ D * h ≤ N + 1 := fun h hh => by
    rw [mem_Icc] at hh
    exact ⟨Nat.mul_pos hD hh.1, (Nat.mul_le_mul_left D hh.2).trans (Nat.mul_div_le _ _)⟩
  rw [cls, card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn]
  · simp; ring
  · intro x hx y hy hxy
    have := bd x hx; have := bd y hy
    exact Nat.eq_of_mul_eq_mul_left hD (by simp only at hxy; omega)
  · intro x hx y hy hxy
    have := bd x hx; have := bd y hy
    exact Nat.eq_of_mul_eq_mul_left hD (by simp only at hxy; omega)
  · rw [disjoint_left]
    intro j h1 h2
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
    obtain ⟨y, hy, hxy⟩ := mem_image.1 h2
    have := bd x hx; have := bd y hy
    exact hn ⟨x + y, by rw [mul_add]; omega⟩

lemma caseA {N m D : ℕ} (hN : N % 2 = 1) (hm : 0 < m) (hD : D ∣ m) (hc : m.Coprime (N + 1))
    (hn : ¬ D ∣ N + 2) (hle : m + D ≤ N + 1) : ¬ Separates N m := by
  have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hD hm
  have hcD := hc.coprime_dvd_left hD
  refine pigeon hN hm hD (cls N D) (fun j hj => ?_) ?_
  · obtain ⟨h1, h2 | h2⟩ := mem_cls hD0 hj
    · exact ⟨h1, dvd_pred hcD h2⟩
    · exact ⟨h1, dvd_sym hcD h1 h2⟩
  · rw [card_cls hD0 hn]
    have : m / D + 1 ≤ (N + 1) / D := by
      rw [← Nat.add_div_right _ hD0]; exact Nat.div_le_div_right hle
    omega

lemma caseE {N m D j : ℕ} (hN : N % 2 = 1) (hm : 0 < m) (hD : D ∣ m) (hc : m.Coprime (N + 1))
    (hn : ¬ D ∣ N + 2) (hle : m ≤ N + 1) (hj : j ≤ N) (hdj : D ∣ N.choose j)
    (h1 : ¬ D ∣ j + 1) (h2 : ¬ D ∣ N + 1 - j) : ¬ Separates N m := by
  have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hD hm
  have hcD := hc.coprime_dvd_left hD
  have hnot : j ∉ cls N D := fun h => (mem_cls hD0 h).2.elim h1 h2
  refine pigeon hN hm hD (insert j (cls N D)) (fun i hi => ?_) ?_
  · rcases mem_insert.1 hi with rfl | hi
    · exact ⟨hj, hdj⟩
    obtain ⟨h1, h2 | h2⟩ := mem_cls hD0 hi
    · exact ⟨h1, dvd_pred hcD h2⟩
    · exact ⟨h1, dvd_sym hcD h1 h2⟩
  · rw [card_insert_of_notMem hnot, card_cls hD0 hn]
    have : m / D ≤ (N + 1) / D := Nat.div_le_div_right hle
    omega

/-! ### The case split for odd `m` -/

lemma exists_prime_witness {m n : ℕ} (h : ¬ m ∣ n) :
    ∃ p i, p.Prime ∧ p ^ i ∣ n ∧ p ^ (i + 1) ∣ m ∧ ¬ p ^ (i + 1) ∣ n := by
  classical
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at h
  push Not at h
  obtain ⟨p, k, hp, hk, hkn⟩ := h
  have hex : ∃ k, ¬ p ^ k ∣ n := ⟨k, hkn⟩
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := Nat.exists_eq_succ_of_ne_zero (by
    intro h0; have := Nat.find_spec hex; rw [h0] at this; simp at this)
  refine ⟨p, i, hp, not_not.1 (Nat.find_min hex (by omega)), ?_, hi ▸ Nat.find_spec hex⟩
  exact (pow_dvd_pow p (hi ▸ Nat.find_min' hex hkn)).trans hk

/-- `m = p L G`, `N + 2 = m + L (p - 1)`, `p ∣ L`: too many multiples of `p`. -/
lemma caseL {N p i P G : ℕ} (hN : N % 2 = 1) (hp : p.Prime) (hP : p ^ i = p * P) (hG : 0 < G)
    (hc : (p * (p * P) * G).Coprime (N + 1))
    (hM : N + 2 = p * (p * P) * G + p * P * (p - 1)) (hs : 2 ≤ P * (p - 1 - G)) :
    ¬ Separates N (p * (p * P) * G) := by
  have hp2 := hp.two_le
  have hP0 : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · simp [h] at hs
    · exact h
  have hGp : G < p - 1 := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (by omega)] at hs; omega
  obtain ⟨d, hd⟩ : ∃ d, p = G + 1 + d := ⟨p - 1 - G, by omega⟩
  have hd' : p - 1 - G = d := by omega
  have hp1 : p - 1 = G + d := by omega
  rw [hd'] at hs
  set X := P * (p * G + (p - 1)) - 1 with hX
  have hXpos : 0 < P * (p * G + (p - 1)) := Nat.mul_pos hP0 (by omega)
  have hNX : N + 2 = p * (X + 1) := by
    rw [hX, Nat.sub_add_cancel hXpos, hM]; ring
  let f1 : ℕ → ℕ := fun x => p * x + (p - 1)
  let f2 : ℕ × ℕ × ℕ → ℕ := fun t => p * (p * P * t.1 + P * (p - 1) + t.2.1) + t.2.2
  let Z1 := (range X).image f1
  let Z2 := (range G ×ˢ range P ×ˢ range (p - 1)).image f2
  have hc1 : Z1.card = X := by
    rw [card_image_of_injective, card_range]
    intro x y hxy
    have : p * x = p * y := by simp only [f1] at hxy; omega
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have hc2 : Z2.card = G * (P * (p - 1)) := by
    rw [card_image_of_injOn, card_product, card_product, card_range, card_range, card_range]
    rintro ⟨u, s, c⟩ h ⟨u', s', c'⟩ h' heq
    simp only [coe_product, Set.mem_prod, coe_range, Set.mem_Iio] at h h'
    simp only [f2] at heq
    have e1 : c = c' := by
      have := congrArg (· % p) heq
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (show c < p by omega),
        Nat.mod_eq_of_lt (show c' < p by omega)] using this
    subst e1
    have e2 := Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel heq)
    have e3 : P * (p * u) + s = P * (p * u') + s' := by
      have a1 : p * P * u = P * (p * u) := by ring
      have a2 : p * P * u' = P * (p * u') := by ring
      omega
    have e4 : s = s' := by
      have := congrArg (· % P) e3
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt h.2.1, Nat.mod_eq_of_lt h'.2.1] using this
    subst e4
    have e5 := Nat.eq_of_mul_eq_mul_left hP0 (Nat.add_right_cancel e3)
    have e6 := Nat.eq_of_mul_eq_mul_left hp.pos e5
    simp [e6]
  have hdisj : Disjoint Z1 Z2 := by
    rw [disjoint_left]
    intro j h1 h2
    obtain ⟨x, -, rfl⟩ := mem_image.1 h1
    obtain ⟨⟨u, s, c⟩, ht, h⟩ := mem_image.1 h2
    simp only [mem_product, mem_range] at ht
    have := congrArg (· % p) h
    simp only [f1, f2, Nat.mul_add_mod, Nat.mod_eq_of_lt (show c < p by omega),
      Nat.mod_eq_of_lt (show p - 1 < p by omega)] at this
    omega
  have hm0 : 0 < p * (p * P) * G := by positivity
  have hpm : p ∣ p * (p * P) * G := ⟨p * P * G, by ring⟩
  refine pigeon hN hm0 hpm (Z1 ∪ Z2) (fun j hj => ?_) ?_
  · rcases mem_union.1 hj with h | h
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      rw [mem_range] at hx
      have e : f1 x + 1 = p * (x + 1) := by simp only [f1, mul_add]; omega
      refine ⟨?_, dvd_pred (hc.coprime_dvd_left hpm) ⟨x + 1, e⟩⟩
      have : p * (x + 1) ≤ p * X := Nat.mul_le_mul_left _ hx
      rw [mul_add] at hNX; omega
    · obtain ⟨⟨u, s, c⟩, ht, rfl⟩ := mem_image.1 h
      simp only [mem_product, mem_range] at ht
      obtain ⟨hu, hs', hcc⟩ := ht
      set R := p * (P * (p - 1) + s) + c with hR
      have hR1 : R < p * (p * P) := by
        have h1 : P * (p - 1) + s + 1 ≤ p * P := by
          have : P * (p - 1) + P = p * P := by
            obtain ⟨t, ht⟩ : ∃ t, p = t + 1 := ⟨p - 1, by omega⟩
            rw [ht]; simp; ring
          omega
        have := Nat.mul_le_mul_left p h1
        rw [mul_add] at this; omega
      have hR2 : p * P * (p - 1) ≤ R := by
        have : p * (P * (p - 1) + s) = p * P * (p - 1) + p * s := by ring
        omega
      have hj : f2 (u, s, c) = p * (p * P) * u + R := by simp only [f2, hR]; ring
      have hle : p * (p * P) * u + p * (p * P) ≤ p * (p * P) * G := by
        rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hu
      have hLp : 2 ≤ p * P * (p - 1) := by
        have : 2 * 1 * 1 ≤ p * P * (p - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul hp2 hP0) (by omega)
        omega
      refine ⟨by omega, prime_dvd_choose hp (t := i + 1) ?_⟩
      have hq : p ^ (i + 1) = p * (p * P) := by rw [pow_succ, hP]; ring
      have hNe : N = p * (p * P) * G + (p * P * (p - 1) - 2) := by omega
      have hlt : p * P * (p - 1) - 2 < p * (p * P) := by omega
      rw [hq, hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hR1, hNe, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hlt]
      omega
  · rw [card_union_of_disjoint hdisj, hc1, hc2]
    have e1 : p * (p * P) * G / p = p * P * G := by
      rw [show p * (p * P) * G = p * (p * P * G) by ring, Nat.mul_div_cancel_left _ hp.pos]
    rw [e1]
    have e2 : P * (p * G + (p - 1)) + G * (P * (p - 1)) = p * P * G * 2 + P * d := by
      rw [hp1, hd]; ring
    omega

/-- `m = p G` with `p - 1 = G w`, `w ≥ 4`: positions `G - 1` and `p - 2 - G` collide. -/
lemma caseReflect {N p G w : ℕ} (hp : p.Prime) (hG : 0 < G) (hw : 4 ≤ w) (hpG : p = G * w + 1)
    (hc : (p * G).Coprime (N + 1)) (hM : N + 2 = p * G + (p - 1)) :
    ¬ Separates N (p * G) := by
  intro hs
  have h4 : G * 4 ≤ G * w := Nat.mul_le_mul_left _ hw
  have hpG' : p * 1 ≤ p * G := Nat.mul_le_mul_left _ hG
  have hcop : p.Coprime G := by
    rw [hpG]; simp
  refine hs (G - 1) (p - 2 - G) (by omega) (by omega) (by omega) ?_
  refine (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨?_, ?_⟩
  · have := Fact.mk hp
    have hNe : N = p * G + (p - 3) := by omega
    have h1 : N % p = p - 3 := by rw [hNe, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have key : ∀ j < p, N.choose j ≡ (p - 3).choose j [MOD p] := fun j hj => by
      have := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := N) (k := j) (p := p)
      rwa [h1, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, Nat.choose_zero_right, mul_one] at this
    refine (key _ (by omega)).trans (Nat.ModEq.trans ?_ (key _ (by omega)).symm)
    rw [← Nat.choose_symm (show G - 1 ≤ p - 3 by omega)]
    rw [show p - 3 - (G - 1) = p - 2 - G by omega]
  · have hcG := hc.coprime_dvd_left (dvd_mul_left G p)
    have h1 : G ∣ N.choose (G - 1) := dvd_pred hcG ⟨1, by omega⟩
    have h2 : G ∣ N.choose (p - 2 - G) := dvd_pred hcG ⟨w - 1, by
      rw [Nat.mul_sub]; omega⟩
    exact ((Nat.modEq_zero_iff_dvd.2 h1).trans (Nat.modEq_zero_iff_dvd.2 h2).symm)

lemma three_pow_mod (s : ℕ) : 3 ^ s % 8 = 1 ∨ 3 ^ s % 8 = 3 := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ]; omega

/-- `m = p G` with `p = 2 G + 1`. -/
lemma caseLast {N p G : ℕ} (hN8 : 8 ∣ N + 1) (hp : p.Prime) (hG : 0 < G) (hpG : p = 2 * G + 1)
    (hc : (p * G).Coprime (N + 1)) (hM : N + 2 = p * G + (p - 1)) :
    ¬ Separates N (p * G) := by
  have hM' : N + 2 = G * (2 * G + 3) := by
    rw [hM, hpG, Nat.add_sub_cancel]; ring
  obtain ⟨l, hl, hlG, hl3⟩ : ∃ l, l.Prime ∧ l ∣ G ∧ l ≠ 3 := by
    by_contra h
    push Not at h
    have hG3 := Nat.eq_prime_pow_of_unique_prime_dvd hG.ne' (fun {d} h1 h2 => h d h1 h2)
    have h8 : (N + 2) % 8 = 1 := by omega
    rw [hM', Nat.mul_mod, Nat.add_mod, Nat.mul_mod 2] at h8
    rcases three_pow_mod G.primeFactorsList.length with h | h <;> rw [← hG3] at h <;>
      simp [h] at h8
  obtain ⟨f, c, hlc, hGc⟩ := Nat.exists_eq_pow_mul_and_not_dvd hG.ne' l hl.ne_one
  have hf : f ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hGc
    exact hlc (hGc ▸ hlG)
  set A := l ^ f with hA
  have hA0 : 0 < A := pow_pos hl.pos f
  have hlA : l ≤ A := Nat.le_of_dvd hA0 (dvd_pow_self l hf)
  have hl2 := hl.two_le
  have hmodd : l ≠ 2 := by
    rintro rfl
    have h1 : 2 ∣ p * G := hlG.mul_left p
    have h2 : 2 ∣ N + 1 := (by norm_num : (2:ℕ) ∣ 8).trans hN8
    have := Nat.dvd_gcd h1 h2
    rw [hc] at this; omega
  have hcop : (2 * c).Coprime l := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hl).2 fun h => ?_)
    rcases (Nat.Prime.dvd_mul hl).1 h with h | h
    · exact hmodd ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 h)
    · exact hlc h
  obtain ⟨h, hhl, hh⟩ := Nat.exists_mul_mod_eq_of_coprime (l - 1) hcop hl.pos.ne'
  rw [Nat.mod_eq_of_lt (show l - 1 < l by omega)] at hh
  have hh0 : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0] at hh; simp at hh; omega
    · exact h0
  have hlh : ¬ l ∣ h := fun hd => absurd (Nat.le_of_dvd hh0 hd) (by omega)
  have hlp : l ≤ G := Nat.le_of_dvd hG hlG
  have hph : p * h + p ≤ p * G := by
    rw [← mul_add_one]; exact Nat.mul_le_mul_left _ (by omega)
  have hph0 : 0 < p * h := Nat.mul_pos hp.pos hh0
  have hpN : ¬ p ∣ N + 2 := by
    rw [hM, Nat.dvd_add_right (dvd_mul_right p G)]
    exact fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have hlchoose : l ∣ (N + 1).choose (p * h) := by
    refine prime_dvd_choose hl (t := f + 1) ?_
    have hk : p * h = A * l * (2 * c * h / l) + (A * (l - 1) + h) := by
      have e1 : 2 * c * h = l * (2 * c * h / l) + (l - 1) := by
        conv_lhs => rw [← Nat.div_add_mod (2 * c * h) l, hh]
      calc p * h = A * (2 * c * h) + h := by rw [hpG, hGc]; ring
        _ = A * (l * (2 * c * h / l) + (l - 1)) + h := by rw [← e1]
        _ = _ := by ring
    have hlt : A * (l - 1) + h < A * l := by
      have : A * (l - 1) + A = A * l := by
        rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
      omega
    set B := c * (2 * G + 3) with hB
    have hBl : ¬ l ∣ B := by
      intro hd
      rcases (Nat.Prime.dvd_mul hl).1 hd with hd | hd
      · exact hlc hd
      · have h3 : l ∣ 3 := (Nat.dvd_add_right (hlG.mul_left 2)).1 hd
        exact hl3 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).1 h3)
    have hB0 : 0 < B % l := Nat.pos_of_ne_zero fun h0 => hBl (Nat.dvd_of_mod_eq_zero h0)
    have hBlt : B % l < l := Nat.mod_lt _ hl.pos
    have hMe : N + 1 = A * l * (B / l) + (A * (B % l) - 1) := by
      have e1 : N + 2 = A * l * (B / l) + A * (B % l) := by
        calc N + 2 = A * B := by rw [hM', hB, ← mul_assoc, ← hGc]
          _ = A * (l * (B / l) + B % l) := by rw [Nat.div_add_mod]
          _ = _ := by ring
      have : 0 < A * (B % l) := Nat.mul_pos hA0 hB0
      omega
    have hle : A * (B % l) ≤ A * (l - 1) := Nat.mul_le_mul_left _ (by omega)
    rw [pow_succ, ← hA, hk, hMe, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hD : p * l ∣ p * G := mul_dvd_mul_left p hlG
  refine caseE (j := p * h - 1) (D := p * l) (by omega) (Nat.mul_pos hp.pos hG) hD hc
    (fun hd => hpN ((dvd_mul_right p l).trans hd)) (by omega) (by omega) ?_ ?_ ?_
  · exact mul_dvd_choose (x := h) (hc.coprime_dvd_left hD) (by omega) hlchoose
  · rw [Nat.sub_add_cancel hph0]
    exact fun hd => hlh (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
  · intro hd
    have h1 : p ∣ N + 1 - (p * h - 1) := (dvd_mul_right p l).trans hd
    rw [show N + 1 - (p * h - 1) = N + 2 - p * h by omega] at h1
    refine hpN ?_
    have := dvd_add h1 (dvd_mul_right p h)
    rwa [Nat.sub_add_cancel (by omega)] at this

/-- No odd modulus `m < N + 1` coprime to `N + 1` separates, when `8 ∣ N + 1`. -/
theorem not_separates_odd {N m : ℕ} (hN8 : 8 ∣ N + 1) (hm0 : 0 < m) (hodd : m % 2 = 1)
    (hlt : m < N + 1) (hc : m.Coprime (N + 1)) : ¬ Separates N m := by
  have hN : N % 2 = 1 := by omega
  by_cases hdvd : m ∣ N + 2
  · obtain ⟨c, hcm⟩ := hdvd
    have hc3 : 3 ≤ c := by
      rcases c with _ | _ | _ | c
      · omega
      · omega
      · omega
      · omega
    have h3 : m * 3 ≤ m * c := Nat.mul_le_mul_left _ hc3
    exact pigeon hN hm0 (one_dvd m) (range (N + 1))
      (fun j hj => ⟨by rw [mem_range] at hj; omega, one_dvd _⟩) (by simp; omega)
  obtain ⟨p, i, hp, hL, hqm, hqn⟩ := exists_prime_witness hdvd
  set L := p ^ i with hLdef
  have hL0 : 0 < L := pow_pos hp.pos i
  rw [pow_succ, ← hLdef] at hqm hqn
  have hp2 := hp.two_le
  have hpm : p ∣ m := (dvd_mul_left p L).trans hqm
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · subst h; omega
    · exact h
  have hLodd : L % 2 = 1 := by
    rw [hLdef, Nat.pow_mod, hpodd]; simp
  by_cases hA : m + L * p ≤ N + 1
  · exact caseA hN hm0 hqm hc hqn hA
  push Not at hA
  have hLm : L ∣ m := (dvd_mul_right L p).trans hqm
  obtain ⟨al, hal⟩ : L ∣ N + 2 - m := Nat.dvd_sub hL hLm
  have hM : N + 2 = m + L * al := by omega
  have hal_lt : al < p := by
    have h1 : L * al ≤ L * p := by omega
    refine lt_of_le_of_ne (Nat.le_of_mul_le_mul_left h1 hL0) ?_
    rintro rfl
    exact hqn (hM ▸ dvd_add hqm dvd_rfl)
  have hal0 : 0 < al := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hLal : 0 < L * al := Nat.mul_pos hL0 hal0
  have hqle : L * p ≤ m := Nat.le_of_dvd hm0 hqm
  have hLal_lt : L * al < L * p := Nat.mul_lt_mul_of_pos_left hal_lt hL0
  have hLp1 : L * (p - 1) + L = L * p := by
    rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
  by_cases hap : al < p - 1
  · have h1 : L * al < L * (p - 1) := Nat.mul_lt_mul_of_pos_left hap hL0
    refine caseE (j := L * (p - 1) - 1) hN hm0 hqm hc hqn hlt.le (by omega) ?_ ?_ ?_
    · refine mul_dvd_choose (x := p - 1) (hc.coprime_dvd_left hqm) (by omega) ?_
      refine prime_dvd_choose hp (t := i + 1) ?_
      obtain ⟨g, hg⟩ := hqm
      rw [pow_succ, ← hLdef, show N + 1 = L * p * g + (L * al - 1) by omega, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.sub_add_cancel (by omega)]
      exact fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega)
    · intro hd
      have e : N + 1 - (L * (p - 1) - 1) + (L * (p - 1) - L * al) = m := by omega
      have hd2 : L * p ∣ L * (p - 1) - L * al := (Nat.dvd_add_right hd).1 (e ▸ hqm)
      exact absurd (Nat.le_of_dvd (by omega) hd2) (by omega)
  have hal1 : al = p - 1 := by omega
  subst hal1
  have hqL : ¬ L * p ∣ L * (p - 1) := fun hd => absurd (Nat.le_of_dvd hLal hd) (by omega)
  by_cases hbig : L * p * p ∣ m
  · have hqq : L * p < L * p * p := by
      have : L * p * 2 ≤ L * p * p := Nat.mul_le_mul_left _ hp2
      omega
    refine caseE (j := L * p - 1) hN hm0 hbig hc
      (fun hd => hqn ((dvd_mul_right _ _).trans hd)) hlt.le (by omega) ?_ ?_ ?_
    · refine mul_dvd_choose (x := 1) (hc.coprime_dvd_left hbig) (by omega) ?_
      refine prime_dvd_choose hp (t := i + 2) ?_
      obtain ⟨g, hg⟩ := hbig
      rw [show p ^ (i + 2) = L * p * p by rw [hLdef]; ring, mul_one,
        show N + 1 = L * p * p * g + (L * (p - 1) - 1) by omega, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.sub_add_cancel (by omega)]
      exact fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega)
    · intro hd
      have h1 : L * p ∣ N + 1 - (L * p - 1) := (dvd_mul_right _ _).trans hd
      have h2 := dvd_add h1 (dvd_refl (L * p))
      rw [show N + 1 - (L * p - 1) + L * p = N + 2 by omega] at h2
      exact hqn h2
  obtain ⟨G, hG⟩ := hqm
  have hG0 : 0 < G := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hpG : ¬ p ∣ G := fun ⟨g, hg⟩ => hbig ⟨g, by rw [hG, hg]; ring⟩
  have hcpG : p.Coprime G := (Nat.Prime.coprime_iff_not_dvd hp).2 hpG
  have hcLG : L.Coprime G := Nat.Coprime.pow_left i hcpG
  have hcqG : (L * p).Coprime G := Nat.Coprime.mul_left hcLG hcpG
  have hq0 : 0 < L * p := Nat.mul_pos hL0 hp.pos
  by_cases hGM : ¬ G ∣ N + 2
  · obtain ⟨j, hj1, hj2⟩ := Nat.chineseRemainder hcqG (L * p - 1) (N + 1)
    have hjlt : j % (L * p * G) < L * p * G := Nat.mod_lt _ (Nat.mul_pos hq0 hG0)
    set j' := j % (L * p * G) with hj'
    have h1 : L * p ∣ j' + 1 := by
      have : j' + 1 ≡ L * p - 1 + 1 [MOD L * p] :=
        (((Nat.mod_modEq j _).of_mul_right G).trans hj1).add_right 1
      rw [Nat.sub_add_cancel (by omega)] at this
      exact Nat.modEq_zero_iff_dvd.1 (this.trans (by simp [Nat.ModEq]))
    have h2 : j' ≡ N + 1 [MOD G] := ((Nat.mod_modEq j _).of_mul_left (L * p)).trans hj2
    have h2' : G ∣ N + 1 - j' := (Nat.modEq_iff_dvd' (by omega)).1 h2
    refine caseE (j := j') hN hm0 dvd_rfl hc hdvd hlt.le (by omega) ?_ ?_ ?_
    · rw [hG]
      rw [hG] at hc
      exact hcqG.mul_dvd_of_dvd_of_dvd (dvd_pred (hc.coprime_dvd_left (dvd_mul_right _ _)) h1)
        (dvd_sym (hc.coprime_dvd_left (dvd_mul_left _ _)) (by omega) h2')
    · intro hd
      have h3 : G ∣ j' + 1 := (hG ▸ dvd_mul_left G (L * p) : G ∣ m).trans hd
      have h4 := dvd_add h2' h3
      rw [show N + 1 - j' + (j' + 1) = N + 2 by omega] at h4
      exact hGM h4
    · intro hd
      have h3 : L * p ∣ N + 1 - j' := (hG ▸ dvd_mul_right (L * p) G : L * p ∣ m).trans hd
      have h4 := dvd_add h3 h1
      rw [show N + 1 - j' + (j' + 1) = N + 2 by omega] at h4
      exact hqn h4
  push Not at hGM
  have hGp : G ∣ p - 1 := by
    have h1 : G ∣ L * (p - 1) := (Nat.dvd_add_right (hG ▸ dvd_mul_left G (L * p) : G ∣ m)).1
      (hM ▸ hGM)
    exact hcLG.symm.dvd_of_dvd_mul_left h1
  obtain ⟨w, hw⟩ := hGp
  have hGodd : G % 2 = 1 := by
    by_contra h
    have : m % 2 = 0 := by rw [hG, Nat.mul_mod, show G % 2 = 0 by omega]; simp
    omega
  have hweven : w % 2 = 0 := by
    have : (p - 1) % 2 = 0 := by omega
    rw [hw, Nat.mul_mod, hGodd] at this; omega
  have hw0 : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hw2 : G * 2 ≤ G * w := Nat.mul_le_mul_left _ (by omega)
  rcases Nat.eq_zero_or_pos i with hi | hi
  · have hL1 : L = 1 := by rw [hLdef, hi, pow_zero]
    rw [hL1, one_mul] at hG hM
    subst hG
    by_cases hw4 : 4 ≤ w
    · exact caseReflect hp hG0 hw4 (by omega) hc hM
    · have : w = 2 := by omega
      subst this
      exact caseLast hN8 hp hG0 (by omega) hc hM
  · obtain ⟨P, hP⟩ : p ∣ L := dvd_pow_self p hi.ne'
    have hP0 : 0 < P := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hmP : m = p * (p * P) * G := by rw [hG, hP]; ring
    have hs : 2 ≤ P * (p - 1 - G) := by
      have h1 : 1 ≤ p - 1 - G := by omega
      by_contra hcon
      have h2 : P * 1 ≤ P * (p - 1 - G) := Nat.mul_le_mul_left _ h1
      have hP1 : P = 1 := by omega
      rw [hP1] at hcon
      have hG1 : G = 1 := by omega
      have hp3 : p = 3 := by omega
      rw [hmP, hP, hP1, hG1, hp3] at hM
      omega
    rw [hmP] at hc ⊢
    exact caseL hN hp (hLdef ▸ hP) hG0 hc (by rw [← hmP, ← hP]; exact hM) hs

/-! ### Even moduli -/

lemma choose_odd {N : ℕ} {k : ℕ} (hN : N + 1 = 2 ^ k) : ∀ j ≤ N, N.choose j % 2 = 1 := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 : 2 ∣ (2 ^ k).choose (j + 1) :=
      Nat.prime_two.dvd_choose_pow (by omega) (by omega)
    rw [← hN, Nat.choose_succ_succ'] at h2
    omega

lemma not_separates_even {N m k : ℕ} (hN : N + 1 = 2 ^ k) (hk : 0 < k) (hm0 : 0 < m)
    (heven : m % 2 = 0) (hlt : m < N + 1) : ¬ Separates N m := by
  have hodd := choose_odd hN
  have hN2 : N % 2 = 1 := by
    have : 2 ∣ N + 1 := hN ▸ dvd_pow_self 2 hk.ne'
    omega
  intro hs
  have hmaps : ∀ j ∈ range (N / 2 + 1), N.choose j % m / 2 ∈ range (m / 2) := fun j _ => by
    have := Nat.mod_lt (N.choose j) hm0
    rw [mem_range]; omega
  obtain ⟨i, hi, j, hj, hij, h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [card_range, card_range]; omega) hmaps
  rw [mem_range] at hi hj
  refine hs i j (by omega) (by omega) hij ?_
  have h2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero heven
  have h1 := hodd i (by omega)
  have h3 := hodd j (by omega)
  rw [← Nat.mod_mod_of_dvd _ h2] at h1 h3
  change N.choose i % m = N.choose j % m
  omega

/-! ### `2^k` separates (IMO Shortlist 2008 N4) -/

lemma zmod_of_eq {u v n : ℤ} (h : u = v) : u ≡ v [ZMOD n] := by rw [h]

lemma pair_sum {k N : ℕ} (hN : N + 1 = 2 ^ k) (j : ℕ) :
    (2 * j + 1) * (N.choose (2 * j) + N.choose (2 * j + 1)) = 2 ^ k * N.choose (2 * j) := by
  have := Nat.add_one_mul_choose_eq N (2 * j)
  rw [Nat.choose_succ_succ', hN] at this
  rw [this]; ring

lemma odd_step {k N : ℕ} (hN : N + 1 = 2 ^ k) (j : ℕ) :
    (N.choose (2 * j + 1) : ℤ) ≡ -(N.choose (2 * j) : ℤ) [ZMOD 2 ^ k] := by
  have h1 : 2 ^ k ∣ N.choose (2 * j) + N.choose (2 * j + 1) := by
    have hc : (2 ^ k).Coprime (2 * j + 1) := Nat.Coprime.pow_left _ (by simp)
    exact hc.dvd_of_dvd_mul_left ⟨_, pair_sum hN j⟩
  refine (Int.modEq_iff_dvd.2 ?_).symm
  have h2 : ((2 ^ k : ℕ) : ℤ) ∣ ((N.choose (2 * j) + N.choose (2 * j + 1) : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.2 h1
  push_cast at h2
  rwa [sub_neg_eq_add, add_comm]

lemma even_exact {n : ℕ} (j : ℕ) (hj : j ≤ n) :
    ((2 * n + 1).choose (2 * j) : ℤ) * ∏ i ∈ range j, (2 * (i : ℤ) + 1) =
      (n.choose j : ℤ) * ∏ i ∈ range j, (2 * ((n : ℤ) + 1) - (2 * i + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih := ih (by omega)
    have e1 := Nat.choose_succ_right_eq (2 * n + 1) (2 * j)
    have e2 := Nat.choose_succ_right_eq (2 * n + 1) (2 * j + 1)
    have e3 := Nat.choose_succ_right_eq n j
    zify [show 2 * j ≤ 2 * n + 1 by omega, show 2 * j + 1 ≤ 2 * n + 1 by omega,
      show j ≤ n by omega] at e1 e2 e3
    rw [prod_range_succ, prod_range_succ, show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    have hne : (2 * ((j : ℤ) + 1)) ≠ 0 := by positivity
    refine mul_left_cancel₀ hne ?_
    linear_combination (2 * (j : ℤ) + 1) * (∏ i ∈ range j, (2 * (i : ℤ) + 1)) * e2 +
      (2 * (n : ℤ) - 2 * j) * (∏ i ∈ range j, (2 * (i : ℤ) + 1)) * e1 +
      (2 * (n : ℤ) - 2 * j) * (2 * n + 1 - 2 * j) * ih -
      2 * (∏ i ∈ range j, (2 * ((n : ℤ) + 1) - (2 * i + 1))) * (2 * n + 1 - 2 * j) * e3

lemma even_step {k n : ℕ} (hn : n + 1 = 2 ^ k) (j : ℕ) (hj : j ≤ n) :
    ((2 * n + 1).choose (2 * j) : ℤ) ≡ (-1) ^ j * (n.choose j : ℤ) [ZMOD 2 ^ (k + 1)] := by
  have hM : 2 * ((n : ℤ) + 1) = 2 ^ (k + 1) := by
    have : ((n + 1 : ℕ) : ℤ) = 2 ^ k := by rw [hn]; push_cast; rfl
    push_cast at this; rw [this]; ring
  have hprod : ∀ j : ℕ, (∏ i ∈ range j, (2 * ((n : ℤ) + 1) - (2 * i + 1))) ≡
      (-1) ^ j * ∏ i ∈ range j, (2 * (i : ℤ) + 1) [ZMOD 2 ^ (k + 1)] := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [prod_range_succ, prod_range_succ]
      have h1 : 2 * ((n : ℤ) + 1) - (2 * j + 1) ≡ -(2 * j + 1) [ZMOD 2 ^ (k + 1)] := by
        refine (Int.modEq_iff_dvd.2 ⟨1, ?_⟩).symm
        rw [hM]; ring
      refine (ih.mul h1).trans (zmod_of_eq ?_)
      ring
  have hcop : IsCoprime ((2 : ℤ) ^ (k + 1)) (∏ i ∈ range j, (2 * (i : ℤ) + 1)) := by
    refine IsCoprime.pow_left (IsCoprime.prod_right fun i _ => ⟨-(i : ℤ), 1, by ring⟩)
  have h := even_exact j hj
  have h2 : ((2 * n + 1).choose (2 * j) : ℤ) * ∏ i ∈ range j, (2 * (i : ℤ) + 1) ≡
      ((-1) ^ j * (n.choose j : ℤ)) * ∏ i ∈ range j, (2 * (i : ℤ) + 1) [ZMOD 2 ^ (k + 1)] := by
    rw [h]
    refine ((hprod j).mul_left _).trans (zmod_of_eq (by ring))
  rw [Int.modEq_iff_dvd, ← sub_mul] at h2
  exact Int.modEq_iff_dvd.2 (hcop.dvd_of_dvd_mul_right h2)

/-- The first `2^k` entries of row `2^(k+1) - 1` are pairwise incongruent modulo `2^(k+1)`. -/
lemma injective_mod_two_pow (k : ℕ) : ∀ N, N + 1 = 2 ^ (k + 1) → ∀ x y, x < 2 ^ k → y < 2 ^ k →
    (N.choose x : ℤ) ≡ N.choose y [ZMOD 2 ^ (k + 1)] → x = y := by
  induction k with
  | zero => intro N _ x y hx hy _; simp at hx hy; omega
  | succ k ih =>
    intro N hN x y hx hy hxy
    obtain ⟨n, hn⟩ : ∃ n, n + 1 = 2 ^ (k + 1) :=
      ⟨2 ^ (k + 1) - 1, Nat.sub_add_cancel Nat.one_le_two_pow⟩
    have hNn : N = 2 * n + 1 := by rw [pow_succ 2 (k + 1), ← hn] at hN; omega
    subst hNn
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hdown : ∀ {u v : ℤ}, u ≡ v [ZMOD 2 ^ (k + 1 + 1)] → u ≡ v [ZMOD 2 ^ (k + 1)] :=
      fun h => h.of_dvd (pow_dvd_pow 2 (by omega))
    have red : ∀ x < 2 ^ (k + 1), ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ s = (-1) ^ (x / 2) * (-1) ^ (x % 2) ∧
        ((2 * n + 1).choose x : ℤ) ≡ s * n.choose (x / 2) [ZMOD 2 ^ (k + 1 + 1)] := by
      intro x hx
      have hx2 : x / 2 ≤ n := by omega
      have hs := even_step hn (x / 2) hx2
      refine ⟨_, ?_, rfl, ?_⟩
      · rcases neg_one_pow_eq_or ℤ (x / 2) with h | h <;>
          rcases neg_one_pow_eq_or ℤ (x % 2) with h' | h' <;> simp [h, h']
      · rcases Nat.mod_two_eq_zero_or_one x with h | h
        · rw [h, pow_zero, mul_one]
          rwa [show 2 * (x / 2) = x by omega] at hs
        · have ho := odd_step hN (x / 2)
          rw [show 2 * (x / 2) + 1 = x by omega] at ho
          rw [h, pow_one]
          refine (ho.trans hs.neg).trans (zmod_of_eq (by ring))
    obtain ⟨s, hs, hse, hsx⟩ := red x hx
    obtain ⟨t, ht, hte, hty⟩ := red y hy
    have hst : s * n.choose (x / 2) ≡ t * n.choose (y / 2) [ZMOD 2 ^ (k + 1 + 1)] :=
      (hsx.symm.trans hxy).trans hty
    have hxa : x / 2 < 2 ^ k := by omega
    have hya : y / 2 < 2 ^ k := by omega
    have hss : s * s = 1 := by rcases hs with h | h <;> simp [h]
    by_cases hsign : s = t
    · have h1 : (n.choose (x / 2) : ℤ) ≡ n.choose (y / 2) [ZMOD 2 ^ (k + 1)] := by
        have := (hdown hst).mul_left s
        rwa [← hsign, ← mul_assoc, ← mul_assoc, hss, one_mul, one_mul] at this
      have h2 := ih n hn _ _ hxa hya h1
      have h3 : ((-1 : ℤ)) ^ (x % 2) = (-1) ^ (y % 2) := by
        rw [hse, hte, h2] at hsign
        exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hsign
      have h4 : x % 2 = y % 2 := by
        rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
          rcases Nat.mod_two_eq_zero_or_one y with h' | h' <;>
          first
          | exact h.trans h'.symm
          | (rw [h, h'] at h3; norm_num at h3)
      omega
    · exfalso
      have hneg : t = -s := by
        rcases hs with h | h <;> rcases ht with h' | h' <;>
          first
          | exact absurd (h.trans h'.symm) hsign
          | simp only [h, h', neg_neg]
      have hsum : (n.choose (x / 2) : ℤ) ≡ -(n.choose (y / 2) : ℤ) [ZMOD 2 ^ (k + 1 + 1)] := by
        have := hst.mul_left s
        rw [hneg, ← mul_assoc, ← mul_assoc, hss, one_mul, mul_neg, hss] at this
        simpa using this
      have hoddc := choose_odd hn
      have contra : ∀ e, 2 * e ≤ n → ¬ (2 : ℤ) ^ (k + 1 + 1) ∣
          n.choose (2 * e) + n.choose (2 * e + 1) := by
        intro e he hd
        have hd' : 2 ^ (k + 1 + 1) ∣ n.choose (2 * e) + n.choose (2 * e + 1) := by
          exact_mod_cast hd
        have h1 := (hd'.mul_left (2 * e + 1)).trans (pair_sum hn e).dvd
        rw [pow_succ 2 (k + 1)] at h1
        have h2 := Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
        have := hoddc _ he
        omega
      have hsum' := (Int.modEq_iff_dvd.1 hsum.symm)
      rw [sub_neg_eq_add] at hsum'
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        have hx0 : x / 2 = 0 := by simpa using hxa
        have hy0 : y / 2 = 0 := by simpa using hya
        rw [hx0, hy0] at hsum'
        norm_num at hsum'
      · have hkeven : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
        rcases Nat.mod_two_eq_zero_or_one (y / 2) with h | h
        · have ho := odd_step hn (y / 2 / 2)
          rw [show 2 * (y / 2 / 2) = y / 2 by omega] at ho
          have h1 := ih n hn _ (y / 2 + 1) hxa (by omega) ((hdown hsum).trans ho.symm)
          refine contra (y / 2 / 2) (by omega) ?_
          rw [show 2 * (y / 2 / 2) = y / 2 by omega, ← h1]
          rwa [add_comm (n.choose (y / 2) : ℤ)]
        · have ho := odd_step hn (y / 2 / 2)
          rw [show 2 * (y / 2 / 2) + 1 = y / 2 by omega] at ho
          have h1 := ih n hn _ (2 * (y / 2 / 2)) hxa (by omega)
            ((hdown hsum).trans (by simpa using ho.neg))
          refine contra (y / 2 / 2) (by omega) ?_
          rw [show 2 * (y / 2 / 2) + 1 = y / 2 by omega, ← h1]
          exact hsum'

theorem separates_two_pow {k : ℕ} (hk : 0 < k) : Separates (2 ^ k - 1) (2 ^ k) := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have h1 : 0 < 2 ^ k := by positivity
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  intro i j hi hj hij h
  refine hij (injective_mod_two_pow k (2 ^ (k + 1) - 1) (by omega) i j (by omega) (by omega) ?_)
  have := Int.natCast_modEq_iff.2 h
  push_cast at this ⊢
  exact this

/-- For `k ≥ 3`, no modulus smaller than `2^k` separates the first half of row `2^k - 1`. -/
theorem not_separates_of_lt {k m : ℕ} (hk : 3 ≤ k) (hm0 : 0 < m) (hlt : m < 2 ^ k) :
    ¬ Separates (2 ^ k - 1) m := by
  have hN : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exact not_separates_even hN (by omega) hm0 h (by omega)
  · refine not_separates_odd ?_ hm0 h (by omega) ?_
    · rw [hN]; exact pow_dvd_pow 2 hk
    · rw [hN]
      exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 (Nat.odd_iff.2 h))

/-- **A273098, conjecture of Robert Israel (2016).** `a(2^k - 1) = 2^k` for all `k ≥ 3`. -/
theorem a273098_conjecture (k : ℕ) (hk : 3 ≤ k) : a (2 ^ k - 1) = 2 ^ k := by
  have hmem : 2 ^ k ∈ {m : ℕ | 0 < m ∧ Separates (2 ^ k - 1) m} :=
    ⟨by positivity, separates_two_pow (by omega)⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun m hm => ?_)
  by_contra hlt
  exact not_separates_of_lt hk hm.1 (not_le.1 hlt) hm.2

end PascalDiscriminator

#print axioms PascalDiscriminator.a273098_conjecture
#print axioms PascalDiscriminator.separates_two_pow
#print axioms PascalDiscriminator.not_separates_of_lt
