-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
/-
OEIS A366419 / A366420 (Albert Mukovskiy, 2023), comments:

  (B) "It appears that the number of distinct integers of the form x^n + y^n mod n^m for an
      odd n, m>1 is A121278(n)*n^(m-2)."                                  PROVED: `conjectureB`
  (A) "It appears that the number of distinct integers of the form x^(p^k) + y^(p^k) mod (p^k)^m
      for a prime p>2 and natural k is A121278(p)*p^(k-1)*p^(k*(m-2)) for m>1."
                                                      DISPROVED at p = 11, k = 2: `not_conjectureA`

A121278(n) is the number of distinct integers of the form (x^n + y^n) mod n^2, i.e. `cnt n 2`.
-/
import Mathlib

namespace SumTwoNthPowers

/-- Number of distinct integers of the form `(x^n + y^n) mod n^m`, with `x, y` in `0..n^m-1`. -/
def cnt (n m : ℕ) : ℕ :=
  ((Finset.range (n ^ m) ×ˢ Finset.range (n ^ m)).image
    fun q => (q.1 ^ n + q.2 ^ n) % n ^ m).card

/-- OEIS A121278. -/
def A121278 (n : ℕ) : ℕ := cnt n 2

/-- `z` is a sum of two `n`-th powers modulo `M`. -/
def Rep (n : ℕ) (M z : ℤ) : Prop := ∃ x y : ℤ, x ^ n + y ^ n ≡ z [ZMOD M]

lemma crt {a b : ℤ} (h : IsCoprime a b) (x y : ℤ) :
    ∃ w, w ≡ x [ZMOD a] ∧ w ≡ y [ZMOD b] := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨x * (v * b) + y * (u * a), ?_, ?_⟩
  · refine (Int.modEq_iff_dvd.2 ⟨u * (x - y), ?_⟩)
    linear_combination (-x) * huv
  · refine (Int.modEq_iff_dvd.2 ⟨v * (y - x), ?_⟩)
    linear_combination (-y) * huv

lemma sq_lt_three_pow (n : ℕ) : n ^ 2 < 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k <;> norm_num
    · rw [pow_succ 3]; nlinarith

lemma coprime_of_modEq {a w x : ℤ} (h : w ≡ x [ZMOD a]) (hx : IsCoprime x a) : IsCoprime w a := by
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 h
  have : w = x + a * (-c) := by linear_combination -hc
  rw [this]
  exact IsCoprime.add_mul_left_left hx _

/-- Modulo any divisor of `n^2` the first summand may be taken coprime to the modulus. -/
lemma exists_unit {n : ℕ} (hn : Odd n) (N : ℕ) : N ∣ n ^ 2 → ∀ x y : ℤ,
    ∃ x' y' : ℤ, IsCoprime x' N ∧ x' ^ n + y' ^ n ≡ x ^ n + y ^ n [ZMOD N] := by
  have hn0 : 0 < n := hn.pos
  induction N using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro hd x y
    have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    have key : ∀ t : ℤ, ¬ (p : ℤ) ∣ t → IsCoprime t ((p ^ e : ℕ) : ℤ) := by
      intro t ht
      push_cast
      exact ((hpp.coprime_iff_not_dvd).2 ht).symm.pow_right
    by_cases hx : (p : ℤ) ∣ x
    · by_cases hy : (p : ℤ) ∣ y
      · refine ⟨1, -1, isCoprime_one_left, ?_⟩
        have hp2 : p ≠ 2 := by
          rintro rfl
          have h2 : 2 ∣ n ^ 2 := (dvd_pow_self 2 he.ne').trans hd
          have := Nat.prime_two.dvd_of_dvd_pow h2
          obtain ⟨j, hj⟩ := hn
          omega
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hen : e ≤ n := by
          by_contra hlt
          have h1 : p ^ e ≤ n ^ 2 := Nat.le_of_dvd (by positivity) hd
          have h2 : 3 ^ n ≤ p ^ n := Nat.pow_le_pow_left hp3 n
          have h3 : p ^ n ≤ p ^ e := Nat.pow_le_pow_right (by omega) (by omega)
          have := sq_lt_three_pow n
          omega
        have hz : ∀ t : ℤ, (p : ℤ) ∣ t → ((p ^ e : ℕ) : ℤ) ∣ t ^ n := by
          intro t ht
          push_cast
          exact (pow_dvd_pow _ hen).trans (pow_dvd_pow_of_dvd ht n)
        rw [hn.neg_pow]
        refine Int.modEq_iff_dvd.2 ?_
        simpa using dvd_add (hz x hx) (hz y hy)
      · exact ⟨y, x, key y hy, by rw [add_comm]⟩
    · exact ⟨x, y, key x hx, Int.ModEq.refl _⟩
  | zero => intro h; have := Nat.eq_zero_of_zero_dvd h; simp at this; omega
  | one => intro _ x y; exact ⟨x, y, by simpa using isCoprime_one_right, Int.ModEq.refl _⟩
  | coprime a b ha hb hab iha ihb =>
    intro hd x y
    obtain ⟨x1, y1, c1, e1⟩ := iha ((dvd_mul_right a b).trans hd) x y
    obtain ⟨x2, y2, c2, e2⟩ := ihb ((dvd_mul_left b a).trans hd) x y
    have hc : IsCoprime (a : ℤ) b := Nat.isCoprime_iff_coprime.2 hab
    obtain ⟨X, hX1, hX2⟩ := crt hc x1 x2
    obtain ⟨Y, hY1, hY2⟩ := crt hc y1 y2
    refine ⟨X, Y, ?_, ?_⟩
    · push_cast
      exact (coprime_of_modEq hX1 c1).mul_right (coprime_of_modEq hX2 c2)
    · push_cast
      refine (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hab)).1 ⟨?_, ?_⟩
      · exact ((hX1.pow n).add (hY1.pow n)).trans e1
      · exact ((hX2.pow n).add (hY2.pow n)).trans e2

lemma expand (x h : ℤ) (k : ℕ) : ∃ c : ℤ, (x + h) ^ (k + 2) =
    x ^ (k + 2) + ((k + 2 : ℕ) : ℤ) * x ^ (k + 1) * h +
      ((k + 2).choose 2 : ℤ) * x ^ k * h ^ 2 + c * h ^ 3 := by
  induction k with
  | zero => exact ⟨0, by simp; ring⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * (x + h) + ((k + 2).choose 2 : ℤ) * x ^ k, ?_⟩
    have h2 : (k + 1 + 2).choose 2 = (k + 2) + (k + 2).choose 2 := by
      rw [show k + 1 + 2 = (k + 2) + 1 by ring, Nat.choose_succ_succ' (k + 2) 1,
        Nat.choose_one_right]
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, pow_succ, hc,
      show (k + 2) + 1 = k + 1 + 2 by ring, h2]
    push_cast
    ring

/-- One lifting step: from modulus `n^(l+2)` to `n^(l+3)`, moving only `x`. -/
lemma lift_step {n : ℕ} (hn : Odd n) (l : ℕ) {x y z : ℤ} (hx : IsCoprime x n)
    (h : x ^ n + y ^ n ≡ z [ZMOD (n : ℤ) ^ (l + 2)]) :
    ∃ x' : ℤ, IsCoprime x' n ∧ x' ^ n + y ^ n ≡ z [ZMOD (n : ℤ) ^ (l + 3)] := by
  obtain ⟨j, hj⟩ := hn
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · obtain rfl : n = 1 := by omega
    exact ⟨x, hx, by simpa using Int.modEq_one⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 h
  obtain ⟨a, b, hab⟩ : IsCoprime (x ^ (k + 1)) ((k + 2 : ℕ) : ℤ) := hx.pow_left
  have hch : (k + 2).choose 2 = (k + 2) * j := by
    rw [Nat.choose_two_right, show k + 2 - 1 = 2 * j by omega,
      show (k + 2) * (2 * j) = 2 * ((k + 2) * j) by ring, Nat.mul_div_cancel_left _ two_pos]
  obtain ⟨c, hc⟩ := expand x (((k + 2 : ℕ) : ℤ) ^ (l + 1) * (t * a)) k
  rw [hch] at hc
  generalize hN : ((k + 2 : ℕ) : ℤ) = N at *
  have hN' : (k : ℤ) + 2 = N := by rw [← hN]; push_cast; ring
  refine ⟨x + N ^ (l + 1) * (t * a), ?_, ?_⟩
  · have := IsCoprime.add_mul_left_left hx (N ^ l * (t * a))
    rwa [show x + N * (N ^ l * (t * a)) = x + N ^ (l + 1) * (t * a) by ring] at this
  · refine Int.modEq_iff_dvd.2 ⟨t * b - j * x ^ k * N ^ l * (t * a) ^ 2 -
      c * N ^ (2 * l) * (t * a) ^ 3, ?_⟩
    rw [hc]
    push_cast
    rw [hN']
    linear_combination ht + (-(N ^ (l + 2) * t)) * hab

lemma rep_lift {n : ℕ} (hn : Odd n) {z : ℤ} (h : Rep n ((n : ℤ) ^ 2) z) (l : ℕ) :
    Rep n ((n : ℤ) ^ (l + 2)) z := by
  obtain ⟨x, y, hxy⟩ := h
  obtain ⟨x', y', hc, h'⟩ := exists_unit hn (n ^ 2) dvd_rfl x y
  push_cast at hc h'
  have hcn : IsCoprime x' n := (IsCoprime.pow_right_iff two_pos).1 hc
  have : ∀ l : ℕ, ∃ X : ℤ, IsCoprime X n ∧ X ^ n + y' ^ n ≡ z [ZMOD (n : ℤ) ^ (l + 2)] := by
    intro l
    induction l with
    | zero => exact ⟨x', hcn, h'.trans hxy⟩
    | succ l ih =>
      obtain ⟨X, hX, hz⟩ := ih
      exact lift_step hn l hX hz
  obtain ⟨X, -, hX⟩ := this l
  exact ⟨X, y', hX⟩

/-- The residues counted by `cnt` are exactly the sums of two `n`-th powers of integers. -/
lemma mem_image_iff {n m : ℕ} (hn : 0 < n) (r : ℕ) :
    r ∈ ((Finset.range (n ^ m) ×ˢ Finset.range (n ^ m)).image
      fun q => (q.1 ^ n + q.2 ^ n) % n ^ m) ↔ r < n ^ m ∧ Rep n ((n : ℤ) ^ m) r := by
  have hM : 0 < n ^ m := by positivity
  have hMz : (0 : ℤ) < (n : ℤ) ^ m := by positivity
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨x, y, -, rfl⟩
    refine ⟨Nat.mod_lt _ hM, x, y, ?_⟩
    push_cast
    exact (Int.mod_modEq _ _).symm
  · rintro ⟨hr, x, y, h⟩
    have cast : ∀ t : ℤ, ((t % (n : ℤ) ^ m).toNat : ℤ) = t % (n : ℤ) ^ m := fun t =>
      Int.toNat_of_nonneg (Int.emod_nonneg _ hMz.ne')
    have lt : ∀ t : ℤ, (t % (n : ℤ) ^ m).toNat < n ^ m := by
      intro t
      have := Int.emod_lt_of_pos t hMz
      rw [← cast t] at this
      exact_mod_cast this
    refine ⟨_, _, ⟨lt x, lt y⟩, ?_⟩
    rw [← Nat.mod_eq_of_lt hr]
    refine (Int.natCast_modEq_iff (n := n ^ m)).1 ?_
    push_cast
    rw [cast, cast]
    exact (((Int.mod_modEq x _).pow n).add ((Int.mod_modEq y _).pow n)).trans h

/-- `cnt` equals the number of distinct integers `(x^n + y^n) mod n^m` over all integers `x, y`. -/
theorem cnt_eq_ncard {n : ℕ} (hn : 0 < n) (m : ℕ) :
    cnt n m = {r : ℤ | ∃ x y : ℤ, r = (x ^ n + y ^ n) % (n : ℤ) ^ m}.ncard := by
  have hMz : (0 : ℤ) < (n : ℤ) ^ m := by positivity
  rw [cnt, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Nat.cast_injective (β := ℤ)]
  congr 1
  ext r
  simp only [Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hlt, x, y, h⟩ := (mem_image_iff hn s).1 hs
    refine ⟨x, y, ?_⟩
    rw [h.eq, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
  · rintro ⟨x, y, rfl⟩
    have h0 := Int.emod_nonneg (x ^ n + y ^ n) hMz.ne'
    have h1 := Int.emod_lt_of_pos (x ^ n + y ^ n) hMz
    lift (x ^ n + y ^ n) % (n : ℤ) ^ m to ℕ using h0 with s hs
    exact ⟨s, (mem_image_iff hn s).2 ⟨by exact_mod_cast h1, x, y, by
      rw [hs]; exact (Int.mod_modEq _ _).symm⟩, rfl⟩

open Classical in
lemma cnt_eq_count {n : ℕ} (hn : 0 < n) (m : ℕ) :
    cnt n m = Nat.count (fun r : ℕ => Rep n ((n : ℤ) ^ m) r) (n ^ m) := by
  rw [Nat.count_eq_card_filter_range, cnt]
  congr 1
  ext r
  rw [mem_image_iff hn, Finset.mem_filter, Finset.mem_range]

open Classical in
lemma count_periodic {P : ℕ → Prop} {a : ℕ} (hP : ∀ r, P (a + r) ↔ P r) (k : ℕ) :
    Nat.count P (a * k) = Nat.count P a * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a * (k + 1) = a + a * k by ring, Nat.count_add]
    simp only [hP]
    rw [ih]
    ring

/-- Conjecture (B) of A366419 and A366420. -/
theorem conjectureB (n m : ℕ) (hn : Odd n) (hm : 1 < m) :
    cnt n m = A121278 n * n ^ (m - 2) := by
  classical
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
  have hiff : ∀ r : ℕ, Rep n ((n : ℤ) ^ (l + 2)) r ↔ Rep n ((n : ℤ) ^ 2) r := fun r =>
    ⟨fun ⟨x, y, h⟩ => ⟨x, y, h.of_dvd (pow_dvd_pow _ (by omega))⟩, fun h => rep_lift hn h l⟩
  rw [A121278, cnt_eq_count hn.pos, cnt_eq_count hn.pos]
  simp only [hiff]
  rw [show n ^ (l + 2) = n ^ 2 * n ^ l by ring, count_periodic, Nat.add_sub_cancel]
  intro r
  have h : ((n ^ 2 + r : ℕ) : ℤ) ≡ r [ZMOD (n : ℤ) ^ 2] := by
    push_cast
    exact Int.add_modEq_left
  exact ⟨fun ⟨x, y, e⟩ => ⟨x, y, e.trans h⟩, fun ⟨x, y, e⟩ => ⟨x, y, e.trans h.symm⟩⟩

/-- Pairs whose values `(x^121 + y^121) mod 121^2` are strictly increasing: 671 distinct values. -/
def witnesses : List (ℕ × ℕ) := [
  (0,0),(1,0),(1,1),(64,60),(63,62),(50,50),(53,50),(54,47),(102,0),(56,47),(53,53),(54,51),
  (106,0),(56,51),(47,36),(47,40),(51,40),(15,13),(16,15),(19,13),(19,16),(6,4),(9,4),(8,6),
  (10,2),(13,0),(12,2),(9,8),(10,5),(16,0),(12,5),(61,54),(116,0),(61,56),(58,57),(64,54),(119,0),
  (64,56),(60,58),(62,57),(62,60),(50,47),(53,47),(51,50),(53,51),(26,15),(26,19),(30,19),(15,10),
  (26,0),(15,12),(13,13),(19,10),(30,0),(19,12),(16,13),(16,16),(4,3),(6,2),(65,65),(10,0),(6,5),
  (12,0),(12,1),(9,5),(8,7),(61,50),(61,53),(58,54),(113,0),(58,56),(64,53),(62,54),(117,0),
  (62,56),(47,47),(51,47),(51,51),(24,15),(26,16),(24,19),(27,19),(15,6),(15,9),(17,8),(13,10),
  (24,0),(13,12),(19,9),(16,10),(27,0),(16,12),(65,61),(6,0),(6,1),(3,2),(65,64),(9,0),(9,1),
  (5,3),(7,2),(7,5),(58,50),(58,53),(61,51),(62,53),(26,26),(30,26),(30,30),(21,15),(37,0),
  (23,15),(24,13),(21,19),(41,0),(23,19),(24,16),(27,16),(14,4),(13,6),(10,10),(21,0),(12,10),
  (23,0),(12,12),(16,9),(18,8),(61,61),(64,61),(65,58),(3,0),(3,1),(64,64),(65,62),(7,0),(7,1),
  (58,47),(58,51),(62,51),(26,24),(27,26),(30,24),(30,27),(17,15),(20,15),(19,17),(21,13),(35,0),
  (23,13),(20,19),(21,16),(38,0),(23,16),(10,6),(17,0),(12,6),(13,3),(10,9),(20,0),(12,9),(14,5),
  (13,7),(16,7),(61,58),(64,58),(62,61),(64,62),(37,26),(37,30),(41,30),(26,21),(48,0),(26,23),
  (24,24),(30,21),(52,0),(30,23),(27,24),(27,27),(15,14),(17,13),(21,10),(32,0),(17,16),(34,0),
  (23,12),(20,16),(19,18),(6,6),(9,6),(10,3),(14,0),(12,3),(9,9),(10,7),(18,0),(12,7),(58,58),
  (62,58),(62,62),(35,26),(37,27),(35,30),(38,30),(26,17),(26,20),(28,19),(24,21),(46,0),(24,23),
  (30,20),(27,21),(49,0),(27,23),(17,10),(28,0),(17,12),(14,13),(20,10),(31,0),(20,12),(16,14),
  (18,13),(18,16),(6,3),(9,3),(7,6),(9,7),(37,37),(41,37),(41,41),(32,26),(59,0),(34,26),(35,24),
  (32,30),(63,0),(34,30),(35,27),(38,27),(25,15),(24,17),(21,21),(43,0),(23,21),(45,0),(23,23),
  (27,20),(29,19),(17,6),(17,9),(14,10),(25,0),(14,12),(20,9),(18,10),(29,0),(18,12),(3,3),(7,3),
  (7,7),(37,35),(38,37),(41,35),(41,38),(28,26),(31,26),(30,28),(32,24),(57,0),(34,24),(31,30),
  (32,27),(60,0),(34,27),(21,17),(39,0),(23,17),(24,14),(21,20),(42,0),(23,20),(25,16),(24,18),
  (27,18),(14,6),(14,9),(17,7),(18,9),(48,37),(48,41),(52,41),(37,32),(70,0),(37,34),(35,35),
  (41,32),(74,0),(41,34),(38,35),(38,38),(26,25),(28,24),(32,21),(54,0),(28,27),(56,0),(34,23),
  (31,27),(30,29),(17,17),(20,17),(21,14),(36,0),(23,14),(20,20),(21,18),(40,0),(23,18),(14,3),
  (14,7),(18,7),(46,37),(48,38),(46,41),(49,41),(37,28),(37,31),(39,30),(35,32),(68,0),(35,34),
  (41,31),(38,32),(71,0),(38,34),(28,21),(50,0),(28,23),(25,24),(31,21),(53,0),(31,23),(27,25),
  (29,24),(29,27),(17,14),(20,14),(18,17),(20,18),(48,48),(52,48),(52,52),(43,37),(81,0),(45,37),
  (46,35),(43,41),(85,0),(45,41),(46,38),(49,38),(36,26),(35,28),(32,32),(65,0),(34,32),(67,0),
  (34,34),(38,31),(40,30),(28,17),(28,20),(25,21),(47,0),(25,23),(31,20),(29,21),(51,0),(29,23),
  (14,14),(18,14),(18,18),(48,46),(49,48),(52,46),(52,49),(39,37),(42,37),(41,39),(43,35),(79,0),
  (45,35),(42,41),(43,38),(82,0),(45,38),(32,28),(61,0),(34,28),(35,25),(32,31),(64,0),(34,31),
  (36,27),(35,29),(38,29),(25,17),(25,20),(28,18),(29,20),(59,48),(59,52),(63,52),(48,43),(92,0),
  (48,45),(46,46),(52,43),(96,0),(52,45),(49,46),(49,49),(37,36),(39,35),(43,32),(76,0),(39,38),
  (78,0),(45,34),(42,38),(41,40),(28,28),(31,28),(32,25),(58,0),(34,25),(31,31),(32,29),(62,0),
  (34,29),(25,14),(25,18),(29,18),(57,48),(59,49),(57,52),(60,52),(48,39),(48,42),(50,41),(46,43),
  (90,0),(46,45),(52,42),(49,43),(93,0),(49,45),(39,32),(72,0),(39,34),(36,35),(42,32),(75,0),
  (42,34),(38,36),(40,35),(40,38),(28,25),(31,25),(29,28),(31,29),(59,59),(63,59),(63,63),(54,48),
  (103,0),(56,48),(57,46),(54,52),(107,0),(56,52),(57,49),(60,49),(47,37),(46,39),(43,43),(87,0),
  (45,43),(89,0),(45,45),(49,42),(51,41),(39,28),(39,31),(36,32),(69,0),(36,34),(42,31),(40,32),
  (73,0),(40,34),(25,25),(29,25),(29,29),(59,57),(60,59),(63,57),(63,60),(50,48),(53,48),(52,50),
  (54,46),(101,0),(56,46),(53,52),(54,49),(104,0),(56,49),(43,39),(83,0),(45,39),(46,36),(43,42),
  (86,0),(45,42),(47,38),(46,40),(49,40),(36,28),(36,31),(39,29),(40,31),(4,4),(8,4),(8,8),
  (59,54),(114,0),(59,56),(57,57),(63,54),(118,0),(63,56),(60,57),(60,60),(48,47),(50,46),(54,43),
  (98,0),(50,49),(100,0),(56,45),(53,49),(52,51),(39,39),(42,39),(43,36),(80,0),(45,36),(42,42),
  (43,40),(84,0),(45,40),(36,25),(36,29),(40,29),(4,2),(5,4),(8,2),(8,5),(59,50),(59,53),(61,52),
  (57,54),(112,0),(57,56),(63,53),(60,54),(115,0),(60,56),(50,43),(94,0),(50,45),(47,46),(53,43),
  (97,0),(53,45),(49,47),(51,46),(51,49),(39,36),(42,36),(40,39),(42,40),(15,4),(15,8),(19,8),
  (65,59),(4,0),(4,1),(2,2),(65,63),(8,0),(8,1),(5,2),(5,5),(58,48),(57,50),(54,54),(109,0),
  (56,54),(111,0),(56,56),(60,53),(62,52),(50,39),(50,42),(47,43),(91,0),(47,45),(53,42),(51,43),
  (95,0),(51,45),(36,36),(40,36),(40,40),(13,4),(15,5),(13,8),(16,8),(61,59),(64,59),(63,61),
  (65,57),(2,0),(2,1),(64,63),(65,60),(5,0),(5,1),(54,50),(105,0),(56,50),(57,47),(54,53),(108,0),
  (56,53),(58,49),(57,51),(60,51),(47,39),(47,42),(50,40),(51,42),(15,15),(19,15),(19,19),(10,4),
  (15,0),(12,4),(13,2),(10,8),(19,0),(12,8),(13,5),(16,5),(59,58),(61,57),(65,54),(120,0)]

/-- A list of pairs with strictly increasing values bounds `cnt` from below. -/
lemma length_le_cnt (n m : ℕ) (W : List (ℕ × ℕ))
    (hs : (W.map fun q => (q.1 ^ n + q.2 ^ n) % n ^ m).IsChain (· < ·))
    (hr : ∀ q ∈ W, q.1 < n ^ m ∧ q.2 < n ^ m) : W.length ≤ cnt n m := by
  have hs' := List.isChain_iff_pairwise.1 hs
  rw [← List.length_map (f := fun q : ℕ × ℕ => (q.1 ^ n + q.2 ^ n) % n ^ m),
    ← List.toFinset_card_of_nodup (hs'.imp fun h => h.ne), cnt]
  refine Finset.card_le_card fun r hr' => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hr')
  exact Finset.mem_image.2 ⟨q, Finset.mem_product.2
    ⟨Finset.mem_range.2 (hr q hq).1, Finset.mem_range.2 (hr q hq).2⟩, rfl⟩

lemma le_cnt_121 : 671 ≤ cnt 121 2 :=
  calc 671 = witnesses.length := by decide +kernel
    _ ≤ cnt 121 2 := length_le_cnt 121 2 witnesses (by decide +kernel) (by decide +kernel)

/-- As noted on A121278, `x, y` in `0..n-1` suffice modulo `n^2`. -/
lemma A121278_eq {n : ℕ} (hn : 0 < n) : A121278 n =
    ((Finset.range n ×ˢ Finset.range n).image fun q => (q.1 ^ n + q.2 ^ n) % n ^ 2).card := by
  have key : ∀ x : ℕ, (x % n) ^ n ≡ x ^ n [MOD n ^ 2] := by
    intro x
    have h : (n : ℤ) ∣ (x : ℤ) - ((x % n : ℕ) : ℤ) := by
      push_cast
      exact Int.dvd_self_sub_emod
    have := dvd_sub_pow_of_dvd_sub h 1
    refine (Int.natCast_modEq_iff).1 (Int.modEq_iff_dvd.2 ?_)
    push_cast at this ⊢
    simpa using this
  have hle : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  rw [A121278, cnt]
  congr 1
  refine Finset.Subset.antisymm (fun r hr => ?_) (Finset.image_subset_image
    (Finset.product_subset_product (Finset.range_mono hle) (Finset.range_mono hle)))
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hr
  exact Finset.mem_image.2 ⟨(q.1 % n, q.2 % n), Finset.mem_product.2
    ⟨Finset.mem_range.2 (Nat.mod_lt _ hn), Finset.mem_range.2 (Nat.mod_lt _ hn)⟩,
    (key q.1).add (key q.2)⟩

lemma cnt_11 : A121278 11 = 51 := by
  rw [A121278_eq (by norm_num)]
  decide +kernel

/-- Conjecture (A) of A366419 and A366420, literally. -/
def ConjectureA : Prop := ∀ p k m : ℕ, p.Prime → 2 < p → 0 < k → 1 < m →
  cnt (p ^ k) m = A121278 p * p ^ (k - 1) * p ^ (k * (m - 2))

/-- (A) fails at `p = 11, k = 2` for every `m > 1`. -/
theorem conjectureA_fails_at_11_2 (m : ℕ) (hm : 1 < m) :
    A121278 11 * 11 ^ (2 - 1) * 11 ^ (2 * (m - 2)) < cnt (11 ^ 2) m := by
  rw [conjectureB (11 ^ 2) m (by decide) hm, cnt_11, ← pow_mul]
  have h : 671 ≤ A121278 (11 ^ 2) := le_cnt_121
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

theorem not_conjectureA : ¬ ConjectureA := fun h =>
  (conjectureA_fails_at_11_2 2 (by norm_num)).ne' (h 11 2 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num))

end SumTwoNthPowers

#print axioms SumTwoNthPowers.conjectureB
#print axioms SumTwoNthPowers.cnt_eq_ncard
#print axioms SumTwoNthPowers.conjectureA_fails_at_11_2
#print axioms SumTwoNthPowers.not_conjectureA
