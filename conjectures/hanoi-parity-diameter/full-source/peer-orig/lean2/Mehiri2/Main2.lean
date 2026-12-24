/-
  Assembly: the integer chain (levels 0..13), the symbolic chain (all levels ≥ 13), and Conjecture 2.
-/
import Mehiri2.StepSound
import Mehiri2.IntInst
import Mehiri2.SymOK
import Mehiri2.CompInv
import Mehiri2.Final
import Mehiri2.Run.I1
import Mehiri2.Run.I2
import Mehiri2.Run.I3
import Mehiri2.Run.I4
import Mehiri2.Run.I5
import Mehiri2.Run.I6
import Mehiri2.Run.I7
import Mehiri2.Run.I8
import Mehiri2.Run.I9
import Mehiri2.Run.I10
import Mehiri2.Run.I11
import Mehiri2.Run.I12
import Mehiri2.Run.I13
import Mehiri2.Run.S0
import Mehiri2.Run.S1
import Mehiri2.Run.S2
import Mehiri2.Run.S3
import Mehiri2.Run.S4
import Mehiri2.Run.S5

namespace Mehiri

/-- Proposition E (`step_sound'`, with the E-tables discharged by Lemma E3). -/
theorem step_of {V : Type} (I : Inst V) (ev : V → ℚ) (m : ℕ) (hm : 1 ≤ m) (hI : InstOK I ev m)
    (prev cur : Tbl V) (hp : TblOK ev (m - 1) prev) (hc : checkStep I m prev cur = true) :
    TblOK ev m cur :=
  step_sound' I ev m hm hI prev cur hp hc

theorem prX_nil (X : ℕ) : prX X [] = [] := by simp [prX, proj]

theorem tblInt0_ok : TblOK (fun v : ℕ => (v : ℚ)) 0 tblInt0 := by
  have key : ∀ (z : List Peg) D h, z.length = 0 → ∀ c,
      PsiOK (fun v : ℕ => (v : ℚ)) [([], [⟨0, ⟨[], 0⟩, []⟩])] h c (prX 0 z) D →
      True := fun _ _ _ _ _ _ => trivial
  clear key
  constructor
  · intro z D _ hz _ _
    obtain rfl : z = [] := List.eq_nil_of_length_eq_zero hz
    exact ⟨⟨0, ⟨[], 0⟩, []⟩, by simp [tblInt0, Prof.get, prX_nil], 0,
      by simp only [prX_nil, List.drop_nil]; exact EW.nil [], by simp⟩
  · intro z D _ hz _ _
    obtain rfl : z = [] := List.eq_nil_of_length_eq_zero hz
    exact ⟨⟨0, ⟨[], 0⟩, []⟩, by simp [tblInt0, Prof.get, prX_nil], 0,
      by simp only [prX_nil, List.drop_nil]; exact EW.nil [], by simp⟩
  · intro z D _ hz _ _
    obtain rfl : z = [] := List.eq_nil_of_length_eq_zero hz
    exact ⟨⟨0, ⟨[], 0⟩, []⟩, by simp [tblInt0, Prof.get, prX_nil], 0,
      by simp only [prX_nil, List.drop_nil]; exact EW.nil [], by simp⟩
  · intro D _; simp [tblInt0]
  · intro D _; simp [tblInt0]

def tblI : ℕ → Tbl ℕ
  | 0 => tblInt0
  | 1 => tblInt1
  | 2 => tblInt2
  | 3 => tblInt3
  | 4 => tblInt4
  | 5 => tblInt5
  | 6 => tblInt6
  | 7 => tblInt7
  | 8 => tblInt8
  | 9 => tblInt9
  | 10 => tblInt10
  | 11 => tblInt11
  | 12 => tblInt12
  | _ => tblInt13

/-- **Integer levels 0..13**: the tables of anchors.json satisfy their claims. -/
theorem intOK : ∀ m, m ≤ 13 → TblOK (fun v : ℕ => (v : ℚ)) m (tblI m) := by
  have h0 := tblInt0_ok
  have h1 := step_of (instN 1) _ 1 (by decide) (instN_ok 1) tblInt0 tblInt1 h0 chkInt1
  have h2 := step_of (instN 2) _ 2 (by decide) (instN_ok 2) tblInt1 tblInt2 h1 chkInt2
  have h3 := step_of (instN 3) _ 3 (by decide) (instN_ok 3) tblInt2 tblInt3 h2 chkInt3
  have h4 := step_of (instN 4) _ 4 (by decide) (instN_ok 4) tblInt3 tblInt4 h3 chkInt4
  have h5 := step_of (instN 5) _ 5 (by decide) (instN_ok 5) tblInt4 tblInt5 h4 chkInt5
  have h6 := step_of (instN 6) _ 6 (by decide) (instN_ok 6) tblInt5 tblInt6 h5 chkInt6
  have h7 := step_of (instN 7) _ 7 (by decide) (instN_ok 7) tblInt6 tblInt7 h6 chkInt7
  have h8 := step_of (instN 8) _ 8 (by decide) (instN_ok 8) tblInt7 tblInt8 h7 chkInt8
  have h9 := step_of (instN 9) _ 9 (by decide) (instN_ok 9) tblInt8 tblInt9 h8 chkInt9
  have h10 := step_of (instN 10) _ 10 (by decide) (instN_ok 10) tblInt9 tblInt10 h9 chkInt10
  have h11 := step_of (instN 11) _ 11 (by decide) (instN_ok 11) tblInt10 tblInt11 h10 chkInt11
  have h12 := step_of (instN 12) _ 12 (by decide) (instN_ok 12) tblInt11 tblInt12 h11 chkInt12
  have h13 := step_of (instN 13) _ 13 (by decide) (instN_ok 13) tblInt12 tblInt13 h12 chkInt13
  intro m hm
  interval_cases m
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13

theorem shift_iter {V : Type} (I : Inst V) (m0 : ℕ) (h4 : 4 ≤ m0) (p c : Tbl V) :
    ∀ t, checkStep I (m0 + 2 * t) p c = checkStep I m0 p c
  | 0 => rfl
  | t + 1 => by
      rw [show m0 + 2 * (t + 1) = (m0 + 2 * t) + 2 by ring, checkStep_shift I _ (by omega), shift_iter I m0 h4 p c t]

theorem chkSym_all (m : ℕ) (hm : 14 ≤ m) :
    checkStep (instS (m % 2)) m (prevSym (m % 6)) (tblSym (m % 6)) = true := by
  have key : ∀ r, r < 6 → m % 6 = r → checkStep (instS ((14 + r % 2) % 2)) (14 + r % 2) (prevSym r) (tblSym r) = true →
      checkStep (instS (m % 2)) m (prevSym (m % 6)) (tblSym (m % 6)) = true := by
    intro r _ hr h
    have hpar : m % 2 = (14 + r % 2) % 2 := by omega
    obtain ⟨t, ht⟩ : ∃ t, m = 14 + r % 2 + 2 * t := ⟨(m - 14 - r % 2) / 2, by omega⟩
    rw [hr, hpar, ht, shift_iter _ _ (by omega)]
    exact h
  have h6 : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  rcases h6 with hr | hr | hr | hr | hr | hr
  · exact key 0 (by norm_num) hr chkSym0
  · exact key 1 (by norm_num) hr chkSym1
  · exact key 2 (by norm_num) hr chkSym2
  · exact key 3 (by norm_num) hr chkSym3
  · exact key 4 (by norm_num) hr chkSym4
  · exact key 5 (by norm_num) hr chkSym5

/-- **All levels ≥ 13**: the closed-form tables satisfy their claims at `k = ⌊m/2⌋`. -/
theorem symOK : ∀ j, TblOK (evF ((13 + j) / 2)) (13 + j) (tblSym ((13 + j) % 6))
  | 0 => tblOK_junction (intOK 13 (by norm_num))
  | j + 1 => by
      have ih := symOK j
      have hprev : TblOK (evF ((13 + (j + 1)) / 2)) (13 + (j + 1) - 1) (prevSym ((13 + (j + 1)) % 6)) := by
        rw [show 13 + (j + 1) - 1 = 13 + j by omega]
        unfold prevSym
        have hr : ((13 + (j + 1)) % 6 + 5) % 6 = (13 + j) % 6 := by omega
        split_ifs with he
        · rw [hr, show (13 + (j + 1)) / 2 = (13 + j) / 2 + 1 by omega]
          exact tblOK_shift (evenSym _) ih
        · rw [hr, show (13 + (j + 1)) / 2 = (13 + j) / 2 by omega]
          exact ih
      exact step_of (instS ((13 + (j + 1)) % 2)) _ (13 + (j + 1)) (by omega) (instS_ok _ (by omega)) _ _ hprev
        (chkSym_all _ (by omega))

theorem lower_B (n : ℕ) : b n ≤ B n := by
  by_cases hn : n ≤ 13
  · have h := (intOK n hn).β (B n) (reach_B n)
    have e : ((tblI n).β : ℚ) = b n := by interval_cases n <;> decide
    exact_mod_cast e ▸ h
  · obtain ⟨j, rfl⟩ : ∃ j, n = 13 + j := ⟨n - 13, by omega⟩
    have h := (symOK j).β (B (13 + j)) (reach_B _)
    rw [beta_closed _ (by omega)] at h
    exact_mod_cast h

theorem lower_obj (n : ℕ) (D' : ℕ) (hD : Reach allowed (start n) (tgtObj n) D') :
    (if n % 2 = 1 then c n else d n) ≤ D' := by
  by_cases hn : n ≤ 13
  · have h := (intOK n hn).obj D' hD
    have e : ((tblI n).obj : ℚ) = (if n % 2 = 1 then c n else d n : ℕ) := by interval_cases n <;> decide
    exact_mod_cast e ▸ h
  · obtain ⟨j, rfl⟩ : ∃ j, n = 13 + j := ⟨n - 13, by omega⟩
    have h := (symOK j).obj D' hD
    rw [obj_closed _ (by omega)] at h
    exact_mod_cast h

/-- **Mehiri's Conjecture 2** (arXiv:2510.22361): the candidate values of the paper are optimal for all four
objectives and every `n`. -/
theorem conjecture2 : Conjecture2 := by
  apply conj2_of_lower lower_B
  · intro n hn
    have h := lower_obj n (C n) (by unfold tgtObj; rw [if_pos hn]; exact reach_C n)
    rwa [if_pos hn] at h
  · intro n hn
    have h := lower_obj n (D n) (by unfold tgtObj; rw [if_neg (by omega)]; exact reach_D n)
    rwa [if_neg (by omega)] at h

end Mehiri
