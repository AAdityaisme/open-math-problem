import Mehiri2.FormsT0
import Mehiri2.FormsT1
import Mehiri2.FormsT2
import Mehiri2.FormsT3
import Mehiri2.FormsK0
import Mehiri2.FormsK1
import Mehiri2.FormsK2
import Mehiri2.FormsK3
import Mehiri2.FormsK4
import Mathlib.Tactic.IntervalCases
namespace Mehiri
theorem twLit1_eq : twTabRec NN 8 1 = twLit1 := by
  rw [twTabRec, twLit0_eq, twLit1_step]
theorem twLit2_eq : twTabRec NN 8 2 = twLit2 := by
  rw [twTabRec, twLit1_eq, twLit2_step]
theorem twLit3_eq : twTabRec NN 8 3 = twLit3 := by
  rw [twTabRec, twLit2_eq, twLit3_step]
theorem twLit4_eq : twTabRec NN 8 4 = twLit4 := by
  rw [twTabRec, twLit3_eq, twLit4_step]
theorem twTabRec4 : twTabRec NN 8 4 = mkTw NN 8 (twVal 4) := by
  rw [twLit4_eq]; decide +kernel
def stepKeys : List (Fin 3 × Fin 3 × ℕ) := [(0, 0, 0), (0, 0, 1), (0, 0, 3), (0, 0, 5), (0, 0, 7), (0, 1, 0), (0, 2, 0), (0, 2, 2), (0, 2, 4), (0, 2, 6), (0, 2, 8), (1, 0, 0), (1, 1, 0), (1, 2, 0), (2, 0, 0), (2, 0, 2), (2, 0, 4), (2, 0, 6), (2, 0, 8), (2, 1, 0), (2, 2, 0), (2, 2, 1), (2, 2, 3), (2, 2, 5), (2, 2, 7)]
theorem stepKeys_mem : ∀ (a b : Fin 3) (r : Fin 9), (!twKey a b r.val || stepKeys.any (fun k => decide (k = (a, b, r.val)))) = true := by
  decide
theorem stepChk_spec (a b : Fin 3) (r : ℕ) (hk : twKey a b r = true) (hr : r ≤ 8) :
    (NF 5).le (twEnt 0 a b r) (stepLb a b r) = true := by
  have h : (a, b, r) ∈ stepKeys := by
    have h := stepKeys_mem a b ⟨r, by omega⟩
    simpa [hk] using h
  simp only [stepKeys, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact stepK_0_0_0
  · exact stepK_0_0_1
  · exact stepK_0_0_3
  · exact stepK_0_0_5
  · exact stepK_0_0_7
  · exact stepK_0_1_0
  · exact stepK_0_2_0
  · exact stepK_0_2_2
  · exact stepK_0_2_4
  · exact stepK_0_2_6
  · exact stepK_0_2_8
  · exact stepK_1_0_0
  · exact stepK_1_1_0
  · exact stepK_1_2_0
  · exact stepK_2_0_0
  · exact stepK_2_0_2
  · exact stepK_2_0_4
  · exact stepK_2_0_6
  · exact stepK_2_0_8
  · exact stepK_2_1_0
  · exact stepK_2_2_0
  · exact stepK_2_2_1
  · exact stepK_2_2_3
  · exact stepK_2_2_5
  · exact stepK_2_2_7


/-! ## Lemma E2 -/

theorem E2 : ∀ n, 4 ≤ n → ∀ a b r L, twKey a b r = true → r ≤ 8 →
    EW (rep n a) (altList a r) (rep n b) L → (twVal n a b r : ℚ) ≤ L := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro a b r L hk hr hw
    have h := twTabRec_sound NN (fun v : ℕ => (v : ℚ)) NN_ok 8 4 a b r L hw
    rw [twTabRec4, twGet_mkTw_eq, if_pos ⟨hk, hr⟩] at h
    exact h
  | succ n hn ih =>
    intro a b r L hk hr hw
    have hok := NF_ok 5 (n + 1) (by omega)
    have htw : TwOK (evF (n + 1)) (NF 5) (twForm (-1)) n := by
      have e : (((n + 1 : ℕ) : ℤ) + -1).toNat = n := by omega
      have := twForm_ok_of 5 (n + 1) (-1) (by omega) (by norm_num) (by rw [e]; exact ih)
      rwa [e] at this
    have horc : OrcOK (evF (n + 1)) stepOrc (n + 1) := by
      intro d a' es b' L' _ hw'
      by_cases hd1 : d = 1
      · subst hd1
        simp only [stepOrc]
        exact twLook_sound (NF 5) (evF (n + 1)) hok _ n htw a' es b' L' (by simpa using hw')
      · simp only [stepOrc, if_neg hd1]
        exact ev_zero_le (NF 5) (evF (n + 1)) hok L'
    have hlb := lbW_sound (NF 5) (evF (n + 1)) hok stepOrc (n + 1) horc 1 0 ⟨[a], a⟩ (altList a r)
      ⟨[b], b⟩ L (Nat.zero_le _) (by simp) (by simp)
      (by simpa [Shape.cfg, List.replicate_succ] using hw)
    have hle := hok.le _ _ (stepChk_spec a b r hk hr)
    rw [evF_twEnt (n + 1) 0 (by norm_num) (by omega)] at hle
    have e : (((n + 1 : ℕ) : ℤ) + 0).toNat = n + 1 := by omega
    rw [e] at hle
    exact le_trans hle hlb

set_option linter.unusedVariables false in
/-- the form tables are sound tower tables at every height `k + s ≥ 4` (for symbolic heights);
`hk` is not needed (the table lookup only uses `zero`) but kept for the interface. -/
theorem twForm_ok (K0 k : ℕ) (s : ℤ) (hk : K0 ≤ k) (h4 : 4 ≤ (k : ℤ) + s) (h8 : -8 ≤ s) :
    TwOK (evF k) (NF K0) (twForm s) ((k : ℤ) + s).toNat :=
  twForm_ok_of K0 k s (by omega) h8 (E2 _ (by omega))

end Mehiri
