/-
  The integer instance of the step (values in `ℕ`, exact tower tables `twTabRec` up to height 8)
  and its soundness `instN_ok`.
  Tower tables: `twTabRec` (exact recursion, Lemma E1) below height 4, `twVal` (Lemma E2) from 4 on.
-/
import Mehiri2.Forms
import Mehiri2.Sem4
import Mehiri2.DataInt

namespace Mehiri

/-- `n_X(l)`, computed directly -/
def ndcF (X l : ℕ) : ℕ := if X = 1 then (l + 1) / 2 else l / 2

/-- tower tables: exact recursion below height 4, the closed form `twVal` of Lemma E2 from height 4 on -/
def twAllF (h : ℕ) : TwTab ℕ := match h with
  | 0 => twLit0
  | 1 => twLit1
  | 2 => twLit2
  | 3 => twLit3
  | h + 4 => mkTw NN 8 (twVal (h + 4))

/-- the integer instance of level `m` -/
def instN (m : ℕ) : Inst ℕ :=
  { NN with
    tc := fun X off a es b => twLook NN (twAllF ((ndcF X (loOf m) : ℤ) + off).toNat) a es b
    td := fun X off => 2 ^ ((ndcF X (loOf m) : ℤ) + off).toNat - 1
    twoMu := 2 ^ ndcF (m % 2) (m - 1)
    hmin := fun X off => (ndcF X (loOf m) : ℤ) + off }

theorem ndcF_eq {X : ℕ} (l : ℕ) (hX : X < 2) : ndcF X l = ndc X l := by
  unfold ndc ndcF
  rw [cnt_mod X hX l]
  split_ifs with h <;> omega

theorem twAllF_ok (h : ℕ) : TwOK (fun v : ℕ => (v : ℚ)) NN (twAllF h) h := by
  unfold twAllF
  split
  · rw [← twLit0_eq]; exact twTabRec_sound NN _ NN_ok 8 0
  · rw [← twLit1_eq]; exact twTabRec_sound NN _ NN_ok 8 1
  · rw [← twLit2_eq]; exact twTabRec_sound NN _ NN_ok 8 2
  · rw [← twLit3_eq]; exact twTabRec_sound NN _ NN_ok 8 3
  · rename_i h
    intro a b r L hw
    rw [twGet_mkTw_eq]
    split_ifs with hk
    · exact E2 (h + 4) (by omega) a b r L hk.1 hk.2 hw
    · simp [NN]

theorem instN_ok (m : ℕ) : InstOK (instN m) (fun v : ℕ => (v : ℚ)) m where
  num := NN_ok
  tc X off a es b L hX h0 hw := by
    simp only [instN]
    rw [ndcF_eq _ hX]
    exact twLook_sound NN _ NN_ok _ _ (twAllF_ok _) a es b L hw
  td X off hX _ := by
    simp only [instN]
    rw [ndcF_eq _ hX, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    exact le_refl _
  twoMu := by
    simp only [instN]
    rw [ndcF_eq _ (Nat.mod_lt _ (by norm_num))]
    push_cast
    rfl
  hmin X off hX := by
    simp only [instN]
    rw [ndcF_eq _ hX]

end Mehiri
