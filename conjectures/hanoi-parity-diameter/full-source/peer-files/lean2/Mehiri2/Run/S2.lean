import Mehiri2.SymInst
namespace Mehiri
set_option maxHeartbeats 0 in
/-- residue 2 of m mod 6: the step for all levels m ≡ 2 (mod 6) (via checkStep_shift), by kernel evaluation -/
theorem chkSym2 : checkStep (instS (14 % 2)) 14 (prevSym 2) (tblSym 2) = true := by decide +kernel
end Mehiri
