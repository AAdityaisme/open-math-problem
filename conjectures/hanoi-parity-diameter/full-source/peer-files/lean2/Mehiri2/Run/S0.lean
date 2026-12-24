import Mehiri2.SymInst
namespace Mehiri
set_option maxHeartbeats 0 in
/-- residue 0 of m mod 6: the step for all levels m ≡ 0 (mod 6) (via checkStep_shift), by kernel evaluation -/
theorem chkSym0 : checkStep (instS (14 % 2)) 14 (prevSym 0) (tblSym 0) = true := by decide +kernel
end Mehiri
