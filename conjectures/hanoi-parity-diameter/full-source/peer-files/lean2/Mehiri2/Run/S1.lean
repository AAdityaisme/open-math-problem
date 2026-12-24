import Mehiri2.SymInst
namespace Mehiri
set_option maxHeartbeats 0 in
/-- residue 1 of m mod 6: the step for all levels m ≡ 1 (mod 6) (via checkStep_shift), by kernel evaluation -/
theorem chkSym1 : checkStep (instS (15 % 2)) 15 (prevSym 1) (tblSym 1) = true := by decide +kernel
end Mehiri
