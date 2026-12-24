import Mehiri2.SymInst
namespace Mehiri
set_option maxHeartbeats 0 in
/-- residue 4 of m mod 6: the step for all levels m ≡ 4 (mod 6) (via checkStep_shift), by kernel evaluation -/
theorem chkSym4 : checkStep (instS (14 % 2)) 14 (prevSym 4) (tblSym 4) = true := by decide +kernel
end Mehiri
