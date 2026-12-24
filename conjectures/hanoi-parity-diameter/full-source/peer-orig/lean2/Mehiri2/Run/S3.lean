import Mehiri2.SymInst
namespace Mehiri
set_option maxHeartbeats 0 in
/-- residue 3 of m mod 6: the step for all levels m ≡ 3 (mod 6) (via checkStep_shift), by kernel evaluation -/
theorem chkSym3 : checkStep (instS (15 % 2)) 15 (prevSym 3) (tblSym 3) = true := by decide +kernel
end Mehiri
