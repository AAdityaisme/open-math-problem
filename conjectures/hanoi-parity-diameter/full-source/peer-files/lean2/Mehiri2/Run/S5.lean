import Mehiri2.SymInst
namespace Mehiri
set_option maxHeartbeats 0 in
/-- residue 5 of m mod 6: the step for all levels m ≡ 5 (mod 6) (via checkStep_shift), by kernel evaluation -/
theorem chkSym5 : checkStep (instS (15 % 2)) 15 (prevSym 5) (tblSym 5) = true := by decide +kernel
end Mehiri
