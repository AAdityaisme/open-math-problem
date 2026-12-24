import Mehiri2.IntInst
import Mehiri2.DataInt
namespace Mehiri
set_option maxHeartbeats 0 in
/-- level 1 of the integer chain (Proposition E hypotheses (i)-(iii)), by kernel evaluation -/
theorem chkInt1 : checkStep (instN 1) 1 tblInt0 tblInt1 = true := by decide +kernel
end Mehiri
