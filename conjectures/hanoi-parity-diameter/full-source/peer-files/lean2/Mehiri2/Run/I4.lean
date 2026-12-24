import Mehiri2.IntInst
import Mehiri2.DataInt
namespace Mehiri
set_option maxHeartbeats 0 in
/-- level 4 of the integer chain (Proposition E hypotheses (i)-(iii)), by kernel evaluation -/
theorem chkInt4 : checkStep (instN 4) 4 tblInt3 tblInt4 = true := by decide +kernel
end Mehiri
