import Mehiri2.IntInst
import Mehiri2.DataInt
namespace Mehiri
set_option maxHeartbeats 0 in
/-- level 12 of the integer chain (Proposition E hypotheses (i)-(iii)), by kernel evaluation -/
theorem chkInt12 : checkStep (instN 12) 12 tblInt11 tblInt12 = true := by decide +kernel
end Mehiri
