import Mehiri2.IntInst
import Mehiri2.DataInt
namespace Mehiri
set_option maxHeartbeats 0 in
/-- level 13 of the integer chain (Proposition E hypotheses (i)-(iii)), by kernel evaluation -/
theorem chkInt13 : checkStep (instN 13) 13 tblInt12 tblInt13 = true := by decide +kernel
end Mehiri
