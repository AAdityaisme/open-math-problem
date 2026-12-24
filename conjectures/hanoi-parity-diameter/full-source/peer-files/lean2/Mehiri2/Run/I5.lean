import Mehiri2.IntInst
import Mehiri2.DataInt
namespace Mehiri
set_option maxHeartbeats 0 in
/-- level 5 of the integer chain (Proposition E hypotheses (i)-(iii)), by kernel evaluation -/
theorem chkInt5 : checkStep (instN 5) 5 tblInt4 tblInt5 = true := by decide +kernel
end Mehiri
