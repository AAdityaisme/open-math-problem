import Mehiri2.IntInst
import Mehiri2.DataInt
namespace Mehiri
set_option maxHeartbeats 0 in
/-- level 6 of the integer chain (Proposition E hypotheses (i)-(iii)), by kernel evaluation -/
theorem chkInt6 : checkStep (instN 6) 6 tblInt5 tblInt6 = true := by decide +kernel
end Mehiri
