import Mehiri2.IntInst
import Mehiri2.DataInt
namespace Mehiri
set_option maxHeartbeats 0 in
/-- level 7 of the integer chain (Proposition E hypotheses (i)-(iii)), by kernel evaluation -/
theorem chkInt7 : checkStep (instN 7) 7 tblInt6 tblInt7 = true := by decide +kernel
end Mehiri
