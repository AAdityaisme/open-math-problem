import Mehiri2.IntInst
import Mehiri2.DataInt
namespace Mehiri
set_option maxHeartbeats 0 in
/-- level 8 of the integer chain (Proposition E hypotheses (i)-(iii)), by kernel evaluation -/
theorem chkInt8 : checkStep (instN 8) 8 tblInt7 tblInt8 = true := by decide +kernel
end Mehiri
