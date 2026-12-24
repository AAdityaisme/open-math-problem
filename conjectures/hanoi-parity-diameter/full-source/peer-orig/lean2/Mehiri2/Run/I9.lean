import Mehiri2.IntInst
import Mehiri2.DataInt
namespace Mehiri
set_option maxHeartbeats 0 in
/-- level 9 of the integer chain (Proposition E hypotheses (i)-(iii)), by kernel evaluation -/
theorem chkInt9 : checkStep (instN 9) 9 tblInt8 tblInt9 = true := by decide +kernel
end Mehiri
