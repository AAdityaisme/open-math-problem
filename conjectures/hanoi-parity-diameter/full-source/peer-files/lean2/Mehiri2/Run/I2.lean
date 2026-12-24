import Mehiri2.IntInst
import Mehiri2.DataInt
namespace Mehiri
set_option maxHeartbeats 0 in
/-- level 2 of the integer chain (Proposition E hypotheses (i)-(iii)), by kernel evaluation -/
theorem chkInt2 : checkStep (instN 2) 2 tblInt1 tblInt2 = true := by decide +kernel
end Mehiri
