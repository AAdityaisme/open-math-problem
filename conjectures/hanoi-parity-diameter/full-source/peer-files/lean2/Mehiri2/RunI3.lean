import Mehiri2.IntInst
import Mehiri2.DataInt
namespace Mehiri
set_option maxHeartbeats 0 in
/-- level 3 of the integer chain (Proposition E hypotheses (i)-(iii)), by kernel evaluation -/
theorem chkInt3 : checkStep (instN 3) 3 tblInt2 tblInt3 = true := by decide +kernel
end Mehiri
