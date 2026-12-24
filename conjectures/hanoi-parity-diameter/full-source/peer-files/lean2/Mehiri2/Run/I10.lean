import Mehiri2.IntInst
import Mehiri2.DataInt
namespace Mehiri
set_option maxHeartbeats 0 in
/-- level 10 of the integer chain (Proposition E hypotheses (i)-(iii)), by kernel evaluation -/
theorem chkInt10 : checkStep (instN 10) 10 tblInt9 tblInt10 = true := by decide +kernel
end Mehiri
