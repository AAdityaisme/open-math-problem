import Mehiri2.IntInst
import Mehiri2.DataInt
namespace Mehiri
set_option maxHeartbeats 0 in
/-- level 11 of the integer chain (Proposition E hypotheses (i)-(iii)), by kernel evaluation -/
theorem chkInt11 : checkStep (instN 11) 11 tblInt10 tblInt11 = true := by decide +kernel
end Mehiri
