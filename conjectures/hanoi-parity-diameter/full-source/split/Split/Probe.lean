-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Split.Basic
import Mehiri2.SymInst
import Mehiri2.IntInst
import Mehiri2.DataInt
namespace Mehiri
set_option profiler true
set_option profiler.threshold 200
set_option maxHeartbeats 0
theorem a1 : u2 (instN 11) 11 tblInt10 tblInt11 0 0 0 = true := by decide +kernel
theorem a2 : u2 (instN 11) 11 tblInt10 tblInt11 1 2 3 = true := by decide +kernel
theorem a3 : u3 (instN 11) 11 tblInt10 tblInt11 0 0 = true := by decide +kernel
theorem a4 : u8 (instN 11) 11 tblInt10 tblInt11 1 1 = true := by decide +kernel
theorem a5 : uA (instN 11) 11 tblInt10 tblInt11 0 = true := by decide +kernel
theorem a6 : uR (instN 11) 11 tblInt10 tblInt11 = true := by decide +kernel
theorem s1 : u2 (instS (14 % 2)) 14 (prevSym 0) (tblSym 0) 0 0 0 = true := by decide +kernel
end Mehiri
