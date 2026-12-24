-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Mehiri2.IntInst
import Mehiri2.SymInst
import Mehiri2.DataInt
import Mehiri2.DataSym
namespace Mehiri
theorem chkInt4 : checkStep (instN 4) 4 tblInt3 tblInt4 = true := sorry
theorem chkInt5 : checkStep (instN 5) 5 tblInt4 tblInt5 = true := sorry
theorem chkInt6 : checkStep (instN 6) 6 tblInt5 tblInt6 = true := sorry
theorem chkInt7 : checkStep (instN 7) 7 tblInt6 tblInt7 = true := sorry
theorem chkInt8 : checkStep (instN 8) 8 tblInt7 tblInt8 = true := sorry
theorem chkInt9 : checkStep (instN 9) 9 tblInt8 tblInt9 = true := sorry
theorem chkInt10 : checkStep (instN 10) 10 tblInt9 tblInt10 = true := sorry
theorem chkInt11 : checkStep (instN 11) 11 tblInt10 tblInt11 = true := sorry
theorem chkInt12 : checkStep (instN 12) 12 tblInt11 tblInt12 = true := sorry
theorem chkInt13 : checkStep (instN 13) 13 tblInt12 tblInt13 = true := sorry
theorem chkSym0 : checkStep (instS (14 % 2)) 14 (prevSym 0) (tblSym 0) = true := sorry
theorem chkSym1 : checkStep (instS (15 % 2)) 15 (prevSym 1) (tblSym 1) = true := sorry
theorem chkSym2 : checkStep (instS (14 % 2)) 14 (prevSym 2) (tblSym 2) = true := sorry
theorem chkSym3 : checkStep (instS (15 % 2)) 15 (prevSym 3) (tblSym 3) = true := sorry
theorem chkSym4 : checkStep (instS (14 % 2)) 14 (prevSym 4) (tblSym 4) = true := sorry
theorem chkSym5 : checkStep (instS (15 % 2)) 15 (prevSym 5) (tblSym 5) = true := sorry
end Mehiri
