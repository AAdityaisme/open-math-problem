-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Split.S4p0
import Split.S4p1
import Split.S4p2
import Mathlib.Tactic.IntervalCases
namespace Mehiri
theorem chkSym4 : checkStep (instS (14 % 2)) 14 (prevSym 4) (tblSym 4) = true :=
  checkStep_of_split _ _ _ _ S4_uR
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [(by intro k hk; interval_cases k; exacts [S4_u2_0_0_0, S4_u2_0_0_1, S4_u2_0_0_2, S4_u2_0_0_3]), (by intro k hk; interval_cases k; exacts [S4_u2_0_1_0, S4_u2_0_1_1, S4_u2_0_1_2, S4_u2_0_1_3]), (by intro k hk; interval_cases k; exacts [S4_u2_0_2_0, S4_u2_0_2_1, S4_u2_0_2_2, S4_u2_0_2_3]), (by intro k hk; interval_cases k; exacts [S4_u2_0_3_0, S4_u2_0_3_1, S4_u2_0_3_2, S4_u2_0_3_3])]), (by intro j hj; interval_cases j; exacts [(by intro k hk; interval_cases k; exacts [S4_u2_1_0_0, S4_u2_1_0_1, S4_u2_1_0_2, S4_u2_1_0_3]), (by intro k hk; interval_cases k; exacts [S4_u2_1_1_0, S4_u2_1_1_1, S4_u2_1_1_2, S4_u2_1_1_3]), (by intro k hk; interval_cases k; exacts [S4_u2_1_2_0, S4_u2_1_2_1, S4_u2_1_2_2, S4_u2_1_2_3]), (by intro k hk; interval_cases k; exacts [S4_u2_1_3_0, S4_u2_1_3_1, S4_u2_1_3_2, S4_u2_1_3_3])])])
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [S4_u3_0_0, S4_u3_0_1, S4_u3_0_2, S4_u3_0_3]), (by intro j hj; interval_cases j; exacts [S4_u3_1_0, S4_u3_1_1, S4_u3_1_2, S4_u3_1_3])])
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [S4_u4_0_0, S4_u4_0_1, S4_u4_0_2, S4_u4_0_3]), (by intro j hj; interval_cases j; exacts [S4_u4_1_0, S4_u4_1_1, S4_u4_1_2, S4_u4_1_3])])
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [S4_u6_0_0, S4_u6_0_1, S4_u6_0_2, S4_u6_0_3]), (by intro j hj; interval_cases j; exacts [S4_u6_1_0, S4_u6_1_1, S4_u6_1_2, S4_u6_1_3])])
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [S4_u8_0_0, S4_u8_0_1, S4_u8_0_2, S4_u8_0_3]), (by intro j hj; interval_cases j; exacts [S4_u8_1_0, S4_u8_1_1, S4_u8_1_2, S4_u8_1_3]), (by intro j hj; interval_cases j; exacts [S4_u8_2_0, S4_u8_2_1, S4_u8_2_2, S4_u8_2_3]), (by intro j hj; interval_cases j; exacts [S4_u8_3_0, S4_u8_3_1, S4_u8_3_2, S4_u8_3_3])])
    (by intro i hi; interval_cases i; exacts [S4_uA_0, S4_uA_1, S4_uA_2, S4_uA_3])
end Mehiri
#print axioms Mehiri.chkSym4
