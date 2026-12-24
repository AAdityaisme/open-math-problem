-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Split.S1p0
import Split.S1p1
import Split.S1p2
import Mathlib.Tactic.IntervalCases
namespace Mehiri
theorem chkSym1 : checkStep (instS (15 % 2)) 15 (prevSym 1) (tblSym 1) = true :=
  checkStep_of_split _ _ _ _ S1_uR
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [(by intro k hk; interval_cases k; exacts [S1_u2_0_0_0, S1_u2_0_0_1, S1_u2_0_0_2, S1_u2_0_0_3]), (by intro k hk; interval_cases k; exacts [S1_u2_0_1_0, S1_u2_0_1_1, S1_u2_0_1_2, S1_u2_0_1_3]), (by intro k hk; interval_cases k; exacts [S1_u2_0_2_0, S1_u2_0_2_1, S1_u2_0_2_2, S1_u2_0_2_3]), (by intro k hk; interval_cases k; exacts [S1_u2_0_3_0, S1_u2_0_3_1, S1_u2_0_3_2, S1_u2_0_3_3])]), (by intro j hj; interval_cases j; exacts [(by intro k hk; interval_cases k; exacts [S1_u2_1_0_0, S1_u2_1_0_1, S1_u2_1_0_2, S1_u2_1_0_3]), (by intro k hk; interval_cases k; exacts [S1_u2_1_1_0, S1_u2_1_1_1, S1_u2_1_1_2, S1_u2_1_1_3]), (by intro k hk; interval_cases k; exacts [S1_u2_1_2_0, S1_u2_1_2_1, S1_u2_1_2_2, S1_u2_1_2_3]), (by intro k hk; interval_cases k; exacts [S1_u2_1_3_0, S1_u2_1_3_1, S1_u2_1_3_2, S1_u2_1_3_3])])])
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [S1_u3_0_0, S1_u3_0_1, S1_u3_0_2, S1_u3_0_3]), (by intro j hj; interval_cases j; exacts [S1_u3_1_0, S1_u3_1_1, S1_u3_1_2, S1_u3_1_3])])
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [S1_u4_0_0, S1_u4_0_1, S1_u4_0_2, S1_u4_0_3]), (by intro j hj; interval_cases j; exacts [S1_u4_1_0, S1_u4_1_1, S1_u4_1_2, S1_u4_1_3])])
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [S1_u6_0_0, S1_u6_0_1, S1_u6_0_2, S1_u6_0_3]), (by intro j hj; interval_cases j; exacts [S1_u6_1_0, S1_u6_1_1, S1_u6_1_2, S1_u6_1_3])])
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [S1_u8_0_0, S1_u8_0_1, S1_u8_0_2, S1_u8_0_3]), (by intro j hj; interval_cases j; exacts [S1_u8_1_0, S1_u8_1_1, S1_u8_1_2, S1_u8_1_3]), (by intro j hj; interval_cases j; exacts [S1_u8_2_0, S1_u8_2_1, S1_u8_2_2, S1_u8_2_3]), (by intro j hj; interval_cases j; exacts [S1_u8_3_0, S1_u8_3_1, S1_u8_3_2, S1_u8_3_3])])
    (by intro i hi; interval_cases i; exacts [S1_uA_0, S1_uA_1, S1_uA_2, S1_uA_3])
end Mehiri
#print axioms Mehiri.chkSym1
