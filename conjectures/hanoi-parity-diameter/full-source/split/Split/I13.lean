-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Split.I13p0
import Split.I13p1
import Split.I13p2
import Mathlib.Tactic.IntervalCases
namespace Mehiri
theorem chkInt13 : checkStep (instN 13) 13 tblInt12 tblInt13 = true :=
  checkStep_of_split _ _ _ _ I13_uR
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [(by intro k hk; interval_cases k; exacts [I13_u2_0_0_0, I13_u2_0_0_1, I13_u2_0_0_2, I13_u2_0_0_3]), (by intro k hk; interval_cases k; exacts [I13_u2_0_1_0, I13_u2_0_1_1, I13_u2_0_1_2, I13_u2_0_1_3]), (by intro k hk; interval_cases k; exacts [I13_u2_0_2_0, I13_u2_0_2_1, I13_u2_0_2_2, I13_u2_0_2_3]), (by intro k hk; interval_cases k; exacts [I13_u2_0_3_0, I13_u2_0_3_1, I13_u2_0_3_2, I13_u2_0_3_3])]), (by intro j hj; interval_cases j; exacts [(by intro k hk; interval_cases k; exacts [I13_u2_1_0_0, I13_u2_1_0_1, I13_u2_1_0_2, I13_u2_1_0_3]), (by intro k hk; interval_cases k; exacts [I13_u2_1_1_0, I13_u2_1_1_1, I13_u2_1_1_2, I13_u2_1_1_3]), (by intro k hk; interval_cases k; exacts [I13_u2_1_2_0, I13_u2_1_2_1, I13_u2_1_2_2, I13_u2_1_2_3]), (by intro k hk; interval_cases k; exacts [I13_u2_1_3_0, I13_u2_1_3_1, I13_u2_1_3_2, I13_u2_1_3_3])])])
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [I13_u3_0_0, I13_u3_0_1, I13_u3_0_2, I13_u3_0_3]), (by intro j hj; interval_cases j; exacts [I13_u3_1_0, I13_u3_1_1, I13_u3_1_2, I13_u3_1_3])])
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [I13_u4_0_0, I13_u4_0_1, I13_u4_0_2, I13_u4_0_3]), (by intro j hj; interval_cases j; exacts [I13_u4_1_0, I13_u4_1_1, I13_u4_1_2, I13_u4_1_3])])
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [I13_u6_0_0, I13_u6_0_1, I13_u6_0_2, I13_u6_0_3]), (by intro j hj; interval_cases j; exacts [I13_u6_1_0, I13_u6_1_1, I13_u6_1_2, I13_u6_1_3])])
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [I13_u8_0_0, I13_u8_0_1, I13_u8_0_2, I13_u8_0_3]), (by intro j hj; interval_cases j; exacts [I13_u8_1_0, I13_u8_1_1, I13_u8_1_2, I13_u8_1_3]), (by intro j hj; interval_cases j; exacts [I13_u8_2_0, I13_u8_2_1, I13_u8_2_2, I13_u8_2_3]), (by intro j hj; interval_cases j; exacts [I13_u8_3_0, I13_u8_3_1, I13_u8_3_2, I13_u8_3_3])])
    (by intro i hi; interval_cases i; exacts [I13_uA_0, I13_uA_1, I13_uA_2, I13_uA_3])
end Mehiri
#print axioms Mehiri.chkInt13
