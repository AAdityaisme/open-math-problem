-- Author: Aaditya Sharma (2026). github.com/AAdityaisme/open-math-problem
import Split.I12p0
import Split.I12p1
import Split.I12p2
import Mathlib.Tactic.IntervalCases
namespace Mehiri
theorem chkInt12 : checkStep (instN 12) 12 tblInt11 tblInt12 = true :=
  checkStep_of_split _ _ _ _ I12_uR
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [(by intro k hk; interval_cases k; exacts [I12_u2_0_0_0, I12_u2_0_0_1, I12_u2_0_0_2, I12_u2_0_0_3]), (by intro k hk; interval_cases k; exacts [I12_u2_0_1_0, I12_u2_0_1_1, I12_u2_0_1_2, I12_u2_0_1_3]), (by intro k hk; interval_cases k; exacts [I12_u2_0_2_0, I12_u2_0_2_1, I12_u2_0_2_2, I12_u2_0_2_3]), (by intro k hk; interval_cases k; exacts [I12_u2_0_3_0, I12_u2_0_3_1, I12_u2_0_3_2, I12_u2_0_3_3])]), (by intro j hj; interval_cases j; exacts [(by intro k hk; interval_cases k; exacts [I12_u2_1_0_0, I12_u2_1_0_1, I12_u2_1_0_2, I12_u2_1_0_3]), (by intro k hk; interval_cases k; exacts [I12_u2_1_1_0, I12_u2_1_1_1, I12_u2_1_1_2, I12_u2_1_1_3]), (by intro k hk; interval_cases k; exacts [I12_u2_1_2_0, I12_u2_1_2_1, I12_u2_1_2_2, I12_u2_1_2_3]), (by intro k hk; interval_cases k; exacts [I12_u2_1_3_0, I12_u2_1_3_1, I12_u2_1_3_2, I12_u2_1_3_3])])])
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [I12_u3_0_0, I12_u3_0_1, I12_u3_0_2, I12_u3_0_3]), (by intro j hj; interval_cases j; exacts [I12_u3_1_0, I12_u3_1_1, I12_u3_1_2, I12_u3_1_3])])
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [I12_u4_0_0, I12_u4_0_1, I12_u4_0_2, I12_u4_0_3]), (by intro j hj; interval_cases j; exacts [I12_u4_1_0, I12_u4_1_1, I12_u4_1_2, I12_u4_1_3])])
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [I12_u6_0_0, I12_u6_0_1, I12_u6_0_2, I12_u6_0_3]), (by intro j hj; interval_cases j; exacts [I12_u6_1_0, I12_u6_1_1, I12_u6_1_2, I12_u6_1_3])])
    (by intro i hi; interval_cases i; exacts [(by intro j hj; interval_cases j; exacts [I12_u8_0_0, I12_u8_0_1, I12_u8_0_2, I12_u8_0_3]), (by intro j hj; interval_cases j; exacts [I12_u8_1_0, I12_u8_1_1, I12_u8_1_2, I12_u8_1_3]), (by intro j hj; interval_cases j; exacts [I12_u8_2_0, I12_u8_2_1, I12_u8_2_2, I12_u8_2_3]), (by intro j hj; interval_cases j; exacts [I12_u8_3_0, I12_u8_3_1, I12_u8_3_2, I12_u8_3_3])])
    (by intro i hi; interval_cases i; exacts [I12_uA_0, I12_uA_1, I12_uA_2, I12_uA_3])
end Mehiri
#print axioms Mehiri.chkInt12
