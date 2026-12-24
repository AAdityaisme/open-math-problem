import Mehiri2.FormsS
namespace Mehiri
set_option maxHeartbeats 0 in
theorem stepK_0_0_5 : (NF 5).le (twEnt 0 0 0 5) (stepLb 0 0 5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_0_2_4 : (NF 5).le (twEnt 0 0 2 4) (stepLb 0 2 4) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_1_2_0 : (NF 5).le (twEnt 0 1 2 0) (stepLb 1 2 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_2_0_8 : (NF 5).le (twEnt 0 2 0 8) (stepLb 2 0 8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_2_2_5 : (NF 5).le (twEnt 0 2 2 5) (stepLb 2 2 5) = true := by decide +kernel
end Mehiri
