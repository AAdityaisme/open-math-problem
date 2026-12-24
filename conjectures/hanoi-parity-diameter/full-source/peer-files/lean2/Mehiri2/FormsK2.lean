import Mehiri2.FormsS
namespace Mehiri
set_option maxHeartbeats 0 in
theorem stepK_0_0_3 : (NF 5).le (twEnt 0 0 0 3) (stepLb 0 0 3) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_0_2_2 : (NF 5).le (twEnt 0 0 2 2) (stepLb 0 2 2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_1_1_0 : (NF 5).le (twEnt 0 1 1 0) (stepLb 1 1 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_2_0_6 : (NF 5).le (twEnt 0 2 0 6) (stepLb 2 0 6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_2_2_3 : (NF 5).le (twEnt 0 2 2 3) (stepLb 2 2 3) = true := by decide +kernel
end Mehiri
