import Mehiri2.FormsS
namespace Mehiri
set_option maxHeartbeats 0 in
theorem stepK_0_0_1 : (NF 5).le (twEnt 0 0 0 1) (stepLb 0 0 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_0_2_0 : (NF 5).le (twEnt 0 0 2 0) (stepLb 0 2 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_1_0_0 : (NF 5).le (twEnt 0 1 0 0) (stepLb 1 0 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_2_0_4 : (NF 5).le (twEnt 0 2 0 4) (stepLb 2 0 4) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stepK_2_2_1 : (NF 5).le (twEnt 0 2 2 1) (stepLb 2 2 1) = true := by decide +kernel
end Mehiri
